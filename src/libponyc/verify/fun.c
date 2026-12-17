#include "fun.h"
#include "shortcircuit.h"
#include "../expr/call.h"
#include "../pass/traits.h"
#include "../pkg/program.h"
#include "../type/alias.h"
#include "../type/typealias.h"
#include "../type/cap.h"
#include "../type/compattype.h"
#include "../type/guard.h"
#include "../type/lookup.h"
#include "../type/reify.h"
#include "../type/subtype.h"
#include "../type/typeparam.h"
#include "../../libponyrt/mem/pool.h"
#include "ponyassert.h"
#include <string.h>

static bool verify_calls_runtime_override(pass_opt_t* opt, ast_t* ast,
  astlist_t** visited);

// Checks every method a call on a receiver of `type` can run: each member of a
// union, and each iftype specialization the call can select along with the
// default when the call can reach it.
static bool verify_runtime_override_receiver(pass_opt_t* opt, ast_t* ast,
  ast_t* type, const char* name, ast_t* typeargs, astlist_t** visited)
{
  switch(ast_id(type))
  {
    case TK_UNIONTYPE:
    {
      for(ast_t* member = ast_child(type); member != NULL;
        member = ast_sibling(member))
      {
        if(!verify_runtime_override_receiver(opt, ast, member, name, typeargs,
          visited))
          return false;
      }

      return true;
    }

    case TK_ARROW:
      return verify_runtime_override_receiver(opt, ast, ast_childidx(type, 1),
        name, typeargs, visited);

    case TK_TYPEALIASREF:
    {
      ast_t* unfolded = typealias_unfold(type);

      if(unfolded != NULL)
      {
        bool ok = verify_runtime_override_receiver(opt, ast, unfolded, name,
          typeargs, visited);
        ast_free_unattached(unfolded);
        return ok;
      }

      break;
    }

    case TK_TYPEPARAMREF:
    {
      ast_t* constraint = typeparam_constraint(type);

      if(constraint != NULL)
        return verify_runtime_override_receiver(opt, ast, constraint, name,
          typeargs, visited);

      break;
    }

    default: {}
  }

  // Allow private access. The privacy check compares against Main's
  // package, but this walk follows calls into other packages' bodies, and
  // each body already passed the privacy check in its own package during
  // type checking.
  deferred_reification_t* method_def = lookup_try(opt, ast, type, name, true);

  if(method_def == NULL)
  {
    ast_error(opt->check.errors, ast,
      "internal error: the method '%s' referred to here does not resolve "
      "on its receiver", name);
    return false;
  }

  astlist_t* methods = lookup_reachable_methods(opt, method_def, typeargs);
  deferred_reify_free(method_def);
  bool ok = true;

  for(astlist_t* p = methods; ok && (p != NULL); p = astlist_next(p))
  {
    ast_t* method_ast = astlist_data(p);
    ast_t* method_parent = ast_parent(method_ast);
    ast_t* method_entity = ast_parent(method_parent);

    if(ast_id(method_parent) == TK_METHODGROUP)
      method_entity = ast_parent(method_entity);

    if(ast_id(method_entity) != TK_PRIMITIVE)
    {
      ast_error(opt->check.errors, ast,
        "the runtime_override_defaults method of the Main actor can only "
        "call functions on primitives");
      ok = false;
    }
    else if(astlist_find(*visited, method_ast) == NULL)
    {
      // Calls can form a cycle: the body of the builtin `eq` is `this == y`,
      // which calls `eq`. Walk each method body only once, or the recursion
      // overflows the stack.
      *visited = astlist_push(*visited, method_ast);
      ok = verify_calls_runtime_override(opt, method_ast, visited);
    }
  }

  astlist_free(methods);
  return ok;
}

static bool verify_calls_runtime_override(pass_opt_t* opt, ast_t* ast,
  astlist_t** visited)
{
  token_id tk = ast_id(ast);
  ast_t* parent = ast_parent(ast);

  // The reference inside a qualified one is checked with the qualified one,
  // which holds the type arguments.
  bool qualified_inner = (parent != NULL) && (ast_id(parent) == tk) &&
    (ast_child(parent) == ast);

  if(!qualified_inner &&
    ((tk == TK_NEWREF) || (tk == TK_NEWBEREF) ||
     (tk == TK_FUNREF) || (tk == TK_BEREF) ||
     (tk == TK_FUNCHAIN) || (tk == TK_BECHAIN)))
  {
    ast_t* receiver = ast_child(ast);
    ast_t* method = ast_sibling(receiver);
    ast_t* typeargs = NULL;

    if(ast_id(receiver) == ast_id(ast))
    {
      typeargs = method;
      AST_GET_CHILDREN_NO_DECL(receiver, receiver, method);
    }

    ast_t* recv_type = ast_type(receiver);
    ast_t* effective_recv_type = method_ref_effective_receiver_type(ast,
      recv_type, opt);
    bool ok = verify_runtime_override_receiver(opt, ast, effective_recv_type,
      ast_name(method), typeargs, visited);

    if(effective_recv_type != recv_type)
      ast_free_unattached(effective_recv_type);

    if(!ok)
      return false;
  }

  ast_t* child = ast_child(ast);

  while(child != NULL)
  {
    // recursively check all child nodes for non-primitive method calls
    if(!verify_calls_runtime_override(opt, child, visited))
      return false;

    child = ast_sibling(child);
  }
  return true;
}

static bool verify_main_runtime_override_defaults(pass_opt_t* opt, ast_t* ast)
{
  if(ast_id(opt->check.frame->type) != TK_ACTOR)
    return true;

  ast_t* type_id = ast_child(opt->check.frame->type);

  if(strcmp(ast_name(type_id), "Main"))
    return true;

  AST_GET_CHILDREN(ast, cap, id, typeparams, params, result, guard, can_error,
    body);
  ast_t* parent = ast_parent(ast);
  ast_t* type = ast_parent(parent);

  if(ast_id(parent) == TK_METHODGROUP)
    type = ast_parent(type);

  if(strcmp(ast_name(id), "runtime_override_defaults"))
    return true;

  bool ok = true;

  if(ast_id(ast) != TK_FUN)
  {
    ast_error(opt->check.errors, ast,
      "the runtime_override_defaults method of the Main actor must be a function");
    ok = false;
  }

  if(ast_id(typeparams) != TK_NONE)
  {
    ast_error(opt->check.errors, typeparams,
      "the runtime_override_defaults method of the Main actor must not take type parameters");
    ok = false;
  }

  if(ast_childcount(params) != 1)
  {
    if(ast_pos(params) == ast_pos(type))
      ast_error(opt->check.errors, params,
        "The Main actor must have a runtime_override_defaults method which takes only a "
        "single RuntimeOptions parameter");
    else
      ast_error(opt->check.errors, params,
        "the runtime_override_defaults method of the Main actor must take only a single "
        "RuntimeOptions parameter");
    ok = false;
  }

  ast_t* param = ast_child(params);

  if(param != NULL)
  {
    ast_t* p_type = ast_childidx(param, 1);

    if(!is_runtime_options(p_type))
    {
      ast_error(opt->check.errors, p_type, "must be of type RuntimeOptions");
      ok = false;
    }
  }

  if(!is_none(result))
  {
    ast_error(opt->check.errors, result,
      "the runtime_override_defaults method of the Main actor must return None");
    ok = false;
  }

  bool bare = ast_id(cap) == TK_AT;

  if(!bare)
  {
    ast_error(opt->check.errors, ast,
      "the runtime_override_defaults method of the Main actor must be a bare function");
    ok = false;
  }

  astlist_t* visited = NULL;

  // check to make sure no function calls on non-primitives
  if(!verify_calls_runtime_override(opt, body, &visited))
  {
    ok = false;
  }

  astlist_free(visited);

  return ok;
}

static bool verify_main_create(pass_opt_t* opt, ast_t* ast)
{
  if(ast_id(opt->check.frame->type) != TK_ACTOR)
    return true;

  ast_t* type_id = ast_child(opt->check.frame->type);

  if(strcmp(ast_name(type_id), "Main"))
    return true;

  AST_GET_CHILDREN(ast, cap, id, typeparams, params, result, guard, can_error);
  ast_t* mparent = ast_parent(ast);
  ast_t* type = ast_parent(mparent);

  if(ast_id(mparent) == TK_METHODGROUP)
    type = ast_parent(type);

  if(strcmp(ast_name(id), "create"))
    return true;

  bool ok = true;

  if(ast_id(ast) != TK_NEW)
  {
    ast_error(opt->check.errors, ast,
      "the create method of the Main actor must be a constructor");
    ok = false;
  }

  if(ast_id(typeparams) != TK_NONE)
  {
    ast_error(opt->check.errors, typeparams,
      "the create constructor of the Main actor must not take type parameters");
    ok = false;
  }

  if(ast_childcount(params) != 1)
  {
    if(ast_pos(params) == ast_pos(type))
      ast_error(opt->check.errors, params,
        "The Main actor must have a create constructor which takes only a "
        "single Env parameter");
    else
      ast_error(opt->check.errors, params,
        "the create constructor of the Main actor must take only a single Env "
        "parameter");
    ok = false;
  }

  ast_t* param = ast_child(params);

  if(param != NULL)
  {
    ast_t* p_type = ast_childidx(param, 1);

    if(!is_env(p_type))
    {
      ast_error(opt->check.errors, p_type, "must be of type Env");
      ok = false;
    }
  }

  return ok;
}

static bool verify_primitive_init(pass_opt_t* opt, ast_t* ast)
{
  if(ast_id(opt->check.frame->type) != TK_PRIMITIVE)
    return true;

  AST_GET_CHILDREN(ast, cap, id, typeparams, params, result, guard, can_error);

  if(strcmp(ast_name(id), "_init"))
    return true;

  bool ok = true;

  if(ast_id(ast_childidx(opt->check.frame->type, 1)) != TK_NONE)
  {
    ast_error(opt->check.errors, ast,
      "a primitive with type parameters cannot have an _init method");
    ok = false;
  }

  if(ast_id(ast) != TK_FUN)
  {
    ast_error(opt->check.errors, ast,
      "a primitive _init method must be a function");
    ok = false;
  }

  if(ast_id(cap) != TK_BOX)
  {
    ast_error(opt->check.errors, cap,
      "a primitive _init method must use box as the receiver capability");
    ok = false;
  }

  if(ast_id(typeparams) != TK_NONE)
  {
    ast_error(opt->check.errors, typeparams,
      "a primitive _init method must not take type parameters");
    ok = false;
  }

  if(ast_childcount(params) != 0)
  {
    ast_error(opt->check.errors, params,
      "a primitive _init method must take no parameters");
    ok = false;
  }

  if(!is_none(result))
  {
    ast_error(opt->check.errors, result,
      "a primitive _init method must return None");
    ok = false;
  }

  if(ast_id(can_error) != TK_NONE)
  {
    ast_error(opt->check.errors, can_error,
      "a primitive _init method cannot be a partial function");
    ok = false;
  }

  return ok;
}

static bool verify_any_final(pass_opt_t* opt, ast_t* ast)
{
  AST_GET_CHILDREN(ast, cap, id, typeparams, params, result, guard, can_error,
    body);

  if(strcmp(ast_name(id), "_final"))
    return true;

  bool ok = true;

  if(ast_id(opt->check.frame->type) == TK_STRUCT)
  {
    ast_error(opt->check.errors, ast, "a struct cannot have a _final method");
    ok = false;
  } else if((ast_id(opt->check.frame->type) == TK_PRIMITIVE) &&
    (ast_id(ast_childidx(opt->check.frame->type, 1)) != TK_NONE)) {
    ast_error(opt->check.errors, ast,
      "a primitive with type parameters cannot have a _final method");
    ok = false;
  }

  // A provided _final has the signature written in its trait, and that
  // signature is checked in the trait.
  if(method_written_in_trait(opt->check.frame->type, ast))
    return ok;

  if(ast_id(ast) != TK_FUN)
  {
    ast_error(opt->check.errors, ast, "a _final method must be a function");
    ok = false;
  }

  if(ast_id(cap) != TK_BOX)
  {
    ast_error(opt->check.errors, cap,
      "a _final method must use box as the receiver capability");
    ok = false;
  }

  if(ast_id(typeparams) != TK_NONE)
  {
    ast_error(opt->check.errors, typeparams,
      "a _final method must not take type parameters");
    ok = false;
  }

  if(ast_childcount(params) != 0)
  {
    ast_error(opt->check.errors, params,
      "a _final method must take no parameters");
    ok = false;
  }

  if(!is_none(result))
  {
    ast_error(opt->check.errors, result, "a _final method must return None");
    ok = false;
  }

  if(ast_id(can_error) != TK_NONE)
  {
    ast_error(opt->check.errors, can_error,
      "a _final method cannot be a partial function");
    ok = false;
  }

  return ok;
}

static bool is_receiver_enclosing_type(pass_opt_t* opt, ast_t* type)
{
  switch(ast_id(type))
  {
    case TK_NOMINAL:
      return (ast_t*)ast_data(type) == opt->check.frame->type;

    case TK_ARROW:
      return is_receiver_enclosing_type(opt, ast_childidx(type, 1));

    case TK_TYPEALIASREF:
    {
      ast_t* unfolded = typealias_unfold(type);

      if(unfolded == NULL)
        return false;

      bool result = is_receiver_enclosing_type(opt, unfolded);
      ast_free_unattached(unfolded);
      return result;
    }

    default:
      return false;
  }
}

// Whether `typeargs` passes each type parameter in `typeparams` to the type
// parameter in the same position. Either can be NULL or TK_NONE, for none.
static bool passes_own_typeparams(ast_t* typeparams, ast_t* typeargs)
{
  ast_t* typeparam = (typeparams != NULL) ? ast_child(typeparams) : NULL;
  ast_t* typearg = (typeargs != NULL) ? ast_child(typeargs) : NULL;
  int index = 0;

  while((typeparam != NULL) && (typearg != NULL))
  {
    // A guard or an iftype narrows a type parameter, so compare roots.
    if((ast_id(typearg) != TK_TYPEPARAMREF) ||
      (typeparam_root_index(typeparams,
        typeparam_root((ast_t*)ast_data(typearg))) != index) ||
      (type_eph(typearg) != TK_NONE))
      return false;

    typeparam = ast_sibling(typeparam);
    typearg = ast_sibling(typearg);
    index++;
  }

  return (typeparam == NULL) && (typearg == NULL);
}

// Whether the receiver type `type` passes each type parameter of the enclosing
// type to the type parameter in the same position.
static bool receiver_passes_own_typeparams(pass_opt_t* opt, ast_t* type)
{
  switch(ast_id(type))
  {
    case TK_NOMINAL:
      return passes_own_typeparams(ast_childidx(opt->check.frame->type, 1),
        ast_childidx(type, 2));

    case TK_ARROW:
      return receiver_passes_own_typeparams(opt, ast_childidx(type, 1));

    case TK_TYPEALIASREF:
    {
      ast_t* unfolded = typealias_unfold(type);

      if(unfolded == NULL)
        return false;

      bool result = receiver_passes_own_typeparams(opt, unfolded);
      ast_free_unattached(unfolded);
      return result;
    }

    default:
      return false;
  }
}

// Whether the call `ast` can run only `method`. A call to a method group can
// run a specialization or the default method, so it is a call to `method` only
// when `method` is the one method it can run.
static bool is_call_to_method(pass_opt_t* opt, ast_t* ast, ast_t* method)
{
  pony_assert((ast_id(ast) == TK_FUNREF) || (ast_id(ast) == TK_FUNCHAIN) ||
    (ast_id(ast) == TK_NEWREF));

  AST_GET_CHILDREN(ast, receiver, method_name);
  ast_t* typeargs = NULL;

  if(ast_id(receiver) == ast_id(ast))
  {
    typeargs = method_name;
    AST_GET_CHILDREN_NO_DECL(receiver, receiver, method_name);
  }

  ast_t* receiver_type = ast_type(receiver);

  if(!is_receiver_enclosing_type(opt, receiver_type))
    return false;

  ast_t* effective_recv_type = method_ref_effective_receiver_type(ast,
    receiver_type, opt);
  deferred_reification_t* method_def = lookup_try(opt, receiver,
    effective_recv_type, ast_name(method_name), true);

  if(effective_recv_type != receiver_type)
    ast_free_unattached(effective_recv_type);

  if(method_def == NULL)
    return false;

  astlist_t* methods = lookup_reachable_methods(opt, method_def, typeargs);
  deferred_reify_free(method_def);
  bool only_method;

  if(receiver_passes_own_typeparams(opt, receiver_type) &&
    passes_own_typeparams(ast_childidx(method, 2), typeargs))
  {
    // The guards take the receiver's type arguments and the method's type
    // arguments. Both are those of the running method, so the guards give
    // the same results and the call runs the method that is running.
    only_method = astlist_find(methods, method) != NULL;
  }
  else
  {
    only_method = true;

    for(astlist_t* p = methods; only_method && (p != NULL);
      p = astlist_next(p))
      only_method = astlist_data(p) == method;
  }

  astlist_free(methods);
  return only_method;
}

static bool has_independent_error(pass_opt_t* opt, ast_t* ast, ast_t* method)
{
  ast_t* child = ast_child(ast);

  if((ast_id(ast) == TK_TRY) || (ast_id(ast) == TK_TRY_NO_CHECK))
  {
    pony_assert(child != NULL);
    child = ast_sibling(child);
  }

  bool found_child_error = false;

  while(child != NULL)
  {
    if(ast_canerror(child))
    {
      found_child_error = true;

      if(has_independent_error(opt, child, method))
        return true;
    }

    child = ast_sibling(child);
  }

  if(ast_canerror(ast))
  {
    if(ast_id(ast) == TK_ERROR)
      return true;

    if((ast_id(ast) == TK_FUNREF) || (ast_id(ast) == TK_FUNCHAIN) ||
      (ast_id(ast) == TK_NEWREF))
      return !is_call_to_method(opt, ast, method);

    if(!found_child_error)
      return true;
  }

  return false;
}

static bool show_partiality(pass_opt_t* opt, ast_t* ast)
{
  ast_t* child = ast_child(ast);
  bool found = false;

  if((ast_id(ast) == TK_TRY) || (ast_id(ast) == TK_TRY_NO_CHECK))
  {
      pony_assert(child != NULL);
      // Skip error in body.
      child = ast_sibling(child);
  }

  while(child != NULL)
  {
    if(ast_canerror(child))
      found |= show_partiality(opt, child);

    child = ast_sibling(child);
  }

  if(found)
    return true;

  if(ast_canerror(ast))
  {
    ast_error_continue(opt->check.errors, ast, "an error can be raised here");
    return true;
  }

  return false;
}

bool verify_fields_are_defined_in_constructor(pass_opt_t* opt, ast_t* ast)
{
  bool result = true;

  if(ast_id(ast) != TK_NEW)
    return result;

  // When no path reaches the end of the body, refer_return and
  // jump_reaches_target (pass/refer.c) have checked the fields at each return.
  ast_t* body = ast_childidx(ast, 7);

  if(ast_checkflag(body, AST_FLAG_JUMPS_AWAY))
    return result;

  ast_t* members = ast_parent(ast);

  if(ast_id(members) == TK_METHODGROUP)
    members = ast_parent(members);

  ast_t* member = ast_child(members);

  while(member != NULL)
  {
    switch(ast_id(member))
    {
      case TK_FVAR:
      case TK_FLET:
      case TK_EMBED:
      {
        sym_status_t status;
        ast_t* id = ast_child(member);
        ast_t* def = ast_get(ast, ast_name(id), &status);

        if((def != member) || (status != SYM_DEFINED))
        {
          ast_error(opt->check.errors, def,
            "field left undefined in constructor");
          result = false;
        }

        break;
      }

      default: {}
    }

    member = ast_sibling(member);
  }

  if(!result)
    ast_error(opt->check.errors, ast,
      "constructor with undefined fields is here");

  return result;
}

bool verify_special_methods(pass_opt_t* opt, ast_t* ast)
{
  return verify_main_create(opt, ast) &&
    verify_main_runtime_override_defaults(opt, ast) &&
    verify_primitive_init(opt, ast) &&
    verify_any_final(opt, ast);
}

bool verify_specialization_has_default(pass_opt_t* opt, ast_t* ast)
{
  // A specialization needs a default for the type arguments its guard excludes.
  // The traits pass puts a specialization and a default it inherits from a
  // trait into one group. A trait or interface can declare a specialization
  // whose default another trait provides, so only a concrete type needs one.
  token_id entity_id = ast_id(opt->check.frame->type);

  if((ast_id(ast_childidx(ast, 5)) == TK_NONE) ||
    (ast_id(ast_parent(ast)) == TK_METHODGROUP) ||
    (entity_id == TK_TRAIT) || (entity_id == TK_INTERFACE))
    return true;

  ast_error(opt->check.errors, ast,
    "'%s' has an iftype specialization but no default method (without a "
    "guard)", ast_name(ast_childidx(ast, 1)));
  return false;
}

bool verify_param(pass_opt_t* opt, ast_t* ast)
{
  pony_assert(ast_id(ast) == TK_PARAM);
  ast_inheritflags(ast);

  ast_t* def_arg = ast_childidx(ast, 2);

  // A call that leaves the argument out has no mark for an error the default
  // raises.
  if(ast_canerror(def_arg))
  {
    ast_error(opt->check.errors, def_arg,
      "a default argument can't raise an error");
    show_partiality(opt, def_arg);
    return false;
  }

  if(!opt->verify_flags_only && !verify_short_circuit_param(opt, def_arg))
    return false;

  return true;
}

bool verify_fun(pass_opt_t* opt, ast_t* ast)
{
  pony_assert((ast_id(ast) == TK_BE) || (ast_id(ast) == TK_FUN) ||
    (ast_id(ast) == TK_NEW));
  AST_GET_CHILDREN(ast, cap, id, typeparams, params, type, guard, can_error,
    body);

  if(!verify_specialization_has_default(opt, ast))
    return false;

  // Run checks tailored to specific kinds of methods, if any apply.
  if(!verify_special_methods(opt, ast) ||
    !verify_fields_are_defined_in_constructor(opt, ast))
    return false;

  if(!opt->verify_flags_only && !verify_short_circuit_fun(opt, ast))
    return false;

  // Check parameter types.
  for(ast_t* param = ast_child(params); param != NULL; param = ast_sibling(param))
  {
    ast_t* p_type = ast_type(param);
    ast_t* consumed = consume_type(p_type, TK_NONE, false, NULL, opt);
    if(consumed == NULL)
    {
      ast_error(opt->check.errors, p_type, "illegal type for parameter");
      return false;
    }

    ast_free_unattached(consumed);
  }


  // Check partial functions.
  if(ast_id(can_error) == TK_QUESTION)
  {
    // If the function is marked as partial, it must have the potential
    // to raise an error somewhere in the body. This check is skipped for
    // traits and interfaces - they are allowed to give a default implementation
    // of the method that does or does not have the potential to raise an error.
    bool is_trait =
      (ast_id(opt->check.frame->type) == TK_TRAIT) ||
      (ast_id(opt->check.frame->type) == TK_INTERFACE);

    if(!is_trait &&
      !ast_canerror(body) &&
      ((ast_type(body) == NULL) ||
        (ast_id(ast_type(body)) != TK_COMPILE_INTRINSIC)))
    {
      ast_error(opt->check.errors, can_error, "function signature is marked as "
        "partial but the function body cannot raise an error");
      return false;
    }

    if(!is_trait &&
      ast_canerror(body) &&
      (ast_type(body) != NULL) &&
      (ast_id(ast_type(body)) != TK_COMPILE_INTRINSIC) &&
      !has_independent_error(opt, body, ast))
    {
      ast_error(opt->check.errors, can_error, "function signature is marked as "
        "partial but the function body cannot raise an error");
      ast_error_continue(opt->check.errors, can_error, "only source of "
        "partiality is a recursive call to this method");
      return false;
    }
  } else {
    // If the function is not marked as partial, it must never raise an error.
    if(ast_canerror(body))
    {
      if(ast_id(ast) == TK_BE)
      {
        ast_error(opt->check.errors, can_error, "a behaviour must handle any "
          "potential error");
      } else if((ast_id(ast) == TK_NEW) &&
        (ast_id(opt->check.frame->type) == TK_ACTOR)) {
        ast_error(opt->check.errors, can_error, "an actor constructor must "
          "handle any potential error");
      } else if(ast_id(ast_child(ast)) == TK_AT) {
        ast_error(opt->check.errors, can_error, "a bare method must handle "
          "any potential error");
      } else {
        ast_error(opt->check.errors, can_error, "function signature is not "
          "marked as partial but the function body can raise an error");
      }
      show_partiality(opt, body);
      return false;
    }
  }

  return true;
}

static bool guards_same_subtype(ast_t* a, ast_t* b, pass_opt_t* opt)
{
  ast_t* a_copy = ast_dup(a);
  ast_t* b_copy = ast_dup(b);
  typeparam_strip_guard_narrowings(a_copy);
  typeparam_strip_guard_narrowings(b_copy);

  bool same = guard_subjects_match(a_copy, NULL, b_copy, NULL, opt) ==
    GUARD_REL_YES;

  ast_free_unattached(a_copy);
  ast_free_unattached(b_copy);
  return same;
}

static bool single_guard_shadows(ast_t* earlier, ast_t* later,
  pass_opt_t* opt)
{
  pony_assert(ast_id(earlier) == TK_IFTYPEGUARD);
  pony_assert(ast_id(later) == TK_IFTYPEGUARD);

  ast_t* e_sub = ast_child(earlier);
  ast_t* e_super = ast_sibling(e_sub);
  ast_t* l_sub = ast_child(later);
  ast_t* l_super = ast_sibling(l_sub);

  return guards_same_subtype(e_sub, l_sub, opt) &&
    is_subtype(l_super, e_super, NULL, opt);
}

static bool guard_shadows(ast_t* earlier, ast_t* later, pass_opt_t* opt)
{
  // Simple case: both are single guards.
  if((ast_id(earlier) == TK_IFTYPEGUARD) &&
    (ast_id(later) == TK_IFTYPEGUARD))
    return single_guard_shadows(earlier, later, opt);

  // If later is an OR, it's shadowed if every branch is individually shadowed
  // by earlier.
  if(ast_id(later) == TK_IFTYPEGUARD_OR)
  {
    ast_t* l_child = ast_child(later);
    while(l_child != NULL)
    {
      if(!guard_shadows(earlier, l_child, opt))
        return false;
      l_child = ast_sibling(l_child);
    }
    return true;
  }

  // If earlier is an OR, it shadows later if any branch shadows later.
  if(ast_id(earlier) == TK_IFTYPEGUARD_OR)
  {
    ast_t* e_child = ast_child(earlier);
    while(e_child != NULL)
    {
      if(guard_shadows(e_child, later, opt))
        return true;
      e_child = ast_sibling(e_child);
    }
    return false;
  }

  // Both are AND guards. Earlier shadows later if every constraint in earlier
  // has a matching constraint in later on the same guard subject where the
  // later supertype is at least as narrow (l_super <: e_super). This means
  // earlier is at least as broad as later — anything matching later also
  // matches earlier.
  if((ast_id(earlier) == TK_IFTYPEGUARD_AND) &&
    (ast_id(later) == TK_IFTYPEGUARD_AND))
  {
    ast_t* e_child = ast_child(earlier);
    while(e_child != NULL)
    {
      bool found = false;
      ast_t* l_child = ast_child(later);
      while(l_child != NULL)
      {
        if(single_guard_shadows(e_child, l_child, opt))
        {
          found = true;
          break;
        }
        l_child = ast_sibling(l_child);
      }

      if(!found)
        return false;

      e_child = ast_sibling(e_child);
    }
    return true;
  }

  // If later is an AND, it's shadowed if earlier (a single guard) shadows
  // any constraint in later (since satisfying more constraints is narrower).
  if(ast_id(later) == TK_IFTYPEGUARD_AND)
  {
    ast_t* l_child = ast_child(later);
    while(l_child != NULL)
    {
      if(guard_shadows(earlier, l_child, opt))
        return true;
      l_child = ast_sibling(l_child);
    }
    return false;
  }

  // An AND guard is narrower than any of its individual constraints — it
  // matches the intersection. It can never shadow a broader single guard.
  return false;
}

static void narrow_type_from_guard(ast_t* type, ast_t* guard)
{
  switch(ast_id(guard))
  {
    case TK_IFTYPEGUARD:
    {
      ast_t* store = ast_childidx(guard, 2);
      if(ast_id(store) == TK_TYPEPARAMS)
        typeparam_narrow(type, store);
      break;
    }
    case TK_IFTYPEGUARD_AND:
    {
      ast_t* child = ast_child(guard);
      while(child != NULL)
      {
        narrow_type_from_guard(type, child);
        child = ast_sibling(child);
      }
      break;
    }
    case TK_IFTYPEGUARD_OR:
    {
      ast_t* first = ast_child(guard);
      narrow_type_from_guard(type, first);
      break;
    }
    default:
      break;
  }
}

bool verify_methodgroup(pass_opt_t* opt, ast_t* ast)
{
  pony_assert(ast_id(ast) == TK_METHODGROUP);

  ast_t* default_method = ast_child(ast);
  pony_assert(default_method != NULL);

  AST_GET_CHILDREN(default_method, d_cap, d_id, d_typeparams, d_params,
    d_result, d_guard, d_can_error, d_body, d_docstring);

  (void)d_guard;
  (void)d_body;
  (void)d_docstring;

  bool d_partial = (ast_id(d_can_error) == TK_QUESTION);

  ast_t* spec = ast_sibling(default_method);

  while(spec != NULL)
  {
    AST_GET_CHILDREN(spec, s_cap, s_id, s_typeparams, s_params,
      s_result, s_guard_s, s_can_error, s_body, s_docstring);

    (void)s_body;
    (void)s_docstring;

    if(!d_partial && (ast_id(s_can_error) == TK_QUESTION))
    {
      ast_error(opt->check.errors, s_can_error,
        "specialization is partial but the default is not");
      ast_error_continue(opt->check.errors, d_can_error,
        "default method is defined here");
      return false;
    }

    if(ast_has_annotation(default_method, "noalloc", opt->strtab) &&
      !ast_has_annotation(spec, "noalloc", opt->strtab))
    {
      ast_error(opt->check.errors, spec,
        "specialization is not 'noalloc' but the default is");
      ast_error_continue(opt->check.errors, default_method,
        "default method is defined here");
      return false;
    }

    if(ast_id(d_cap) != ast_id(s_cap))
    {
      ast_error(opt->check.errors, s_cap,
        "specialization receiver capability does not match the default");
      ast_error_continue(opt->check.errors, d_cap,
        "default receiver capability is defined here");
      return false;
    }

    if(ast_id(default_method) != ast_id(spec))
    {
      ast_error(opt->check.errors, spec,
        "specialization method kind does not match the default");
      ast_error_continue(opt->check.errors, default_method,
        "default method is defined here");
      return false;
    }

    if(ast_childcount(d_typeparams) != ast_childcount(s_typeparams))
    {
      ast_error(opt->check.errors, s_typeparams,
        "specialization has a different number of type parameters "
        "than the default");
      ast_error_continue(opt->check.errors, d_typeparams,
        "default type parameters are defined here");
      return false;
    }

    ast_t* d_tp = ast_child(d_typeparams);
    ast_t* s_tp = ast_child(s_typeparams);

    while(d_tp != NULL)
    {
      ast_t* d_constraint = ast_childidx(d_tp, 1);
      ast_t* s_constraint = ast_childidx(s_tp, 1);

      ast_t* d_constraint_cmp = ast_dup(d_constraint);
      if(ast_id(s_guard_s) != TK_NONE)
        narrow_type_from_guard(d_constraint_cmp, s_guard_s);

      if(!is_eqtype(d_constraint_cmp, s_constraint, NULL, opt))
      {
        ast_free_unattached(d_constraint_cmp);
        ast_error(opt->check.errors, s_constraint,
          "specialization type parameter constraint does not match "
          "the default");
        ast_error_continue(opt->check.errors, d_constraint,
          "default type parameter constraint is defined here");
        return false;
      }

      ast_free_unattached(d_constraint_cmp);
      d_tp = ast_sibling(d_tp);
      s_tp = ast_sibling(s_tp);
    }

    // Link the specialization's method-level type parameters to the default's
    // so that typeparam_root resolves to the same identity. Each method owns
    // its own TK_TYPEPARAM nodes; without this, is_eqtype fails on pointer
    // identity even when the type parameters are structurally identical.
    // Save and restore the original ast_data after the comparisons.
    size_t tp_count = ast_childcount(d_typeparams);
    ast_t** saved_data = NULL;

    if(tp_count > 0)
    {
      saved_data = (ast_t**)ponyint_pool_alloc_size(
        tp_count * sizeof(ast_t*));

      d_tp = ast_child(d_typeparams);
      s_tp = ast_child(s_typeparams);
      size_t i = 0;

      while(d_tp != NULL)
      {
        saved_data[i] = (ast_t*)ast_data(s_tp);
        ast_setdata(s_tp, d_tp);
        d_tp = ast_sibling(d_tp);
        s_tp = ast_sibling(s_tp);
        i++;
      }
    }

    bool params_ok = true;
    bool result_ok = true;

    if(ast_childcount(d_params) != ast_childcount(s_params))
    {
      ast_error(opt->check.errors, s_params,
        "specialization has a different number of parameters than the default");
      ast_error_continue(opt->check.errors, d_params,
        "default parameters are defined here");
      params_ok = false;
    }

    if(params_ok)
    {
      // The guard narrows class-level type parameters in the specialization's
      // scope (e.g. A becomes A val under "iftype A <: Any val"). The
      // specialization's return type references the narrowed version while the
      // default's references the original. Duplicate the default's param and
      // return types and apply the guard narrowing so both sides use the same
      // type parameter representation.
      ast_t* d_params_cmp = ast_dup(d_params);
      ast_t* d_result_cmp = ast_dup(d_result);

      if(ast_id(s_guard_s) != TK_NONE)
      {
        narrow_type_from_guard(d_params_cmp, s_guard_s);
        narrow_type_from_guard(d_result_cmp, s_guard_s);
      }

      ast_t* d_param = ast_child(d_params_cmp);
      ast_t* d_param_orig = ast_child(d_params);
      ast_t* s_param = ast_child(s_params);

      while(d_param != NULL)
      {
        ast_t* d_ptype = ast_childidx(d_param, 1);
        ast_t* s_ptype = ast_childidx(s_param, 1);

        if(!is_eqtype(d_ptype, s_ptype, NULL, opt))
        {
          ast_error(opt->check.errors, s_ptype,
            "specialization parameter type does not match the default");
          ast_error_continue(opt->check.errors, ast_childidx(d_param_orig, 1),
            "default parameter type is defined here");
          params_ok = false;
          break;
        }

        d_param = ast_sibling(d_param);
        d_param_orig = ast_sibling(d_param_orig);
        s_param = ast_sibling(s_param);
      }

      if(params_ok && !is_subtype(s_result, d_result_cmp, NULL, opt))
      {
        ast_error(opt->check.errors, s_result,
          "specialization return type is not a subtype of the default return "
          "type");
        ast_error_continue(opt->check.errors, d_result,
          "default return type is defined here");
        result_ok = false;
      }

      ast_free_unattached(d_params_cmp);
      ast_free_unattached(d_result_cmp);
    }

    // Restore the specialization's type parameter data pointers.
    if(tp_count > 0)
    {
      s_tp = ast_child(s_typeparams);
      size_t i = 0;

      while(s_tp != NULL)
      {
        ast_setdata(s_tp, saved_data[i]);
        s_tp = ast_sibling(s_tp);
        i++;
      }

      ponyint_pool_free_size(tp_count * sizeof(ast_t*), saved_data);
    }

    if(!params_ok || !result_ok)
      return false;

    spec = ast_sibling(spec);
  }

  // A later specialization is unreachable when an earlier guard's constraint
  // is a supertype — everything matching later already matches earlier.
  ast_t* earlier = ast_sibling(default_method);

  while(earlier != NULL)
  {
    ast_t* e_guard = ast_childidx(earlier, 5);
    ast_t* later = ast_sibling(earlier);

    while(later != NULL)
    {
      ast_t* l_guard = ast_childidx(later, 5);
      ast_t* entity = opt->check.frame->type;
      bool e_local = program_is_local_method(entity, earlier);
      bool l_local = program_is_local_method(entity, later);

      if(e_local && l_local)
      {
        if(guard_shadows(e_guard, l_guard, opt))
        {
          ast_error(opt->check.errors, l_guard,
            "specialization is unreachable because a previous guard "
            "matches all the same types");
          ast_error_continue(opt->check.errors, e_guard,
            "this guard shadows the unreachable specialization");
          return false;
        }
      }
      else if(e_local != l_local)
      {
        guard_rel_t rel = guard_shadows_3val(e_guard, earlier,
          ast_childidx(earlier, 2), l_guard, later, ast_childidx(later, 2),
          opt);

        if(rel == GUARD_REL_YES)
        {
          ast_error(opt->check.errors, l_guard,
            "specialization is unreachable because a previous guard "
            "matches all the same types");
          ast_error_continue(opt->check.errors, e_guard,
            "this guard shadows the unreachable specialization");
          return false;
        }

        if(rel == GUARD_REL_INDETERMINATE)
        {
          ast_error(opt->check.errors, l_guard,
            "cannot decide whether a previous guard shadows this "
            "specialization");
          ast_error_continue(opt->check.errors, e_guard,
            "this earlier guard could not be compared");
          return false;
        }
      }

      later = ast_sibling(later);
    }

    earlier = ast_sibling(earlier);
  }

  return true;
}
