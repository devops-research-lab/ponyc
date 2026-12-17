#include "guard.h"
#include "alias.h"
#include "cap.h"
#include "reify.h"
#include "subtype.h"
#include "type_assume.h"
#include "typealias.h"
#include "typeparam.h"
#include "viewpoint.h"
#include "../ast/symtab.h"
#include "../../libponyrt/mem/pool.h"
#include "ponyassert.h"
#include <string.h>

typedef struct alias_visit_t
{
  ast_t* def;
  const struct alias_visit_t* prev;
} alias_visit_t;

typedef enum
{
  REFUTE_CAP_CONSTRAINT,
  REFUTE_CAP_SUB
} refute_cap_t;

typedef struct refute_cycle_t
{
  ast_t* l;
  ast_t* r;
  refute_cap_t cap_mode;
  const struct refute_cycle_t* prev;
} refute_cycle_t;

static bool alias_visit_has(const alias_visit_t* visit, ast_t* def)
{
  for(; visit != NULL; visit = visit->prev)
  {
    if(visit->def == def)
      return true;
  }

  return false;
}

static bool refute_cycle_has(const refute_cycle_t* cycle, ast_t* l, ast_t* r,
  refute_cap_t cap_mode)
{
  for(; cycle != NULL; cycle = cycle->prev)
  {
    if((cycle->cap_mode == cap_mode) &&
      type_assume_same(l, cycle->l, true) &&
      type_assume_same(r, cycle->r, true))
      return true;
  }

  return false;
}

static bool origin_belongs_to_owner(ast_t* origin, ast_t* owner)
{
  if((origin == NULL) || (owner == NULL))
    return false;

  if(ast_id(origin) != TK_IFTYPEGUARD)
    return false;

  for(ast_t* n = origin; n != NULL; n = ast_parent(n))
  {
    if(n == owner)
      return true;
  }

  return false;
}

void guard_strip_method_narrowings(ast_t* ast, ast_t* narrowing_owner)
{
  if((ast == NULL) || (narrowing_owner == NULL))
    return;

  pony_assert((ast_id(narrowing_owner) == TK_FUN) ||
    (ast_id(narrowing_owner) == TK_BE) ||
    (ast_id(narrowing_owner) == TK_NEW));

  if(ast_id(ast) == TK_TYPEPARAMREF)
  {
    ast_t* def = (ast_t*)ast_data(ast);
    bool changed = false;

    while((def != NULL) &&
      origin_belongs_to_owner(typeparam_origin(def), narrowing_owner))
    {
      ast_t* parent = typeparam_parent(def);

      if((parent == NULL) || (parent == def))
        break;

      def = parent;
      changed = true;
    }

    if(changed)
    {
      ast_setdata(ast, def);
      typeparam_set_cap(ast);
    }
  }

  for(ast_t* child = ast_child(ast); child != NULL; child = ast_sibling(child))
    guard_strip_method_narrowings(child, narrowing_owner);
}

static void rebind_method_tp_pass1(ast_t* ast, ast_t* src_tps, ast_t* dst_tps,
  size_t dst_count)
{
  if(ast == NULL)
    return;

  if(ast_id(ast) == TK_TYPEPARAMREF)
  {
    ast_t* def = (ast_t*)ast_data(ast);

    if(def != NULL)
    {
      int idx = typeparam_root_index(src_tps, typeparam_root(def));

      if((idx >= 0) && ((size_t)idx < dst_count))
        ast_setdata(ast, ast_childidx(dst_tps, (size_t)idx));
    }
  }

  for(ast_t* child = ast_child(ast); child != NULL; child = ast_sibling(child))
    rebind_method_tp_pass1(child, src_tps, dst_tps, dst_count);
}

static bool is_direct_child_of(ast_t* node, ast_t* list)
{
  for(ast_t* c = ast_child(list); c != NULL; c = ast_sibling(c))
  {
    if(c == node)
      return true;
  }

  return false;
}

static void rebind_method_tp_pass2(ast_t* ast, ast_t* dst_tps)
{
  if(ast == NULL)
    return;

  if(ast_id(ast) == TK_TYPEPARAMREF)
  {
    ast_t* def = (ast_t*)ast_data(ast);

    if((def != NULL) && is_direct_child_of(def, dst_tps))
      typeparam_set_cap(ast);
  }

  for(ast_t* child = ast_child(ast); child != NULL; child = ast_sibling(child))
    rebind_method_tp_pass2(child, dst_tps);
}

void guard_rebind_method_typeparams(ast_t* ast, ast_t* src_tps,
  ast_t* dst_tps)
{
  if((ast == NULL) || (src_tps == NULL) || (dst_tps == NULL))
    return;

  size_t dst_count = ast_childcount(dst_tps);

  if(dst_count == 0)
    return;

  rebind_method_tp_pass1(ast, src_tps, dst_tps, dst_count);
  rebind_method_tp_pass2(ast, dst_tps);
}

ast_t* guard_dup_rebound_typeparams(ast_t* tps)
{
  if(tps == NULL)
    return NULL;

  ast_t* dup = ast_dup(tps);

  if(ast_id(dup) == TK_TYPEPARAMS)
    guard_rebind_method_typeparams(dup, tps, dup);

  return dup;
}

// Type-closed predicate (see "Pony evaluates `iftype` clauses using four-valued
// evaluation and constructive refutation" in design/PONY_LANGUAGE_DESIGN.md).
static bool is_type_closed_rec(ast_t* type, const alias_visit_t* visit,
  pass_opt_t* opt)
{
  if(type == NULL)
    return true;

  switch(ast_id(type))
  {
    case TK_TYPEPARAMREF:
    case TK_THISTYPE:
      return false;

    case TK_NOMINAL:
    {
      ast_t* typeargs = ast_childidx(type, 2);

      for(ast_t* arg = ast_child(typeargs); arg != NULL;
        arg = ast_sibling(arg))
      {
        if(!is_type_closed_rec(arg, visit, opt))
          return false;
      }

      return true;
    }

    case TK_TYPEALIASREF:
    {
      ast_t* def = (ast_t*)ast_data(type);

      if(def == NULL)
        return true;

      ast_t* typeargs = ast_childidx(type, 1);
      bool has_occurring_this = false;
      bool all_occurring_closed = true;
      size_t i = 0;

      for(ast_t* arg = ast_child(typeargs); arg != NULL;
        arg = ast_sibling(arg), i++)
      {
        if(typealias_param_paths(def, i) == 0)
          continue;

        if(!is_type_closed_rec(arg, visit, opt))
        {
          all_occurring_closed = false;

          if(type_contains_thistype(arg))
            has_occurring_this = true;
        }
      }

      if(all_occurring_closed)
        return true;

      // Unfold at most once per path when `this` might simplify away.
      if(has_occurring_this && !alias_visit_has(visit, def))
      {
        ast_t* unfolded = typealias_unfold(type);

        if(unfolded != NULL)
        {
          alias_visit_t next = { def, visit };
          bool closed = is_type_closed_rec(unfolded, &next, opt);
          ast_free_unattached(unfolded);
          return closed;
        }
      }

      return false;
    }

    case TK_ARROW:
    {
      AST_GET_CHILDREN(type, left, right);

      if(type_contains_thistype(type))
      {
        ast_t* simplified = viewpoint_type_arrow(left, right,
          ast_checkflag(type, AST_FLAG_ARROW_EPH_VAL), opt);

        if((simplified != NULL) && !type_contains_thistype(simplified))
        {
          bool closed = is_type_closed_rec(simplified, visit, opt);
          ast_free_unattached(simplified);
          return closed;
        }

        if(simplified != NULL)
          ast_free_unattached(simplified);
      }

      return is_type_closed_rec(left, visit, opt) &&
        is_type_closed_rec(right, visit, opt);
    }

    case TK_UNIONTYPE:
    case TK_ISECTTYPE:
    case TK_TUPLETYPE:
    {
      for(ast_t* child = ast_child(type); child != NULL;
        child = ast_sibling(child))
      {
        if(!is_type_closed_rec(child, visit, opt))
          return false;
      }

      return true;
    }

    case TK_FUNTYPE:
    {
      AST_GET_CHILDREN(type, cap, typeparams, params, result);

      for(ast_t* p = ast_child(params); p != NULL; p = ast_sibling(p))
      {
        if(!is_type_closed_rec(p, visit, opt))
          return false;
      }

      return is_type_closed_rec(result, visit, opt);
    }

    default:
      return true;
  }
}

static bool is_type_closed(ast_t* type, pass_opt_t* opt)
{
  return is_type_closed_rec(type, NULL, opt);
}

static bool add_cap_pair(token_id cap, token_id eph, token_id* caps,
  token_id* ephs, int* count)
{
  cap_aliasing(&cap, &eph);

  for(int i = 0; i < *count; i++)
  {
    if((caps[i] == cap) && (ephs[i] == eph))
      return true;
  }

  if(*count == CAP_SPLIT_MAX)
    return false;

  caps[*count] = cap;
  ephs[*count] = eph;
  (*count)++;
  return true;
}

static void apply_outer_eph(token_id outer_eph, token_id* cap, token_id* eph)
{
  if(outer_eph == TK_EPHEMERAL)
  {
    *eph = TK_EPHEMERAL;
    cap_aliasing(cap, eph);
  }
  else if(outer_eph == TK_ALIASED)
  {
    if(*eph == TK_EPHEMERAL)
    {
      // (iso^)! -> iso, (trn^)! -> trn
      *eph = TK_NONE;
    } else {
      *eph = TK_ALIASED;
      cap_aliasing(cap, eph);
    }
  } else {
    cap_aliasing(cap, eph);
  }
}

// Enumerate every concrete (cap, eph) pair that a type can have under open
// instantiation, returning false conservatively if enumeration is incomplete.
static bool guard_possible_caps_rec(ast_t* type, token_id* caps,
  token_id* ephs, int* count, const alias_visit_t* visit)
{
  if(type == NULL)
    return false;

  token_id members[6];

  switch(ast_id(type))
  {
    case TK_ISO:
    case TK_TRN:
    case TK_REF:
    case TK_VAL:
    case TK_BOX:
    case TK_TAG:
      return add_cap_pair(ast_id(type), TK_NONE, caps, ephs, count);

    case TK_THISTYPE:
    {
      static const token_id this_caps[3] = { TK_REF, TK_VAL, TK_BOX };

      for(int i = 0; i < 3; i++)
      {
        if(!add_cap_pair(this_caps[i], TK_NONE, caps, ephs, count))
          return false;
      }

      return true;
    }

    case TK_NOMINAL:
    {
      token_id cap = type_cap(type);
      token_id eph = type_eph(type);

      if(cap == TK_NONE)
        return false;

      int n = cap_set_members(cap, members);

      for(int i = 0; i < n; i++)
      {
        if(!add_cap_pair(members[i], eph, caps, ephs, count))
          return false;
      }

      return true;
    }

    case TK_TYPEPARAMREF:
    {
      token_id start_cap = type_start_cap(type);
      token_id outer_eph = type_eph(type);

      if(start_cap == TK_NONE)
        return false;

      // cap_series_replay_split uses each view entry's recorded in_eph rather
      // than start_eph, so be conservative when a view entry exists and start
      // allows iso/trn.
      if(!cap_series_empty(type) && cap_series_has_view(type) &&
        cap_has_iso_or_trn(start_cap))
        return false;

      int n = cap_set_members(start_cap, members);

      for(int i = 0; i < n; i++)
      {
        token_id m = members[i];
        int eph_variants = ((m == TK_ISO) || (m == TK_TRN)) ? 2 : 1;

        for(int v = 0; v < eph_variants; v++)
        {
          token_id base_cap = m;
          token_id base_eph = (v == 1) ? TK_EPHEMERAL : TK_NONE;

          if(cap_series_empty(type))
          {
            apply_outer_eph(outer_eph, &base_cap, &base_eph);

            if(!add_cap_pair(base_cap, base_eph, caps, ephs, count))
              return false;
          } else {
            token_id r_caps[CAP_SPLIT_MAX];
            token_id r_ephs[CAP_SPLIT_MAX];
            int r_count = 0;

            if(!cap_series_replay_split(type, base_cap, base_eph, r_caps,
              r_ephs, &r_count))
              return false;

            bool has_conv = cap_series_has_conversion(type);

            for(int j = 0; j < r_count; j++)
            {
              token_id rc = r_caps[j];
              token_id re = r_ephs[j];

              if(has_conv && ((rc == TK_ISO) || (rc == TK_TRN)))
              {
                // cap_series_replay_split overwrites ephemerality with
                // type_eph(type) on a conversion, losing an ephemeral input
                // (e.g. Id[Foo iso^] iso! -> Foo iso). Combine base_eph with
                // outer_eph directly.
                re = base_eph;
                apply_outer_eph(outer_eph, &rc, &re);
              } else {
                cap_aliasing(&rc, &re);
              }

              if(!add_cap_pair(rc, re, caps, ephs, count))
                return false;
            }
          }
        }
      }

      return true;
    }

    case TK_UNIONTYPE:
    case TK_ISECTTYPE:
    {
      for(ast_t* child = ast_child(type); child != NULL;
        child = ast_sibling(child))
      {
        if(!guard_possible_caps_rec(child, caps, ephs, count, visit))
          return false;
      }

      return *count > 0;
    }

    case TK_TYPEALIASREF:
    {
      ast_t* def = (ast_t*)ast_data(type);

      if((def == NULL) || alias_visit_has(visit, def))
        return false;

      ast_t* unfolded = typealias_unfold(type);

      if(unfolded == NULL)
        return false;

      alias_visit_t next = { def, visit };
      bool ok = guard_possible_caps_rec(unfolded, caps, ephs, count, &next);
      ast_free_unattached(unfolded);
      return ok;
    }

    case TK_ARROW:
    {
      AST_GET_CHILDREN(type, left, right);
      token_id l_caps[CAP_SPLIT_MAX];
      token_id l_ephs[CAP_SPLIT_MAX];
      token_id r_caps[CAP_SPLIT_MAX];
      token_id r_ephs[CAP_SPLIT_MAX];
      int l_count = 0;
      int r_count = 0;

      if(!guard_possible_caps_rec(left, l_caps, l_ephs, &l_count, visit) ||
        !guard_possible_caps_rec(right, r_caps, r_ephs, &r_count, visit))
        return false;

      bool eph_val = ast_checkflag(type, AST_FLAG_ARROW_EPH_VAL);

      for(int i = 0; i < l_count; i++)
      {
        token_id lc = l_caps[i];
        token_id le = l_ephs[i];

        if(eph_val && (le == TK_EPHEMERAL) &&
          ((lc == TK_ISO) || (lc == TK_TRN)))
        {
          lc = TK_VAL;
          le = TK_NONE;
        }

        for(int j = 0; j < r_count; j++)
        {
          token_id c = r_caps[j];
          token_id e = r_ephs[j];

          if(cap_view_upper(lc, le, &c, &e))
          {
            if(!add_cap_pair(c, e, caps, ephs, count))
              return false;
          }
        }
      }

      return *count > 0;
    }

    default:
      return false;
  }
}

static bool is_pointer_none_or_open_rec(ast_t* type,
  const alias_visit_t* visit, pass_opt_t* opt)
{
  while((type != NULL) && (ast_id(type) == TK_ARROW))
    type = ast_childidx(type, 1);

  if(type == NULL)
    return false;

  if(ast_id(type) == TK_TYPEALIASREF)
  {
    ast_t* def = (ast_t*)ast_data(type);

    if((def == NULL) || alias_visit_has(visit, def))
      return false;

    ast_t* unfolded = typealias_unfold(type);

    if(unfolded == NULL)
      return false;

    alias_visit_t next = { def, visit };
    bool ok = is_pointer_none_or_open_rec(unfolded, &next, opt);
    ast_free_unattached(unfolded);
    return ok;
  }

  if((ast_id(type) != TK_NOMINAL) || !is_pointer(type))
    return false;

  ast_t* typeargs = ast_childidx(type, 2);
  ast_t* arg = ast_child(typeargs);

  if(arg == NULL)
    return false;

  if(is_none(arg))
    return true;

  return !is_type_closed(arg, opt);
}

static bool is_pointer_none_or_open(ast_t* type, pass_opt_t* opt)
{
  return is_pointer_none_or_open_rec(type, NULL, opt);
}

static bool type_may_be_bare(ast_t* type, pass_opt_t* opt)
{
  if(type == NULL)
    return false;

  if(is_bare(type, opt))
    return true;

  if(ast_id(type) == TK_TYPEPARAMREF)
  {
    ast_t* upper = typeparam_upper(type);
    bool bare = (upper != NULL) && is_bare(upper, opt);
    ast_free_unattached(upper);
    return bare;
  }

  return false;
}

// Keep in sync with subtype.c (is_nominal_sub_entity and
// pre_boundary_local_refutes): removing the bare <: Pointer[None] exception
// from only one side causes false or missed guard refutation.
static bool is_bare_pointer_exception(ast_t* a, ast_t* b, pass_opt_t* opt)
{
  return (type_may_be_bare(a, opt) && is_pointer_none_or_open(b, opt)) ||
    (type_may_be_bare(b, opt) && is_pointer_none_or_open(a, opt));
}

static bool guard_caps_incompatible(ast_t* l, ast_t* r, refute_cap_t cap_mode,
  pass_opt_t* opt)
{
  if(type_may_be_bare(l, opt) && is_pointer_none_or_open(r, opt))
    return false;

  token_id l_caps[CAP_SPLIT_MAX];
  token_id l_ephs[CAP_SPLIT_MAX];
  token_id r_caps[CAP_SPLIT_MAX];
  token_id r_ephs[CAP_SPLIT_MAX];
  int l_count = 0;
  int r_count = 0;

  if(!guard_possible_caps_rec(l, l_caps, l_ephs, &l_count, NULL) ||
    !guard_possible_caps_rec(r, r_caps, r_ephs, &r_count, NULL))
    return false;

  cap_compare_t* cmp = (cap_mode == REFUTE_CAP_SUB) ?
    is_cap_sub_cap : is_cap_sub_cap_constraint;

  for(int i = 0; i < l_count; i++)
  {
    for(int j = 0; j < r_count; j++)
    {
      if(cmp(l_caps[i], l_ephs[i], r_caps[j], r_ephs[j]))
        return false;
    }
  }

  return true;
}

// Whether two non-tuple, non-union atoms in an intersection (a & b) have no
// common concrete capability instantiation under constraint matching.
static bool caps_intersection_empty(ast_t* a, ast_t* b, pass_opt_t* opt)
{
  if(is_bare_pointer_exception(a, b, opt))
    return false;

  token_id a_caps[CAP_SPLIT_MAX];
  token_id a_ephs[CAP_SPLIT_MAX];
  token_id b_caps[CAP_SPLIT_MAX];
  token_id b_ephs[CAP_SPLIT_MAX];
  int a_count = 0;
  int b_count = 0;

  if(!guard_possible_caps_rec(a, a_caps, a_ephs, &a_count, NULL) ||
    !guard_possible_caps_rec(b, b_caps, b_ephs, &b_count, NULL))
    return false;

  static const token_id all_caps[8] = {
    TK_ISO, TK_ISO, TK_TRN, TK_TRN, TK_REF, TK_VAL, TK_BOX, TK_TAG
  };
  static const token_id all_ephs[8] = {
    TK_EPHEMERAL, TK_NONE, TK_EPHEMERAL, TK_NONE,
    TK_NONE, TK_NONE, TK_NONE, TK_NONE
  };

  for(int k = 0; k < 8; k++)
  {
    bool in_a = false;
    bool in_b = false;

    for(int i = 0; !in_a && (i < a_count); i++)
      in_a = is_cap_sub_cap_constraint(all_caps[k], all_ephs[k],
        a_caps[i], a_ephs[i]);

    if(!in_a)
      continue;

    for(int j = 0; !in_b && (j < b_count); j++)
      in_b = is_cap_sub_cap_constraint(all_caps[k], all_ephs[k],
        b_caps[j], b_ephs[j]);

    if(in_b)
      return false;
  }

  return true;
}

static bool entity_provides_def(ast_t* entity_def, ast_t* target_def)
{
  if(entity_def == target_def)
    return true;

  switch(ast_id(entity_def))
  {
    case TK_CLASS:
    case TK_ACTOR:
    case TK_PRIMITIVE:
    case TK_TRAIT:
    case TK_INTERFACE:
      break;

    default:
      return false;
  }

  ast_t* provides = ast_childidx(entity_def, 3);

  for(ast_t* p = ast_child(provides); p != NULL; p = ast_sibling(p))
  {
    if(ast_id(p) == TK_NOMINAL)
    {
      ast_t* p_def = (ast_t*)ast_data(p);

      if((p_def != NULL) && entity_provides_def(p_def, target_def))
        return true;
    }
  }

  return false;
}

static bool is_concrete_nominal_def(ast_t* def)
{
  if(def == NULL)
    return false;

  switch(ast_id(def))
  {
    case TK_CLASS:
    case TK_ACTOR:
    case TK_PRIMITIVE:
    case TK_STRUCT:
      return true;

    default:
      return false;
  }
}

static bool guard_provable_rec(ast_t* l, ast_t* r, bool* indet,
  const alias_visit_t* visit, pass_opt_t* opt)
{
  if(ast_id(l) == TK_TYPEALIASREF)
  {
    ast_t* def = (ast_t*)ast_data(l);

    if((def != NULL) && !alias_visit_has(visit, def))
    {
      ast_t* unfolded = typealias_unfold(l);

      if(unfolded != NULL)
      {
        alias_visit_t next = { def, visit };
        bool ok = guard_provable_rec(unfolded, r, indet, &next, opt);
        ast_free_unattached(unfolded);
        return ok;
      }
    }
  }

  if(ast_id(r) == TK_TYPEALIASREF)
  {
    ast_t* def = (ast_t*)ast_data(r);

    if((def != NULL) && !alias_visit_has(visit, def))
    {
      ast_t* unfolded = typealias_unfold(r);

      if(unfolded != NULL)
      {
        alias_visit_t next = { def, visit };
        bool ok = guard_provable_rec(l, unfolded, indet, &next, opt);
        ast_free_unattached(unfolded);
        return ok;
      }
    }
  }

  if(ast_id(l) == TK_UNIONTYPE)
  {
    bool all_ok = true;
    bool any_indet = false;

    for(ast_t* child = ast_child(l); child != NULL; child = ast_sibling(child))
    {
      bool child_indet = false;

      if(!guard_provable_rec(child, r, &child_indet, visit, opt))
      {
        all_ok = false;

        if(!child_indet)
        {
          *indet = false;
          return false;
        }

        any_indet = true;
      }
    }

    *indet = !all_ok && any_indet;
    return all_ok;
  }

  if(ast_id(r) == TK_ISECTTYPE)
  {
    bool all_ok = true;
    bool any_indet = false;

    for(ast_t* child = ast_child(r); child != NULL; child = ast_sibling(child))
    {
      bool child_indet = false;

      if(!guard_provable_rec(l, child, &child_indet, visit, opt))
      {
        all_ok = false;

        if(!child_indet)
        {
          *indet = false;
          return false;
        }

        any_indet = true;
      }
    }

    *indet = !all_ok && any_indet;
    return all_ok;
  }

  bool stopped = false;
  bool ok = is_subtype_constraint_noting_guard(l, r, &stopped, opt);
  *indet = !ok && stopped;
  return ok;
}

static bool guard_provable(ast_t* l, ast_t* r, bool* indet, pass_opt_t* opt)
{
  return guard_provable_rec(l, r, indet, NULL, opt);
}

typedef struct ast_vec_t
{
  ast_t* stack[32];
  ast_t** items;
  size_t count;
  size_t cap;
} ast_vec_t;

static void ast_vec_init(ast_vec_t* v)
{
  v->items = v->stack;
  v->count = 0;
  v->cap = 32;
}

static void ast_vec_push(ast_vec_t* v, ast_t* item)
{
  if(v->count == v->cap)
  {
    size_t new_cap = v->cap * 2;
    ast_t** next;

    if(v->items == v->stack)
    {
      next = (ast_t**)ponyint_pool_alloc_size(new_cap * sizeof(ast_t*));
      memcpy(next, v->stack, v->count * sizeof(ast_t*));
    } else {
      next = (ast_t**)ponyint_pool_realloc_size(v->cap * sizeof(ast_t*),
        new_cap * sizeof(ast_t*), v->items);
    }

    v->items = next;
    v->cap = new_cap;
  }

  v->items[v->count++] = item;
}

static void ast_vec_free(ast_vec_t* v)
{
  if(v->items != v->stack)
    ponyint_pool_free_size(v->cap * sizeof(ast_t*), v->items);
}

typedef struct conj_atom_t
{
  ast_t* type;
  bool from_r_tp;
} conj_atom_t;

typedef struct conj_atom_vec_t
{
  conj_atom_t* items;
  size_t count;
  size_t cap;
  conj_atom_t stack[32];
} conj_atom_vec_t;

static void conj_atom_vec_init(conj_atom_vec_t* v)
{
  v->items = v->stack;
  v->count = 0;
  v->cap = 32;
}

static void conj_atom_vec_push(conj_atom_vec_t* v, ast_t* type, bool from_r_tp)
{
  if(v->count == v->cap)
  {
    size_t new_cap = v->cap * 2;
    conj_atom_t* next;

    if(v->items == v->stack)
    {
      next = (conj_atom_t*)ponyint_pool_alloc_size(
        new_cap * sizeof(conj_atom_t));
      memcpy(next, v->stack, v->count * sizeof(conj_atom_t));
    } else {
      next = (conj_atom_t*)ponyint_pool_realloc_size(
        v->cap * sizeof(conj_atom_t), new_cap * sizeof(conj_atom_t), v->items);
    }

    v->items = next;
    v->cap = new_cap;
  }

  v->items[v->count].type = type;
  v->items[v->count].from_r_tp = from_r_tp;
  v->count++;
}

static void conj_atom_vec_free(conj_atom_vec_t* v)
{
  if(v->items != v->stack)
    ponyint_pool_free_size(v->cap * sizeof(conj_atom_t), v->items);
}

static ast_t* extract_constraint_upper(ast_t* type, bool* owned);

static bool conjunction_unsatisfiable(ast_t* a, bool a_from_r_tp, ast_t* b,
  bool b_from_r_tp, refute_cap_t cap_mode, bool* indet,
  const alias_visit_t* visit, const refute_cycle_t* cycles, pass_opt_t* opt);

static bool guard_refute(ast_t* l, ast_t* r, refute_cap_t cap_mode,
  bool* indet, const refute_cycle_t* cycles, pass_opt_t* opt);

// Return true when two non-union, non-isect, non-alias atoms cannot share a
// common inhabitant under `cap_mode`.
static bool atom_pair_unsatisfiable(ast_t* a, bool a_from_r_tp, ast_t* b,
  bool b_from_r_tp, refute_cap_t cap_mode, bool* indet,
  const alias_visit_t* visit, const refute_cycle_t* cycles, pass_opt_t* opt)
{
  if((a == NULL) || (b == NULL))
    return false;

  // Tuples run before bare checks because is_bare recurses into tuple
  // elements.
  if((ast_id(a) == TK_TUPLETYPE) || (ast_id(b) == TK_TUPLETYPE))
  {
    if((ast_id(a) == TK_TUPLETYPE) && (ast_id(b) == TK_TUPLETYPE))
    {
      if(ast_childcount(a) != ast_childcount(b))
        return true;

      ast_t* ca = ast_child(a);
      ast_t* cb = ast_child(b);

      while((ca != NULL) && (cb != NULL))
      {
        if(conjunction_unsatisfiable(ca, a_from_r_tp, cb, b_from_r_tp,
          cap_mode, indet, visit, cycles, opt))
          return true;

        ca = ast_sibling(ca);
        cb = ast_sibling(cb);
      }

      return false;
    }

    ast_t* tup = (ast_id(a) == TK_TUPLETYPE) ? a : b;
    bool tup_from_r = (ast_id(a) == TK_TUPLETYPE) ? a_from_r_tp : b_from_r_tp;
    ast_t* other = (ast_id(a) == TK_TUPLETYPE) ? b : a;
    bool other_from_r = (ast_id(a) == TK_TUPLETYPE) ? b_from_r_tp : a_from_r_tp;
    ast_t* other_base = other;

    while(ast_id(other_base) == TK_ARROW)
      other_base = ast_childidx(other_base, 1);

    if(ast_id(other_base) == TK_NOMINAL)
    {
      top_type_status_t top = is_top_type_emptiness(other_base, true, opt);

      if(top == TOP_TYPE_YES)
      {
        for(ast_t* tc = ast_child(tup); tc != NULL; tc = ast_sibling(tc))
        {
          if(conjunction_unsatisfiable(tc, tup_from_r, other, other_from_r,
            cap_mode, indet, visit, cycles, opt))
            return true;
        }

        return false;
      }

      if(top == TOP_TYPE_INDET)
      {
        *indet = true;
        return false;
      }

      if(top == TOP_TYPE_MAYBE)
        return false;

      return true;
    }

    return false;
  }

  bool a_bare = is_bare(a, opt);
  bool b_bare = is_bare(b, opt);

  if(a_bare != b_bare)
  {
    if(is_bare_pointer_exception(a, b, opt))
      return false;

    return true;
  }

  if((cap_mode == REFUTE_CAP_CONSTRAINT) && caps_intersection_empty(a, b, opt))
    return true;

  bool cap_stripped = false;

  while(ast_id(a) == TK_ARROW)
  {
    a = ast_childidx(a, 1);
    cap_stripped = true;
  }

  while(ast_id(b) == TK_ARROW)
  {
    b = ast_childidx(b, 1);
    cap_stripped = true;
  }

  if((ast_id(a) != TK_NOMINAL) || (ast_id(b) != TK_NOMINAL))
    return false;

  ast_t* a_def = (ast_t*)ast_data(a);
  ast_t* b_def = (ast_t*)ast_data(b);

  if((a_def == NULL) || (b_def == NULL))
    return false;

  bool a_conc = is_concrete_nominal_def(a_def);
  bool b_conc = is_concrete_nominal_def(b_def);

  if(a_conc && b_conc)
  {
    if(a_def != b_def)
    {
      if(is_bare_pointer_exception(a, b, opt))
        return false;

      return true;
    }

    ast_t* a_arg = ast_child(ast_childidx(a, 2));
    ast_t* b_arg = ast_child(ast_childidx(b, 2));

    while((a_arg != NULL) && (b_arg != NULL))
    {
      if(guard_refute(a_arg, b_arg, REFUTE_CAP_SUB, indet, cycles, opt) ||
        guard_refute(b_arg, a_arg, REFUTE_CAP_SUB, indet, cycles, opt))
        return true;

      a_arg = ast_sibling(a_arg);
      b_arg = ast_sibling(b_arg);
    }

    return false;
  }

  if(a_conc != b_conc)
  {
    ast_t* conc = a_conc ? a : b;
    ast_t* conc_def = a_conc ? a_def : b_def;
    ast_t* abs = a_conc ? b : a;
    ast_t* abs_def = a_conc ? b_def : a_def;
    bool abs_from_r_tp = a_conc ? b_from_r_tp : a_from_r_tp;

    if(ast_id(abs_def) == TK_TRAIT)
    {
      if((ast_id(conc_def) == TK_STRUCT) ||
        !entity_provides_def(conc_def, abs_def))
        return true;

      if(!cap_stripped && is_type_closed(conc, opt) && is_type_closed(abs, opt))
      {
        bool stopped = false;
        bool ok = is_subtype_ignore_cap_noting_guard(conc, abs, &stopped, opt);

        if(!ok && !stopped)
          return true;

        if(stopped)
          *indet = true;
      }

      return false;
    }

    if(ast_id(abs_def) == TK_INTERFACE)
    {
      if((ast_id(conc_def) == TK_STRUCT) ||
        ast_has_annotation(conc_def, "nosupertype", opt->strtab))
        return true;

      // Structural interface subtyping with iftype specializations is not
      // transitive (C <: I1 and I1 <: I2 does not imply C <: I2), so skip
      // structural refutation against an interface upper bound expanded from
      // a right-side type parameter.
      if(!abs_from_r_tp && !cap_stripped && is_type_closed(conc, opt) &&
        is_type_closed(abs, opt))
      {
        bool stopped = false;
        bool ok = is_subtype_ignore_cap_noting_guard(conc, abs, &stopped, opt);

        if(!ok && !stopped)
          return true;

        if(stopped)
          *indet = true;
      }

      return false;
    }
  }

  return false;
}

static void collect_conjunction_atoms(ast_t* type, bool is_r_side,
  bool from_r_tp, conj_atom_vec_t* atoms, ast_vec_t* owned,
  const alias_visit_t* visit, const alias_visit_t* tp_visit)
{
  if(type == NULL)
    return;

  if(ast_id(type) == TK_TYPEALIASREF)
  {
    ast_t* def = (ast_t*)ast_data(type);

    if((def != NULL) && !alias_visit_has(visit, def))
    {
      ast_t* unfolded = typealias_unfold(type);

      if(unfolded != NULL)
      {
        ast_vec_push(owned, unfolded);
        alias_visit_t next = { def, visit };
        collect_conjunction_atoms(unfolded, is_r_side, from_r_tp, atoms, owned,
          &next, tp_visit);
        return;
      }
    }
  }

  if(ast_id(type) == TK_TYPEPARAMREF)
  {
    ast_t* def = (ast_t*)ast_data(type);
    ast_t* root = (def != NULL) ? typeparam_root(def) : NULL;

    if((root != NULL) && !alias_visit_has(tp_visit, root))
    {
      bool u_owned = false;
      ast_t* upper = extract_constraint_upper(type, &u_owned);

      if((upper != NULL) && (upper != type))
      {
        if(u_owned)
          ast_vec_push(owned, upper);

        alias_visit_t next_tp = { root, tp_visit };
        collect_conjunction_atoms(upper, is_r_side, from_r_tp || is_r_side,
          atoms, owned, visit, &next_tp);
        return;
      }
    }
  }

  if(ast_id(type) == TK_ISECTTYPE)
  {
    for(ast_t* child = ast_child(type); child != NULL;
      child = ast_sibling(child))
      collect_conjunction_atoms(child, is_r_side, from_r_tp, atoms, owned,
        visit, tp_visit);

    return;
  }

  conj_atom_vec_push(atoms, type, from_r_tp);
}

static bool conjunction_unsatisfiable(ast_t* a, bool a_from_r_tp, ast_t* b,
  bool b_from_r_tp, refute_cap_t cap_mode, bool* indet,
  const alias_visit_t* visit, const refute_cycle_t* cycles, pass_opt_t* opt)
{
  if((a == NULL) && (b == NULL))
    return false;

  if((a != NULL) && (ast_id(a) == TK_TYPEALIASREF))
  {
    ast_t* def = (ast_t*)ast_data(a);

    if((def != NULL) && !alias_visit_has(visit, def))
    {
      ast_t* unfolded = typealias_unfold(a);

      if(unfolded != NULL)
      {
        alias_visit_t next = { def, visit };
        bool res = conjunction_unsatisfiable(unfolded, a_from_r_tp, b,
          b_from_r_tp, cap_mode, indet, &next, cycles, opt);
        ast_free_unattached(unfolded);
        return res;
      }
    }
  }

  if((b != NULL) && (ast_id(b) == TK_TYPEALIASREF))
  {
    ast_t* def = (ast_t*)ast_data(b);

    if((def != NULL) && !alias_visit_has(visit, def))
    {
      ast_t* unfolded = typealias_unfold(b);

      if(unfolded != NULL)
      {
        alias_visit_t next = { def, visit };
        bool res = conjunction_unsatisfiable(a, a_from_r_tp, unfolded,
          b_from_r_tp, cap_mode, indet, &next, cycles, opt);
        ast_free_unattached(unfolded);
        return res;
      }
    }
  }

  if((a != NULL) && (ast_id(a) == TK_UNIONTYPE))
  {
    bool all_unsat = true;
    bool any_indet = false;
    bool any_definite_sat = false;

    for(ast_t* child = ast_child(a); child != NULL; child = ast_sibling(child))
    {
      bool child_indet = false;

      if(!conjunction_unsatisfiable(child, a_from_r_tp, b, b_from_r_tp,
        cap_mode, &child_indet, visit, cycles, opt))
      {
        all_unsat = false;

        if(child_indet)
          any_indet = true;
        else
          any_definite_sat = true;
      }
    }

    if(!all_unsat && any_indet && !any_definite_sat)
      *indet = true;

    return all_unsat;
  }

  if((b != NULL) && (ast_id(b) == TK_UNIONTYPE))
  {
    bool all_unsat = true;
    bool any_indet = false;
    bool any_definite_sat = false;

    for(ast_t* child = ast_child(b); child != NULL; child = ast_sibling(child))
    {
      bool child_indet = false;

      if(!conjunction_unsatisfiable(a, a_from_r_tp, child, b_from_r_tp,
        cap_mode, &child_indet, visit, cycles, opt))
      {
        all_unsat = false;

        if(child_indet)
          any_indet = true;
        else
          any_definite_sat = true;
      }
    }

    if(!all_unsat && any_indet && !any_definite_sat)
      *indet = true;

    return all_unsat;
  }

  conj_atom_vec_t atoms;
  ast_vec_t owned;
  conj_atom_vec_init(&atoms);
  ast_vec_init(&owned);

  collect_conjunction_atoms(a, false, a_from_r_tp, &atoms, &owned, visit, NULL);
  collect_conjunction_atoms(b, true, b_from_r_tp, &atoms, &owned, visit, NULL);

  bool unsat = false;

  for(size_t i = 0; !unsat && (i < atoms.count); i++)
  {
    if(ast_id(atoms.items[i].type) == TK_UNIONTYPE)
    {
      bool all_u = true;
      bool any_i = false;
      bool any_definite_sat = false;

      for(ast_t* member = ast_child(atoms.items[i].type); member != NULL;
        member = ast_sibling(member))
      {
        bool member_unsat = false;
        bool member_indet = false;

        for(size_t j = 0; !member_unsat && (j < atoms.count); j++)
        {
          if(j == i)
            continue;

          if(conjunction_unsatisfiable(member, atoms.items[i].from_r_tp,
            atoms.items[j].type, atoms.items[j].from_r_tp, cap_mode,
            &member_indet, visit, cycles, opt))
            member_unsat = true;
        }

        if(!member_unsat)
        {
          all_u = false;

          if(member_indet)
            any_i = true;
          else
            any_definite_sat = true;
        }
      }

      if(all_u)
        unsat = true;
      else if(any_i && !any_definite_sat)
        *indet = true;
    }
  }

  for(size_t i = 0; !unsat && (i < atoms.count); i++)
  {
    if(ast_id(atoms.items[i].type) == TK_UNIONTYPE)
      continue;

    for(size_t j = i + 1; !unsat && (j < atoms.count); j++)
    {
      if(ast_id(atoms.items[j].type) == TK_UNIONTYPE)
        continue;

      if(atom_pair_unsatisfiable(atoms.items[i].type, atoms.items[i].from_r_tp,
        atoms.items[j].type, atoms.items[j].from_r_tp, cap_mode, indet, visit,
        cycles, opt))
        unsat = true;
    }
  }

  for(size_t i = 0; i < owned.count; i++)
    ast_free_unattached(owned.items[i]);

  conj_atom_vec_free(&atoms);
  ast_vec_free(&owned);
  return unsat;
}

static ast_t* extract_constraint_upper(ast_t* type, bool* owned)
{
  *owned = false;

  if(type == NULL)
    return NULL;

  if(ast_id(type) == TK_TYPEPARAMREF)
  {
    *owned = true;
    ast_t* upper = typeparam_upper(type);

    // An aliased type parameter `B!` whose constraint permits iso or trn can
    // be instantiated with an ephemeral value (`(iso^)! = iso`, `(trn^)! =
    // trn`), whereas `typeparam_upper(B!)` produces a nominal carrying `!`
    // that aliases iso->tag and trn->box. Union with the unaliased upper bound
    // so both ephemeral and non-ephemeral instantiations remain represented.
    if((upper != NULL) && (type_eph(type) == TK_ALIASED) &&
      (cap_has_iso_or_trn(type_start_cap(type)) ||
        cap_has_iso_or_trn(type_cap(type))))
    {
      ast_t* unaliased = ast_dup(type);
      type_set_eph(unaliased, TK_NONE);
      ast_t* upper_unaliased = typeparam_upper(unaliased);
      ast_free_unattached(unaliased);

      if(upper_unaliased != NULL)
      {
        ast_t* both = ast_from(type, TK_UNIONTYPE);
        ast_append(both, upper);
        ast_append(both, upper_unaliased);
        return both;
      }
    }

    return upper;
  }

  return type;
}

static bool refute_by_conjunction(ast_t* l, ast_t* r, refute_cap_t cap_mode,
  bool* indet, const refute_cycle_t* cycles, pass_opt_t* opt)
{
  bool l_owned = false;
  ast_t* l_upper = extract_constraint_upper(l, &l_owned);

  bool unsat = conjunction_unsatisfiable(l_upper, false, r, false, cap_mode,
    indet, NULL, cycles, opt);

  if(l_owned)
    ast_free_unattached(l_upper);

  return unsat;
}

static bool bare_lambda_refute(ast_t* l, ast_t* l_def, ast_t* r, ast_t* r_def,
  bool* indet, const refute_cycle_t* cycles, pass_opt_t* opt)
{
  if((ast_id(l_def) != TK_INTERFACE) || (ast_id(r_def) != TK_INTERFACE))
    return false;

  const char* apply_name = stringtab(opt->strtab, "apply");
  ast_t* l_apply = ast_get(l_def, apply_name, NULL);
  ast_t* r_apply = ast_get(r_def, apply_name, NULL);

  if((l_apply == NULL) || (r_apply == NULL) ||
    (ast_id(l_apply) != TK_FUN) || (ast_id(r_apply) != TK_FUN))
    return false;

  ast_t* l_reified = NULL;
  ast_t* r_reified = NULL;
  ast_t* l_typeargs = ast_childidx(l, 2);
  ast_t* r_typeargs = ast_childidx(r, 2);

  if(ast_childcount(l_typeargs) > 0)
  {
    l_reified = reify(l_apply, ast_childidx(l_def, 1), l_typeargs, NULL, true);

    if(l_reified == NULL)
      return false;

    l_apply = l_reified;
  }

  if(ast_childcount(r_typeargs) > 0)
  {
    r_reified = reify(r_apply, ast_childidx(r_def, 1), r_typeargs, NULL, true);

    if(r_reified == NULL)
    {
      ast_free_unattached(l_reified);
      return false;
    }

    r_apply = r_reified;
  }

  bool refuted = false;
  ast_t* l_params = ast_childidx(l_apply, 3);
  ast_t* r_params = ast_childidx(r_apply, 3);
  ast_t* l_res = ast_childidx(l_apply, 4);
  ast_t* r_res = ast_childidx(r_apply, 4);
  ast_t* l_err = ast_childidx(l_apply, 6);
  ast_t* r_err = ast_childidx(r_apply, 6);

  if((ast_childcount(l_params) != ast_childcount(r_params)) ||
    ((ast_id(l_err) == TK_QUESTION) && (ast_id(r_err) != TK_QUESTION)))
  {
    refuted = true;
  } else {
    ast_t* lp = ast_child(l_params);
    ast_t* rp = ast_child(r_params);

    while(!refuted && (lp != NULL) && (rp != NULL))
    {
      ast_t* lpt = consume_type(ast_childidx(lp, 1), TK_NONE, false, NULL, opt);
      ast_t* rpt = consume_type(ast_childidx(rp, 1), TK_NONE, false, NULL, opt);

      if((lpt != NULL) && (rpt != NULL) &&
        guard_refute(rpt, lpt, REFUTE_CAP_SUB, indet, cycles, opt))
        refuted = true;

      ast_free_unattached(lpt);
      ast_free_unattached(rpt);
      lp = ast_sibling(lp);
      rp = ast_sibling(rp);
    }

    if(!refuted && guard_refute(l_res, r_res, REFUTE_CAP_SUB, indet, cycles,
      opt))
      refuted = true;
  }

  ast_free_unattached(l_reified);
  ast_free_unattached(r_reified);
  return refuted;
}

// Constructive refutation (see "Pony evaluates `iftype` clauses using
// four-valued evaluation and constructive refutation" in
// design/PONY_LANGUAGE_DESIGN.md). Returns true only when no instantiation
// can satisfy `l <: r` under `cap_mode`.
static bool guard_refute(ast_t* l, ast_t* r, refute_cap_t cap_mode,
  bool* indet, const refute_cycle_t* cycles, pass_opt_t* opt)
{
  if((l == NULL) || (r == NULL))
    return false;

  if(refute_cycle_has(cycles, l, r, cap_mode))
    return false;

  refute_cycle_t next_cycle = { l, r, cap_mode, cycles };

  if(ast_id(l) == TK_TYPEALIASREF)
  {
    ast_t* unfolded = typealias_unfold(l);

    if(unfolded != NULL)
    {
      bool res = guard_refute(unfolded, r, cap_mode, indet, &next_cycle, opt);
      ast_free_unattached(unfolded);
      return res;
    }

    return false;
  }

  if(ast_id(r) == TK_TYPEALIASREF)
  {
    ast_t* unfolded = typealias_unfold(r);

    if(unfolded != NULL)
    {
      bool res = guard_refute(l, unfolded, cap_mode, indet, &next_cycle, opt);
      ast_free_unattached(unfolded);
      return res;
    }

    return false;
  }

  if(ast_id(l) == TK_ARROW)
  {
    AST_GET_CHILDREN(l, l_left, l_right);

    if((ast_id(l_right) == TK_TUPLETYPE) ||
      (ast_id(l_right) == TK_UNIONTYPE) ||
      (ast_id(l_right) == TK_ISECTTYPE))
    {
      ast_t* dist = viewpoint_type_arrow(l_left, l_right,
        ast_checkflag(l, AST_FLAG_ARROW_EPH_VAL), opt);

      if(dist != NULL)
      {
        bool res = guard_refute(dist, r, cap_mode, indet, &next_cycle, opt);
        ast_free_unattached(dist);
        return res;
      }
    }
  }

  if(ast_id(r) == TK_ARROW)
  {
    AST_GET_CHILDREN(r, r_left, r_right);

    if((ast_id(r_right) == TK_TUPLETYPE) ||
      (ast_id(r_right) == TK_UNIONTYPE) ||
      (ast_id(r_right) == TK_ISECTTYPE))
    {
      ast_t* dist = viewpoint_type_arrow(r_left, r_right,
        ast_checkflag(r, AST_FLAG_ARROW_EPH_VAL), opt);

      if(dist != NULL)
      {
        bool res = guard_refute(l, dist, cap_mode, indet, &next_cycle, opt);
        ast_free_unattached(dist);
        return res;
      }
    }
  }

  if(is_type_closed(l, opt) && is_type_closed(r, opt))
  {
    bool stopped = false;
    bool ok = (cap_mode == REFUTE_CAP_SUB) ?
      is_subtype_noting_guard(l, r, &stopped, opt) :
      is_subtype_constraint_noting_guard(l, r, &stopped, opt);

    if(!ok && !stopped)
      return true;

    if(stopped)
      *indet = true;

    return false;
  }

  if(ast_id(l) == TK_UNIONTYPE)
  {
    for(ast_t* child = ast_child(l); child != NULL; child = ast_sibling(child))
    {
      if(guard_refute(child, r, cap_mode, indet, &next_cycle, opt))
        return true;
    }

    return false;
  }

  if(ast_id(r) == TK_ISECTTYPE)
  {
    for(ast_t* child = ast_child(r); child != NULL; child = ast_sibling(child))
    {
      if(guard_refute(l, child, cap_mode, indet, &next_cycle, opt))
        return true;
    }

    return refute_by_conjunction(l, r, cap_mode, indet, &next_cycle, opt);
  }

  ast_t* l_base = l;

  while(ast_id(l_base) == TK_ARROW)
    l_base = ast_childidx(l_base, 1);

  ast_t* r_base = r;

  while(ast_id(r_base) == TK_ARROW)
    r_base = ast_childidx(r_base, 1);

  // Union on R runs before capability and bare checks so each branch keeps its
  // own exceptions (such as bare <: Pointer[open]). Skip when L can
  // instantiate to a union or intersection.
  if(ast_id(r) == TK_UNIONTYPE)
  {
    if((ast_id(l_base) != TK_TYPEPARAMREF) && (ast_id(l_base) != TK_ISECTTYPE))
    {
      bool all_refuted = true;
      bool any_indet = false;
      bool any_definite_false = false;

      for(ast_t* child = ast_child(r); child != NULL;
        child = ast_sibling(child))
      {
        bool child_indet = false;

        if(!guard_refute(l, child, cap_mode, &child_indet, &next_cycle, opt))
        {
          all_refuted = false;

          if(child_indet)
            any_indet = true;
          else
            any_definite_false = true;
        }
      }

      if(all_refuted)
        return true;

      if(any_indet && !any_definite_false)
        *indet = true;

      return false;
    }

    return refute_by_conjunction(l, r, cap_mode, indet, &next_cycle, opt);
  }

  // An intersection subtypes a tuple, concrete nominal, or trait only when
  // at least one intersection member individually subtypes it.
  if(ast_id(l) == TK_ISECTTYPE)
  {
    bool per_member_only = (ast_id(r) == TK_TUPLETYPE);

    if(!per_member_only && (ast_id(r_base) == TK_NOMINAL))
    {
      ast_t* r_def = (ast_t*)ast_data(r_base);

      if((r_def != NULL) && (is_concrete_nominal_def(r_def) ||
        (ast_id(r_def) == TK_TRAIT)))
        per_member_only = true;
    }

    if(per_member_only)
    {
      bool all_refuted = true;
      bool any_indet = false;
      bool any_definite_false = false;

      for(ast_t* child = ast_child(l); child != NULL;
        child = ast_sibling(child))
      {
        bool child_indet = false;

        if(!guard_refute(child, r, cap_mode, &child_indet, &next_cycle, opt))
        {
          all_refuted = false;

          if(child_indet)
            any_indet = true;
          else
            any_definite_false = true;
        }
      }

      if(all_refuted)
        return true;

      if(any_indet && !any_definite_false)
        *indet = true;
    }
  }

  // Tuples run before bare checks because is_bare recurses into tuple
  // elements.
  if((ast_id(l) == TK_TUPLETYPE) || (ast_id(r) == TK_TUPLETYPE))
  {
    if((ast_id(l) == TK_TUPLETYPE) && (ast_id(r) == TK_TUPLETYPE))
    {
      if(ast_childcount(l) != ast_childcount(r))
        return true;

      ast_t* lc = ast_child(l);
      ast_t* rc = ast_child(r);

      while((lc != NULL) && (rc != NULL))
      {
        if(guard_refute(lc, rc, cap_mode, indet, &next_cycle, opt))
          return true;

        lc = ast_sibling(lc);
        rc = ast_sibling(rc);
      }

      return false;
    }

    if(ast_id(l) == TK_TUPLETYPE)
    {
      if(ast_id(r_base) == TK_NOMINAL)
      {
        top_type_status_t top = is_top_type_emptiness(r_base, true, opt);

        if(top == TOP_TYPE_YES)
        {
          for(ast_t* lc = ast_child(l); lc != NULL; lc = ast_sibling(lc))
          {
            if(guard_refute(lc, r, cap_mode, indet, &next_cycle, opt))
              return true;
          }

          return false;
        }

        if(top == TOP_TYPE_INDET)
        {
          *indet = true;
          return false;
        }

        if(top == TOP_TYPE_MAYBE)
          return false;

        return true;
      }
    }
    else if(ast_id(l_base) == TK_NOMINAL)
    {
      return true;
    }

    return refute_by_conjunction(l, r, cap_mode, indet, &next_cycle, opt);
  }

  if(guard_caps_incompatible(l, r, cap_mode, opt))
    return true;

  if(refute_by_conjunction(l, r, cap_mode, indet, &next_cycle, opt))
    return true;

  if((ast_id(l_base) == TK_NOMINAL) && (ast_id(r_base) == TK_NOMINAL))
  {
    bool l_bare = is_bare(l_base, opt);
    bool r_bare = is_bare(r_base, opt);

    if(l_bare != r_bare)
    {
      if(l_bare && is_pointer_none_or_open(r_base, opt))
        return false;

      return true;
    }

    ast_t* l_def = (ast_t*)ast_data(l_base);
    ast_t* r_def = (ast_t*)ast_data(r_base);

    if((l_def == NULL) || (r_def == NULL))
      return false;

    if(l_bare && r_bare &&
      bare_lambda_refute(l_base, l_def, r_base, r_def, indet, &next_cycle, opt))
      return true;

    bool l_conc = is_concrete_nominal_def(l_def);
    bool r_conc = is_concrete_nominal_def(r_def);

    if(!l_conc && r_conc)
      return true;

    if((ast_id(l_def) == TK_INTERFACE) && (ast_id(r_def) == TK_TRAIT))
      return true;

    if(l_conc && r_conc)
    {
      if(l_def != r_def)
      {
        if(l_bare && is_pointer_none_or_open(r_base, opt))
          return false;

        return true;
      }

      // Same concrete definition: type arguments are invariant
      // (REFUTE_CAP_SUB in both directions).
      ast_t* la = ast_child(ast_childidx(l_base, 2));
      ast_t* ra = ast_child(ast_childidx(r_base, 2));

      while((la != NULL) && (ra != NULL))
      {
        if(guard_refute(la, ra, REFUTE_CAP_SUB, indet, &next_cycle, opt) ||
          guard_refute(ra, la, REFUTE_CAP_SUB, indet, &next_cycle, opt))
          return true;

        la = ast_sibling(la);
        ra = ast_sibling(ra);
      }

      return false;
    }

    if(l_conc && (ast_id(r_def) == TK_TRAIT))
    {
      if((ast_id(l_def) == TK_STRUCT) || !entity_provides_def(l_def, r_def))
        return true;
    }

    if(l_conc && (ast_id(r_def) == TK_INTERFACE))
    {
      if((ast_id(l_def) == TK_STRUCT) ||
        ast_has_annotation(l_def, "nosupertype", opt->strtab))
        return true;
    }
  }

  return false;
}

static iftype_eval_t guard_eval_single(ast_t* clause, ast_t* narrowing_owner,
  pass_opt_t* opt)
{
  pony_assert(ast_id(clause) == TK_IFTYPEGUARD);
  AST_GET_CHILDREN(clause, sub, super);

  ast_t* l = ast_dup(sub);
  ast_t* r = ast_dup(super);

  if(narrowing_owner != NULL)
  {
    guard_strip_method_narrowings(l, narrowing_owner);
    guard_strip_method_narrowings(r, narrowing_owner);
  }

  bool closed = is_type_closed(l, opt) && is_type_closed(r, opt);
  bool prov_indet = false;

  if(guard_provable(l, r, &prov_indet, opt))
  {
    ast_free_unattached(l);
    ast_free_unattached(r);
    return IFTYPE_TRUE;
  }

  if(closed)
  {
    ast_free_unattached(l);
    ast_free_unattached(r);
    return prov_indet ? IFTYPE_INDETERMINATE : IFTYPE_FALSE;
  }

  bool ref_indet = false;

  if(guard_refute(l, r, REFUTE_CAP_CONSTRAINT, &ref_indet, NULL, opt))
  {
    ast_free_unattached(l);
    ast_free_unattached(r);
    return IFTYPE_FALSE;
  }

  ast_free_unattached(l);
  ast_free_unattached(r);
  return (prov_indet || ref_indet) ? IFTYPE_INDETERMINATE : IFTYPE_UNDECIDED;
}

static iftype_eval_t combine_compound_eval(token_id gid, bool any_true,
  bool any_false, bool any_indet, bool any_undec)
{
  if(gid == TK_IFTYPEGUARD_AND)
  {
    if(any_false)
      return IFTYPE_FALSE;

    if(any_indet)
      return IFTYPE_INDETERMINATE;

    return any_undec ? IFTYPE_UNDECIDED : IFTYPE_TRUE;
  }

  pony_assert(gid == TK_IFTYPEGUARD_OR);

  if(any_true)
    return IFTYPE_TRUE;

  if(any_indet)
    return IFTYPE_INDETERMINATE;

  return any_undec ? IFTYPE_UNDECIDED : IFTYPE_FALSE;
}

static iftype_eval_t guard_eval_inner(ast_t* guard, ast_t* narrowing_owner,
  pass_opt_t* opt)
{
  if((guard == NULL) || (ast_id(guard) == TK_NONE))
    return IFTYPE_TRUE;

  token_id gid = ast_id(guard);

  if(gid == TK_IFTYPEGUARD)
    return guard_eval_single(guard, narrowing_owner, opt);

  if((gid == TK_IFTYPEGUARD_AND) || (gid == TK_IFTYPEGUARD_OR))
  {
    bool any_true = false;
    bool any_false = false;
    bool any_indet = false;
    bool any_undec = false;

    for(ast_t* c = ast_child(guard); c != NULL; c = ast_sibling(c))
    {
      iftype_eval_t e = guard_eval_inner(c, narrowing_owner, opt);

      if(e == IFTYPE_TRUE)
        any_true = true;
      else if(e == IFTYPE_FALSE)
        any_false = true;
      else if(e == IFTYPE_INDETERMINATE)
        any_indet = true;
      else if(e == IFTYPE_UNDECIDED)
        any_undec = true;
    }

    return combine_compound_eval(gid, any_true, any_false, any_indet,
      any_undec);
  }

  pony_assert(0);
  return IFTYPE_UNDECIDED;
}

iftype_eval_t guard_eval(ast_t* guard, ast_t* narrowing_owner,
  pass_opt_t* opt)
{
  pony_assert((narrowing_owner == NULL) ||
    (ast_id(narrowing_owner) == TK_FUN) ||
    (ast_id(narrowing_owner) == TK_BE) ||
    (ast_id(narrowing_owner) == TK_NEW));
  bool saved_comparing = opt->check.comparing_methods;
  opt->check.comparing_methods = true;
  subtype_non_monotone_state_t saved_nm = subtype_non_monotone_begin();

  iftype_eval_t res = guard_eval_inner(guard, narrowing_owner, opt);

  subtype_non_monotone_end(saved_nm);
  opt->check.comparing_methods = saved_comparing;
  return res;
}

static ast_t* find_last_surviving_narrowing(ast_t* surviving_guard,
  ast_t* root)
{
  if((surviving_guard == NULL) || (ast_id(surviving_guard) == TK_NONE))
    return NULL;

  ast_t* found = NULL;

  if(ast_id(surviving_guard) == TK_IFTYPEGUARD)
  {
    ast_t* store = typeparam_narrowing_store(surviving_guard);

    if(store != NULL)
    {
      for(ast_t* tp = ast_child(store); tp != NULL; tp = ast_sibling(tp))
      {
        if(typeparam_root(tp) == root)
          found = tp;
      }
    }

    return found;
  }

  for(ast_t* c = ast_child(surviving_guard); c != NULL; c = ast_sibling(c))
  {
    ast_t* sub = find_last_surviving_narrowing(c, root);

    if(sub != NULL)
      found = sub;
  }

  return found;
}

static void rewrite_tp_refs_in_tree(ast_t* node, ast_t* old_tp, ast_t* new_tp)
{
  if(node == NULL)
    return;

  if((ast_id(node) == TK_TYPEPARAMREF) && (ast_data(node) == old_tp))
  {
    ast_setdata(node, new_tp);
    typeparam_set_cap(node);
  }
  else if((ast_id(node) == TK_REFERENCE) && (ast_data(node) == old_tp))
  {
    ast_setdata(node, new_tp);
  }

  ast_t* type = ast_type(node);

  if((type != NULL) && (type != node))
    rewrite_tp_refs_in_tree(type, old_tp, new_tp);

  for(ast_t* child = ast_child(node); child != NULL; child = ast_sibling(child))
    rewrite_tp_refs_in_tree(child, old_tp, new_tp);
}

static void rewrite_removed_guard_store(ast_t* method, ast_t* removed_store,
  ast_t* surviving_guard, pass_opt_t* opt)
{
  if((removed_store == NULL) || (ast_id(removed_store) != TK_TYPEPARAMS))
    return;

  ast_t* method_tps = ast_childidx(method, 2);
  symtab_t* symtab = ast_get_symtab(method);

  for(ast_t* tp = ast_child(removed_store); tp != NULL; tp = ast_sibling(tp))
  {
    ast_t* root = typeparam_root(tp);
    ast_t* rep = find_last_surviving_narrowing(surviving_guard, root);
    bool keep_in_symtab = (rep != NULL);

    if(rep == NULL)
    {
      rep = root;
      keep_in_symtab = is_direct_child_of(rep, method_tps);
    }

    if(symtab != NULL)
    {
      if(keep_in_symtab)
      {
        // Collect matching keys first so symtab is not mutated mid-iteration.
        size_t total = 0;
        size_t i = HASHMAP_BEGIN;
        symbol_t* sym;

        while((sym = symtab_next(symtab, &i)) != NULL)
        {
          if(sym->def == tp)
            total++;
        }

        if(total > 0)
        {
          const char* stack_keys[16];
          const char** keys = (total <= 16) ? stack_keys :
            (const char**)ponyint_pool_alloc_size(total * sizeof(const char*));
          size_t key_count = 0;
          i = HASHMAP_BEGIN;

          while((sym = symtab_next(symtab, &i)) != NULL)
          {
            if(sym->def == tp)
              keys[key_count++] = sym->name;
          }

          for(size_t k = 0; k < key_count; k++)
            symtab_replace(symtab, keys[k], rep, opt->strtab);

          if(keys != stack_keys)
            ponyint_pool_free_size(total * sizeof(const char*), keys);
        }
      } else {
        symtab_remove_def(symtab, tp);
      }
    }

    if(ast_type(method) != NULL)
      rewrite_tp_refs_in_tree(ast_type(method), tp, rep);

    static const size_t child_idxs[5] = { 2, 3, 4, 5, 7 };

    for(size_t ci = 0; ci < 5; ci++)
    {
      ast_t* c = ast_childidx(method, child_idxs[ci]);

      if(c != NULL)
        rewrite_tp_refs_in_tree(c, tp, rep);
    }
  }
}

static void rewrite_all_guard_stores(ast_t* method, ast_t* guard,
  ast_t* surviving_guard, pass_opt_t* opt)
{
  if((guard == NULL) || (ast_id(guard) == TK_NONE))
    return;

  if(ast_id(guard) == TK_IFTYPEGUARD)
  {
    rewrite_removed_guard_store(method, typeparam_narrowing_store(guard),
      surviving_guard, opt);
    return;
  }

  for(ast_t* c = ast_child(guard); c != NULL; c = ast_sibling(c))
    rewrite_all_guard_stores(method, c, surviving_guard, opt);
}

void guard_clear_on_method(ast_t* method, pass_opt_t* opt)
{
  ast_t* old_guard = ast_childidx(method, 5);

  if((old_guard == NULL) || (ast_id(old_guard) == TK_NONE))
    return;

  ast_t* none = ast_from(old_guard, TK_NONE);
  ast_swap(old_guard, none);
  rewrite_all_guard_stores(method, old_guard, NULL, opt);
  ast_free_unattached(old_guard);
}

iftype_eval_t guard_simplify_on_method(ast_t* method, pass_opt_t* opt)
{
  ast_t* guard = ast_childidx(method, 5);

  if((guard == NULL) || (ast_id(guard) == TK_NONE))
    return IFTYPE_TRUE;

  token_id gid = ast_id(guard);

  if(gid == TK_IFTYPEGUARD)
  {
    iftype_eval_t overall = guard_eval(guard, method, opt);

    if(overall == IFTYPE_TRUE)
      guard_clear_on_method(method, opt);

    return overall;
  }

  pony_assert((gid == TK_IFTYPEGUARD_AND) || (gid == TK_IFTYPEGUARD_OR));

  // Evaluate every clause once before detaching any, so method-owned narrowing
  // stores remain reachable via parent links during evaluation.
  size_t n = ast_childcount(guard);
  iftype_eval_t stack_evals[32];
  iftype_eval_t* evals = (n <= 32) ? stack_evals :
    (iftype_eval_t*)ponyint_pool_alloc_size(n * sizeof(iftype_eval_t));
  ast_t* stack_clauses[32];
  ast_t** clauses = (n <= 32) ? stack_clauses :
    (ast_t**)ponyint_pool_alloc_size(n * sizeof(ast_t*));

  bool saved_comparing = opt->check.comparing_methods;
  opt->check.comparing_methods = true;
  subtype_non_monotone_state_t saved_nm = subtype_non_monotone_begin();

  bool any_true = false;
  bool any_false = false;
  bool any_indet = false;
  bool any_undec = false;
  size_t idx = 0;

  for(ast_t* c = ast_child(guard); c != NULL; c = ast_sibling(c), idx++)
  {
    clauses[idx] = c;
    iftype_eval_t e = guard_eval_inner(c, method, opt);
    evals[idx] = e;

    if(e == IFTYPE_TRUE)
      any_true = true;
    else if(e == IFTYPE_FALSE)
      any_false = true;
    else if(e == IFTYPE_INDETERMINATE)
      any_indet = true;
    else if(e == IFTYPE_UNDECIDED)
      any_undec = true;
  }

  subtype_non_monotone_end(saved_nm);
  opt->check.comparing_methods = saved_comparing;

  iftype_eval_t overall = combine_compound_eval(gid, any_true, any_false,
    any_indet, any_undec);

  if(overall == IFTYPE_TRUE)
  {
    guard_clear_on_method(method, opt);
  }
  else if(overall == IFTYPE_UNDECIDED)
  {
    if(gid == TK_IFTYPEGUARD_AND)
    {
      for(size_t i = 0; i < n; i++)
      {
        if(evals[i] == IFTYPE_TRUE)
        {
          ast_t* ph = ast_from(clauses[i], TK_NONE);
          ast_swap(clauses[i], ph);
          ast_remove(ph);
        }
      }

      for(size_t i = 0; i < n; i++)
      {
        if(evals[i] == IFTYPE_TRUE)
        {
          rewrite_all_guard_stores(method, clauses[i], guard, opt);
          ast_free_unattached(clauses[i]);
        }
      }
    } else {
      ast_t* first_clause = clauses[0];
      ast_t* moved_store = NULL;
      bool dropped_any = false;

      for(size_t i = 0; i < n; i++)
      {
        if(evals[i] == IFTYPE_FALSE)
        {
          dropped_any = true;

          if(clauses[i] == first_clause)
          {
            ast_t* store0 = typeparam_narrowing_store(clauses[i]);

            if(store0 != NULL)
            {
              ast_swap(store0, ast_from(store0, TK_NONE));
              moved_store = store0;
            }
          }

          ast_remove(clauses[i]);
        }
      }

      if(moved_store != NULL)
      {
        ast_t* new_first = ast_child(guard);
        pony_assert(new_first != NULL);
        ast_t* existing_store = ast_childidx(new_first, 2);

        if(existing_store != NULL)
        {
          ast_replace(&existing_store, moved_store);
        } else {
          ast_append(new_first, moved_store);
        }
      }

      // Rebuild the narrowed typeparam's constraint from only the surviving
      // OR branches so dropped branches do not widen it.
      if(dropped_any)
      {
        ast_t* first = ast_child(guard);
        ast_t* store0 = typeparam_narrowing_store(first);

        if(store0 != NULL)
        {
          ast_t* union_super = NULL;

          for(ast_t* c = ast_child(guard); c != NULL; c = ast_sibling(c))
          {
            ast_t* sup = ast_dup(ast_childidx(c, 1));

            if(union_super == NULL)
            {
              union_super = sup;
            } else {
              ast_t* u = ast_from(union_super, TK_UNIONTYPE);
              ast_append(u, union_super);
              ast_append(u, sup);
              union_super = u;
            }
          }

          if(union_super != NULL)
          {
            for(ast_t* narrowed = ast_child(store0); narrowed != NULL;
              narrowed = ast_sibling(narrowed))
            {
              ast_t* new_constraint = ast_dup(union_super);
              ast_t* parent_tp = typeparam_parent(narrowed);

              if(parent_tp != NULL)
              {
                ast_t* parent_c = ast_childidx(parent_tp, 1);
                bool is_self = (parent_c == NULL) ||
                  (ast_id(parent_c) == TK_NONE) ||
                  ((ast_id(parent_c) == TK_TYPEPARAMREF) &&
                    (ast_data(parent_c) != NULL) &&
                    (typeparam_root((ast_t*)ast_data(parent_c)) ==
                      typeparam_root(parent_tp)));

                if(!is_self)
                {
                  ast_t* isect = ast_from(new_constraint, TK_ISECTTYPE);
                  ast_append(isect, ast_dup(parent_c));
                  ast_append(isect, new_constraint);
                  new_constraint = isect;
                }
              }

              ast_setflag_tree(new_constraint, AST_FLAG_SYNTHESIZED);
              ast_t* old_constraint = ast_childidx(narrowed, 1);
              ast_replace(&old_constraint, new_constraint);

              if(ast_type(method) != NULL)
                rewrite_tp_refs_in_tree(ast_type(method), narrowed, narrowed);

              static const size_t child_idxs[5] = { 2, 3, 4, 5, 7 };

              for(size_t ci = 0; ci < 5; ci++)
              {
                ast_t* mc = ast_childidx(method, child_idxs[ci]);

                if(mc != NULL)
                  rewrite_tp_refs_in_tree(mc, narrowed, narrowed);
              }
            }

            ast_free_unattached(union_super);
          }
        }
      }
    }

    if(ast_childcount(guard) == 1)
    {
      ast_t* only = ast_pop(guard);
      ast_replace(&guard, only);
    }
  }

  if(evals != stack_evals)
    ponyint_pool_free_size(n * sizeof(iftype_eval_t), evals);

  if(clauses != stack_clauses)
    ponyint_pool_free_size(n * sizeof(ast_t*), clauses);

  return overall;
}

static ast_t* make_clean_clause_copy(ast_t* clause, ast_t* narrowing_owner,
  ast_t* src_tps, ast_t* dst_tps)
{
  pony_assert(ast_id(clause) == TK_IFTYPEGUARD);
  AST_GET_CHILDREN(clause, sub, super);

  ast_t* copy = ast_from(clause, TK_IFTYPEGUARD);
  ast_t* c_sub = ast_dup(sub);
  ast_t* c_super = ast_dup(super);

  if(narrowing_owner != NULL)
  {
    guard_strip_method_narrowings(c_sub, narrowing_owner);
    guard_strip_method_narrowings(c_super, narrowing_owner);
  }

  if((src_tps != NULL) && (dst_tps != NULL))
  {
    guard_rebind_method_typeparams(c_sub, src_tps, dst_tps);
    guard_rebind_method_typeparams(c_super, src_tps, dst_tps);
  }

  ast_append(copy, c_sub);
  ast_append(copy, c_super);
  return copy;
}

static iftype_eval_t eval_clause_for_copy(ast_t* clause,
  ast_t* narrowing_owner, ast_t* sub_method_tps, ast_t* super_method_tps,
  bool can_reeval, pass_opt_t* opt)
{
  ast_t* test = make_clean_clause_copy(clause, narrowing_owner, sub_method_tps,
    sub_method_tps);
  iftype_eval_t e = guard_eval(test, NULL, opt);

  if(can_reeval && ((e == IFTYPE_UNDECIDED) || (e == IFTYPE_INDETERMINATE)))
  {
    guard_rebind_method_typeparams(test, sub_method_tps, super_method_tps);
    e = guard_eval(test, NULL, opt);
  }

  ast_free_unattached(test);
  return e;
}

ast_t* guard_simplify_copy(ast_t* guard, ast_t* narrowing_owner,
  ast_t* sub_method_tps, ast_t* super_method_tps, iftype_eval_t* out_eval,
  pass_opt_t* opt)
{
  pony_assert((narrowing_owner == NULL) ||
    (ast_id(narrowing_owner) == TK_FUN) ||
    (ast_id(narrowing_owner) == TK_BE) ||
    (ast_id(narrowing_owner) == TK_NEW));

  if((guard == NULL) || (ast_id(guard) == TK_NONE))
  {
    *out_eval = IFTYPE_TRUE;
    return NULL;
  }

  bool can_reeval = (sub_method_tps != NULL) && (super_method_tps != NULL) &&
    (ast_childcount(sub_method_tps) == ast_childcount(super_method_tps));
  ast_t* final_dst_tps = can_reeval ? super_method_tps : sub_method_tps;

  if(ast_id(guard) == TK_IFTYPEGUARD)
  {
    iftype_eval_t e = eval_clause_for_copy(guard, narrowing_owner,
      sub_method_tps, super_method_tps, can_reeval, opt);
    *out_eval = e;

    if((e == IFTYPE_UNDECIDED) || (e == IFTYPE_TRUE))
      return make_clean_clause_copy(guard, narrowing_owner, sub_method_tps,
        final_dst_tps);

    return NULL;
  }

  token_id gid = ast_id(guard);

  if((gid == TK_IFTYPEGUARD_AND) || (gid == TK_IFTYPEGUARD_OR))
  {
    bool any_true = false;
    bool any_false = false;
    bool any_indet = false;
    bool any_undec = false;
    ast_t* kept = ast_from(guard, gid);
    ast_t* true_copy = (gid == TK_IFTYPEGUARD_AND) ?
      ast_from(guard, TK_IFTYPEGUARD_AND) : NULL;

    for(ast_t* c = ast_child(guard); c != NULL; c = ast_sibling(c))
    {
      iftype_eval_t e = eval_clause_for_copy(c, narrowing_owner,
        sub_method_tps, super_method_tps, can_reeval, opt);

      if(e == IFTYPE_TRUE)
      {
        if((gid == TK_IFTYPEGUARD_OR) && !any_true)
          true_copy = make_clean_clause_copy(c, narrowing_owner,
            sub_method_tps, final_dst_tps);

        any_true = true;
      }
      else if(e == IFTYPE_FALSE)
        any_false = true;
      else if(e == IFTYPE_INDETERMINATE)
        any_indet = true;
      else if(e == IFTYPE_UNDECIDED)
      {
        any_undec = true;
        ast_append(kept, make_clean_clause_copy(c, narrowing_owner,
          sub_method_tps, final_dst_tps));
      }

      if((gid == TK_IFTYPEGUARD_AND) && !any_false && !any_indet && !any_undec)
        ast_append(true_copy, make_clean_clause_copy(c, narrowing_owner,
          sub_method_tps, final_dst_tps));
    }

    iftype_eval_t overall = combine_compound_eval(gid, any_true, any_false,
      any_indet, any_undec);
    *out_eval = overall;

    if(overall == IFTYPE_UNDECIDED)
    {
      ast_free_unattached(true_copy);

      if(ast_childcount(kept) == 1)
      {
        ast_t* only = ast_pop(kept);
        ast_free_unattached(kept);
        return only;
      }

      return kept;
    }

    ast_free_unattached(kept);

    if(overall == IFTYPE_TRUE)
    {
      if((gid == TK_IFTYPEGUARD_AND) && (ast_childcount(true_copy) == 1))
      {
        ast_t* only = ast_pop(true_copy);
        ast_free_unattached(true_copy);
        return only;
      }

      return true_copy;
    }

    ast_free_unattached(true_copy);
    return NULL;
  }

  pony_assert(0);
  *out_eval = IFTYPE_INDETERMINATE;
  return NULL;
}

typedef struct subj_assume_t
{
  ast_t* a;
  ast_t* b;
  const struct subj_assume_t* prev;
} subj_assume_t;

static bool is_subj_arrow_left_token(token_id id)
{
  switch(id)
  {
    case TK_THISTYPE:
    case TK_ISO:
    case TK_TRN:
    case TK_REF:
    case TK_VAL:
    case TK_BOX:
    case TK_TAG:
    case TK_CAP_READ:
    case TK_CAP_SEND:
    case TK_CAP_SHARE:
    case TK_CAP_ALIAS:
    case TK_CAP_ANY:
      return true;

    default:
      return false;
  }
}

static bool subj_same_typeparamref(ast_t* a, ast_t* a_tps, ast_t* b,
  ast_t* b_tps)
{
  if((a_tps == NULL) && (b_tps == NULL))
  {
    switch(typeparam_method_refs_compare(a, b))
    {
      case TYPEPARAM_MATCH_SAME:
        return (type_eph(a) == type_eph(b)) && cap_series_equal(a, b);

      case TYPEPARAM_MATCH_DIFFERENT:
        return false;

      case TYPEPARAM_MATCH_NEITHER_METHOD:
        break;
    }
  }

  ast_t* a_root = typeparam_root((ast_t*)ast_data(a));
  ast_t* b_root = typeparam_root((ast_t*)ast_data(b));
  int a_idx = (a_tps != NULL) ? typeparam_root_index(a_tps, a_root) : -1;
  int b_idx = (b_tps != NULL) ? typeparam_root_index(b_tps, b_root) : -1;

  if((a_idx >= 0) || (b_idx >= 0))
  {
    if(a_idx != b_idx)
      return false;

    return (type_eph(a) == type_eph(b)) && cap_series_equal(a, b);
  }

  return (a_root != NULL) && (a_root == b_root) &&
    (type_start_cap(a) == type_start_cap(b)) &&
    (type_eph(a) == type_eph(b)) && cap_series_equal(a, b);
}

static bool subj_assume_ast_equal(ast_t* a, ast_t* a_tps, ast_t* b,
  ast_t* b_tps)
{
  if((a == NULL) || (b == NULL))
    return a == b;

  token_id id = ast_id(a);

  if(id != ast_id(b))
    return false;

  switch(id)
  {
    case TK_NONE:
      return true;

    case TK_NOMINAL:
    {
      if((ast_data(a) == NULL) || (ast_data(a) != ast_data(b)))
        return false;

      if((type_cap(a) != type_cap(b)) || (type_eph(a) != type_eph(b)))
        return false;

      return subj_assume_ast_equal(ast_childidx(a, 2), a_tps,
        ast_childidx(b, 2), b_tps);
    }

    case TK_TYPEALIASREF:
    {
      if((ast_data(a) == NULL) || (ast_data(a) != ast_data(b)))
        return false;

      if((type_start_cap(a) != type_start_cap(b)) ||
        (type_eph(a) != type_eph(b)))
        return false;

      return subj_assume_ast_equal(ast_childidx(a, 1), a_tps,
        ast_childidx(b, 1), b_tps);
    }

    case TK_TYPEPARAMREF:
      return subj_same_typeparamref(a, a_tps, b, b_tps);

    case TK_ARROW:
      if(ast_checkflag(a, AST_FLAG_ARROW_EPH_VAL) !=
        ast_checkflag(b, AST_FLAG_ARROW_EPH_VAL))
        return false;
      // fall-through
    case TK_UNIONTYPE:
    case TK_ISECTTYPE:
    case TK_TUPLETYPE:
    case TK_TYPEARGS:
    {
      if(ast_childcount(a) != ast_childcount(b))
        return false;

      ast_t* ca = ast_child(a);
      ast_t* cb = ast_child(b);

      while(ca != NULL)
      {
        if(!subj_assume_ast_equal(ca, a_tps, cb, b_tps))
          return false;

        ca = ast_sibling(ca);
        cb = ast_sibling(cb);
      }

      return true;
    }

    default:
      return is_subj_arrow_left_token(id);
  }
}

static bool subj_open_alias_mentions_open_param(ast_t* node, ast_t* typeparams,
  ast_t* typeargs)
{
  if(node == NULL)
    return false;

  if(ast_id(node) == TK_TYPEPARAMREF)
  {
    ast_t* root = typeparam_root((ast_t*)ast_data(node));
    int idx = typeparam_root_index(typeparams, root);

    if(idx >= 0)
    {
      ast_t* arg = ast_childidx(typeargs, (size_t)idx);
      return (arg != NULL) && type_mentions_typeparam(arg);
    }

    return false;
  }

  for(ast_t* child = ast_child(node); child != NULL; child = ast_sibling(child))
  {
    if(subj_open_alias_mentions_open_param(child, typeparams, typeargs))
      return true;
  }

  return false;
}

static bool subj_open_alias_can_unfold_visited(ast_t* alias,
  bool in_eager_reify, const alias_visit_t* visited);

static bool subj_type_has_blocked_alias(ast_t* node,
  const alias_visit_t* visited)
{
  if(node == NULL)
    return false;

  if(ast_id(node) == TK_NOMINAL)
    return false;

  if(ast_id(node) == TK_TYPEALIASREF)
    return !subj_open_alias_can_unfold_visited(node, true, visited);

  for(ast_t* child = ast_child(node); child != NULL; child = ast_sibling(child))
  {
    if(subj_type_has_blocked_alias(child, visited))
      return true;
  }

  return false;
}

static bool subj_open_alias_has_param_modifier(ast_t* node, ast_t* typeparams,
  ast_t* typeargs, bool in_eager_reify, const alias_visit_t* visited)
{
  if(node == NULL)
    return false;

  token_id id = ast_id(node);

  if(id == TK_TYPEPARAMREF)
  {
    ast_t* root = typeparam_root((ast_t*)ast_data(node));
    int idx = typeparam_root_index(typeparams, root);

    if(idx >= 0)
    {
      ast_t* arg = ast_childidx(typeargs, (size_t)idx);

      if((arg != NULL) && type_mentions_typeparam(arg))
      {
        if(ast_id(ast_childidx(node, 2)) != TK_NONE)
          return true;

        if(in_eager_reify && subj_type_has_blocked_alias(arg, NULL))
          return true;
      }
    }

    return false;
  }

  if(id == TK_TYPEALIASREF)
  {
    if(subj_open_alias_mentions_open_param(ast_childidx(node, 1), typeparams,
      typeargs))
    {
      if(ast_id(ast_childidx(node, 3)) != TK_NONE)
        return true;

      if(in_eager_reify)
      {
        if(subj_open_alias_has_param_modifier(ast_childidx(node, 1), typeparams,
          typeargs, true, visited))
          return true;

        ast_t* r_node = reify(node, typeparams, typeargs, NULL, true);

        if(r_node == NULL)
          return true;

        bool blocked = (ast_id(r_node) == TK_TYPEALIASREF) &&
          !subj_open_alias_can_unfold_visited(r_node, true, visited);
        ast_free_unattached(r_node);
        return blocked;
      }
    }
  }

  if((id == TK_ARROW) &&
    subj_open_alias_mentions_open_param(ast_child(node), typeparams, typeargs))
    return true;

  bool child_eager = (id == TK_NOMINAL) ? false :
    (in_eager_reify || (id == TK_ARROW) || (id == TK_UNIONTYPE) ||
      (id == TK_ISECTTYPE));

  for(ast_t* child = ast_child(node); child != NULL; child = ast_sibling(child))
  {
    if(subj_open_alias_has_param_modifier(child, typeparams, typeargs,
      child_eager, visited))
      return true;
  }

  return false;
}

static bool subj_open_alias_can_unfold_visited(ast_t* alias,
  bool in_eager_reify, const alias_visit_t* visited)
{
  if(!type_mentions_typeparam(alias))
    return true;

  if(ast_id(ast_childidx(alias, 3)) != TK_NONE)
    return false;

  ast_t* def = (ast_t*)ast_data(alias);

  if((def == NULL) || alias_visit_has(visited, def))
    return false;

  alias_visit_t frame = { def, visited };
  ast_t* typeparams = ast_childidx(def, 1);
  ast_t* provides = ast_childidx(def, 3);
  ast_t* body = (provides != NULL) ? ast_child(provides) : NULL;
  ast_t* typeargs = ast_childidx(alias, 1);

  if(body == NULL)
    return false;

  if(ast_id(body) == TK_TYPEALIASREF)
  {
    ast_t* body_args = ast_childidx(body, 1);

    if(subj_open_alias_mentions_open_param(body_args, typeparams, typeargs) &&
      (ast_id(ast_childidx(body, 3)) != TK_NONE))
      return false;

    if(subj_open_alias_has_param_modifier(body_args, typeparams, typeargs,
      in_eager_reify, &frame))
      return false;

    ast_t* next = reify(body, typeparams, typeargs, NULL, true);

    if(next == NULL)
      return false;

    bool ok = (ast_id(next) == TK_TYPEALIASREF) &&
      subj_open_alias_can_unfold_visited(next, in_eager_reify, &frame);
    ast_free_unattached(next);
    return ok;
  }

  if(subj_open_alias_has_param_modifier(body, typeparams, typeargs,
    in_eager_reify, &frame))
    return false;

  if(ast_id(body) == TK_TYPEPARAMREF)
  {
    ast_t* root = typeparam_root((ast_t*)ast_data(body));
    int idx = typeparam_root_index(typeparams, root);

    if(idx >= 0)
    {
      ast_t* arg = ast_childidx(typeargs, (size_t)idx);

      if((arg != NULL) && (ast_id(arg) == TK_TYPEALIASREF))
        return subj_open_alias_can_unfold_visited(arg, in_eager_reify, NULL);
    }

    return true;
  }

  return true;
}

static bool subj_open_alias_can_unfold(ast_t* alias)
{
  return subj_open_alias_can_unfold_visited(alias, false, NULL);
}

static guard_rel_t guard_subjects_match_rec(ast_t* a, ast_t* a_tps, ast_t* b,
  ast_t* b_tps, const subj_assume_t* assume, pass_opt_t* opt);

static void subj_collect_compound_members(ast_t* node, token_id kind,
  astlist_t** members, astlist_t** owned)
{
  if(ast_id(node) == kind)
  {
    for(ast_t* child = ast_child(node); child != NULL;
      child = ast_sibling(child))
      subj_collect_compound_members(child, kind, members, owned);

    return;
  }

  if((ast_id(node) == TK_TYPEALIASREF) && subj_open_alias_can_unfold(node))
  {
    ast_t* unfolded = typealias_unfold(node);

    if(unfolded != NULL)
    {
      if(ast_id(unfolded) == kind)
      {
        *owned = astlist_push(*owned, unfolded);
        subj_collect_compound_members(unfolded, kind, members, owned);
        return;
      }

      ast_free_unattached(unfolded);
    }
  }

  *members = astlist_push(*members, node);
}

static guard_rel_t guard_subjects_match_compound(ast_t* a, ast_t* a_tps,
  ast_t* b, ast_t* b_tps, token_id kind, const subj_assume_t* assume,
  pass_opt_t* opt)
{
  astlist_t* members_a = NULL;
  astlist_t* members_b = NULL;
  astlist_t* owned = NULL;

  subj_collect_compound_members(a, kind, &members_a, &owned);
  subj_collect_compound_members(b, kind, &members_b, &owned);

  size_t nb = astlist_length(members_b);
  bool stack_matched[32];
  bool* matched_b = (nb <= 32) ? stack_matched :
    (bool*)ponyint_pool_alloc_size(nb * sizeof(bool));
  memset(matched_b, 0, nb * sizeof(bool));

  bool any_indet = false;
  bool definite_no = false;

  for(astlist_t* pa = members_a; !definite_no && (pa != NULL);
    pa = astlist_next(pa))
  {
    ast_t* ca = astlist_data(pa);
    bool found = false;
    bool mem_indet = false;
    size_t j = 0;

    for(astlist_t* pb = members_b; pb != NULL; pb = astlist_next(pb), j++)
    {
      guard_rel_t r = guard_subjects_match_rec(ca, a_tps, astlist_data(pb),
        b_tps, assume, opt);

      if(r == GUARD_REL_YES)
      {
        matched_b[j] = true;
        found = true;
        break;
      }

      if(r == GUARD_REL_INDETERMINATE)
        mem_indet = true;
    }

    if(!found)
    {
      if(!mem_indet)
        definite_no = true;
      else
        any_indet = true;
    }
  }

  if(!definite_no)
  {
    size_t j = 0;

    for(astlist_t* pb = members_b; !definite_no && (pb != NULL);
      pb = astlist_next(pb), j++)
    {
      if(matched_b[j])
        continue;

      ast_t* cb = astlist_data(pb);
      bool found = false;
      bool mem_indet = false;

      for(astlist_t* pa = members_a; pa != NULL; pa = astlist_next(pa))
      {
        guard_rel_t r = guard_subjects_match_rec(astlist_data(pa), a_tps, cb,
          b_tps, assume, opt);

        if(r == GUARD_REL_YES)
        {
          found = true;
          break;
        }

        if(r == GUARD_REL_INDETERMINATE)
          mem_indet = true;
      }

      if(!found)
      {
        if(!mem_indet)
          definite_no = true;
        else
          any_indet = true;
      }
    }
  }

  if(matched_b != stack_matched)
    ponyint_pool_free_size(nb * sizeof(bool), matched_b);

  for(astlist_t* po = owned; po != NULL; po = astlist_next(po))
    ast_free_unattached(astlist_data(po));

  astlist_free(members_a);
  astlist_free(members_b);
  astlist_free(owned);

  if(definite_no)
    return GUARD_REL_NO;

  return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
}

// Compare two guard subjects for semantic identity (see "Pony compares
// `iftype` method specialization guards for override matching and shadowing"
// in design/PONY_LANGUAGE_DESIGN.md). Closed types use bidirectional
// exact-ephemerality constraint matching; open types compare structurally so
// distinct type parameters are not conflated.
static guard_rel_t guard_subjects_match_rec(ast_t* a, ast_t* a_tps, ast_t* b,
  ast_t* b_tps, const subj_assume_t* assume, pass_opt_t* opt)
{
  if(is_type_closed(a, opt) && is_type_closed(b, opt))
  {
    bool g1 = false;
    bool g2 = false;
    bool ab = is_subtype_constraint_exact_eph_noting_guard(a, b, &g1, opt);
    bool ba = is_subtype_constraint_exact_eph_noting_guard(b, a, &g2, opt);

    if(ab && ba)
      return GUARD_REL_YES;

    if((!ab && !g1) || (!ba && !g2))
      return GUARD_REL_NO;

    return GUARD_REL_INDETERMINATE;
  }

  if((ast_id(a) == TK_TYPEALIASREF) || (ast_id(b) == TK_TYPEALIASREF))
  {
    if((ast_id(a) == TK_TYPEALIASREF) && (ast_id(b) == TK_TYPEALIASREF) &&
      subj_assume_ast_equal(a, a_tps, b, b_tps))
      return GUARD_REL_YES;

    void* def_a = (ast_id(a) == TK_TYPEALIASREF) ? ast_data(a) : NULL;
    void* def_b = (ast_id(b) == TK_TYPEALIASREF) ? ast_data(b) : NULL;
    size_t same_def = 0;

    for(const subj_assume_t* e = assume; e != NULL; e = e->prev)
    {
      if((subj_assume_ast_equal(a, a_tps, e->a, a_tps) &&
          subj_assume_ast_equal(b, b_tps, e->b, b_tps)) ||
        (subj_assume_ast_equal(a, a_tps, e->b, b_tps) &&
          subj_assume_ast_equal(b, b_tps, e->a, a_tps)))
        return GUARD_REL_YES;

      void* e_def_a = (ast_id(e->a) == TK_TYPEALIASREF) ? ast_data(e->a) : NULL;
      void* e_def_b = (ast_id(e->b) == TK_TYPEALIASREF) ? ast_data(e->b) : NULL;

      if(((e_def_a == def_a) && (e_def_b == def_b)) ||
        ((e_def_a == def_b) && (e_def_b == def_a)))
        same_def++;
    }

    if(same_def >= SUBTYPE_SAME_DEF_LIMIT)
      return GUARD_REL_INDETERMINATE;

    subj_assume_t frame = { a, b, assume };

    if((ast_id(a) == TK_TYPEALIASREF) && subj_open_alias_can_unfold(a))
    {
      ast_t* unfolded = typealias_unfold(a);

      if(unfolded == NULL)
        return GUARD_REL_NO;

      guard_rel_t r = guard_subjects_match_rec(unfolded, a_tps, b, b_tps,
        &frame, opt);
      ast_free_unattached(unfolded);
      return r;
    }

    if((ast_id(b) == TK_TYPEALIASREF) && subj_open_alias_can_unfold(b))
    {
      ast_t* unfolded = typealias_unfold(b);

      if(unfolded == NULL)
        return GUARD_REL_NO;

      guard_rel_t r = guard_subjects_match_rec(a, a_tps, unfolded, b_tps,
        &frame, opt);
      ast_free_unattached(unfolded);
      return r;
    }

    return GUARD_REL_NO;
  }

  if(ast_id(a) != ast_id(b))
    return GUARD_REL_NO;

  switch(ast_id(a))
  {
    case TK_TYPEPARAMREF:
      return subj_same_typeparamref(a, a_tps, b, b_tps) ?
        GUARD_REL_YES : GUARD_REL_NO;

    case TK_THISTYPE:
      return GUARD_REL_YES;

    case TK_TUPLETYPE:
    {
      if(ast_childcount(a) != ast_childcount(b))
        return GUARD_REL_NO;

      bool any_indet = false;
      ast_t* ca = ast_child(a);
      ast_t* cb = ast_child(b);

      while(ca != NULL)
      {
        guard_rel_t r = guard_subjects_match_rec(ca, a_tps, cb, b_tps, assume,
          opt);

        if(r == GUARD_REL_NO)
          return GUARD_REL_NO;

        if(r == GUARD_REL_INDETERMINATE)
          any_indet = true;

        ca = ast_sibling(ca);
        cb = ast_sibling(cb);
      }

      return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
    }

    case TK_NOMINAL:
    {
      if((ast_data(a) == NULL) || (ast_data(a) != ast_data(b)))
        return GUARD_REL_NO;

      token_id cap_a = type_cap(a);
      token_id eph_a = type_eph(a);
      token_id cap_b = type_cap(b);
      token_id eph_b = type_eph(b);

      if(!is_cap_sub_cap_constraint_exact_eph(cap_a, eph_a, cap_b, eph_b) ||
        !is_cap_sub_cap_constraint_exact_eph(cap_b, eph_b, cap_a, eph_a))
        return GUARD_REL_NO;

      ast_t* ta_a = ast_childidx(a, 2);
      ast_t* ta_b = ast_childidx(b, 2);

      if(ast_childcount(ta_a) != ast_childcount(ta_b))
        return GUARD_REL_NO;

      bool any_indet = false;
      ast_t* arg_a = ast_child(ta_a);
      ast_t* arg_b = ast_child(ta_b);

      while(arg_a != NULL)
      {
        guard_rel_t r = guard_subjects_match_rec(arg_a, a_tps, arg_b, b_tps,
          assume, opt);

        if(r == GUARD_REL_NO)
          return GUARD_REL_NO;

        if(r == GUARD_REL_INDETERMINATE)
          any_indet = true;

        arg_a = ast_sibling(arg_a);
        arg_b = ast_sibling(arg_b);
      }

      return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
    }

    case TK_UNIONTYPE:
    case TK_ISECTTYPE:
      return guard_subjects_match_compound(a, a_tps, b, b_tps, ast_id(a),
        assume, opt);

    case TK_ARROW:
    {
      if(ast_checkflag(a, AST_FLAG_ARROW_EPH_VAL) !=
        ast_checkflag(b, AST_FLAG_ARROW_EPH_VAL))
        return GUARD_REL_NO;

      AST_GET_CHILDREN(a, left_a, right_a);
      AST_GET_CHILDREN(b, left_b, right_b);

      guard_rel_t lr =
        (is_subj_arrow_left_token(ast_id(left_a)) ||
          is_subj_arrow_left_token(ast_id(left_b))) ?
        ((ast_id(left_a) == ast_id(left_b)) ? GUARD_REL_YES : GUARD_REL_NO) :
        guard_subjects_match_rec(left_a, a_tps, left_b, b_tps, assume, opt);

      if(lr == GUARD_REL_NO)
        return GUARD_REL_NO;

      guard_rel_t rr = guard_subjects_match_rec(right_a, a_tps, right_b, b_tps,
        assume, opt);

      if(rr == GUARD_REL_NO)
        return GUARD_REL_NO;

      if((lr == GUARD_REL_INDETERMINATE) || (rr == GUARD_REL_INDETERMINATE))
        return GUARD_REL_INDETERMINATE;

      return GUARD_REL_YES;
    }

    default:
      return GUARD_REL_NO;
  }
}

guard_rel_t guard_subjects_match(ast_t* sub_a, ast_t* a_tps, ast_t* sub_b,
  ast_t* b_tps, pass_opt_t* opt)
{
  return guard_subjects_match_rec(sub_a, a_tps, sub_b, b_tps, NULL, opt);
}

static guard_rel_t guard_shadows_clause(ast_t* e_clause, ast_t* e_owner,
  ast_t* e_tps, ast_t* l_clause, ast_t* l_owner, ast_t* l_tps,
  pass_opt_t* opt)
{
  pony_assert(ast_id(e_clause) == TK_IFTYPEGUARD);
  pony_assert(ast_id(l_clause) == TK_IFTYPEGUARD);

  ast_t* e_sub = ast_dup(ast_child(e_clause));
  ast_t* e_sup = ast_dup(ast_childidx(e_clause, 1));
  ast_t* l_sub = ast_dup(ast_child(l_clause));
  ast_t* l_sup = ast_dup(ast_childidx(l_clause, 1));

  guard_strip_method_narrowings(e_sub, e_owner);
  guard_strip_method_narrowings(e_sup, e_owner);
  guard_strip_method_narrowings(l_sub, l_owner);
  guard_strip_method_narrowings(l_sup, l_owner);

  guard_rel_t subj = guard_subjects_match(e_sub, e_tps, l_sub, l_tps, opt);

  if(subj == GUARD_REL_NO)
  {
    ast_free_unattached(e_sub);
    ast_free_unattached(e_sup);
    ast_free_unattached(l_sub);
    ast_free_unattached(l_sup);
    return GUARD_REL_NO;
  }

  if((e_tps != NULL) && (l_tps != NULL) &&
    (ast_childcount(e_tps) == ast_childcount(l_tps)))
    guard_rebind_method_typeparams(l_sup, l_tps, e_tps);

  bool stopped = false;
  bool sup_ok = is_subtype_constraint_noting_guard(l_sup, e_sup, &stopped,
    opt);

  ast_free_unattached(e_sub);
  ast_free_unattached(e_sup);
  ast_free_unattached(l_sub);
  ast_free_unattached(l_sup);

  if(!sup_ok && !stopped)
    return GUARD_REL_NO;

  if(sup_ok && (subj == GUARD_REL_YES))
    return GUARD_REL_YES;

  return GUARD_REL_INDETERMINATE;
}

// Guard shadowing (see "Pony compares `iftype` method specialization guards
// for override matching and shadowing" in design/PONY_LANGUAGE_DESIGN.md).
static guard_rel_t guard_shadows_rec(ast_t* earlier, ast_t* earlier_owner,
  ast_t* earlier_tps, ast_t* later, ast_t* later_owner, ast_t* later_tps,
  pass_opt_t* opt)
{
  if(ast_id(later) == TK_IFTYPEGUARD_OR)
  {
    bool any_indet = false;

    for(ast_t* lc = ast_child(later); lc != NULL; lc = ast_sibling(lc))
    {
      guard_rel_t r = guard_shadows_rec(earlier, earlier_owner, earlier_tps,
        lc, later_owner, later_tps, opt);

      if(r == GUARD_REL_NO)
        return GUARD_REL_NO;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
  }

  if(ast_id(earlier) == TK_IFTYPEGUARD_AND)
  {
    bool any_indet = false;

    for(ast_t* ec = ast_child(earlier); ec != NULL; ec = ast_sibling(ec))
    {
      guard_rel_t r = guard_shadows_rec(ec, earlier_owner, earlier_tps,
        later, later_owner, later_tps, opt);

      if(r == GUARD_REL_NO)
        return GUARD_REL_NO;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
  }

  if(ast_id(earlier) == TK_IFTYPEGUARD_OR)
  {
    bool any_indet = false;

    for(ast_t* ec = ast_child(earlier); ec != NULL; ec = ast_sibling(ec))
    {
      guard_rel_t r = guard_shadows_rec(ec, earlier_owner, earlier_tps,
        later, later_owner, later_tps, opt);

      if(r == GUARD_REL_YES)
        return GUARD_REL_YES;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;
  }

  if(ast_id(later) == TK_IFTYPEGUARD_AND)
  {
    bool any_indet = false;

    for(ast_t* lc = ast_child(later); lc != NULL; lc = ast_sibling(lc))
    {
      guard_rel_t r = guard_shadows_rec(earlier, earlier_owner, earlier_tps,
        lc, later_owner, later_tps, opt);

      if(r == GUARD_REL_YES)
        return GUARD_REL_YES;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;
  }

  return guard_shadows_clause(earlier, earlier_owner, earlier_tps,
    later, later_owner, later_tps, opt);
}

guard_rel_t guard_shadows_3val(ast_t* earlier, ast_t* earlier_owner,
  ast_t* earlier_tps, ast_t* later, ast_t* later_owner, ast_t* later_tps,
  pass_opt_t* opt)
{
  if((earlier_tps != NULL) && (later_tps != NULL) &&
    (ast_childcount(earlier_tps) != ast_childcount(later_tps)))
    return GUARD_REL_NO;

  bool saved_comparing = opt->check.comparing_methods;
  opt->check.comparing_methods = true;
  subtype_non_monotone_state_t saved_nm = subtype_non_monotone_begin();

  guard_rel_t res = guard_shadows_rec(earlier, earlier_owner, earlier_tps,
    later, later_owner, later_tps, opt);

  subtype_non_monotone_end(saved_nm);
  opt->check.comparing_methods = saved_comparing;
  return res;
}

static guard_rel_t guard_matches_clause(ast_t* ca, ast_t* a_owner,
  ast_t* a_tps, ast_t* cb, ast_t* b_owner, ast_t* b_tps, pass_opt_t* opt)
{
  pony_assert(ast_id(ca) == TK_IFTYPEGUARD);
  pony_assert(ast_id(cb) == TK_IFTYPEGUARD);

  ast_t* a_sub = ast_dup(ast_child(ca));
  ast_t* a_sup = ast_dup(ast_childidx(ca, 1));
  ast_t* b_sub = ast_dup(ast_child(cb));
  ast_t* b_sup = ast_dup(ast_childidx(cb, 1));

  guard_strip_method_narrowings(a_sub, a_owner);
  guard_strip_method_narrowings(a_sup, a_owner);
  guard_strip_method_narrowings(b_sub, b_owner);
  guard_strip_method_narrowings(b_sup, b_owner);

  guard_rel_t subj = guard_subjects_match(a_sub, a_tps, b_sub, b_tps, opt);

  if(subj == GUARD_REL_NO)
  {
    ast_free_unattached(a_sub);
    ast_free_unattached(a_sup);
    ast_free_unattached(b_sub);
    ast_free_unattached(b_sup);
    return GUARD_REL_NO;
  }

  if((a_tps != NULL) && (b_tps != NULL) &&
    (ast_childcount(a_tps) == ast_childcount(b_tps)))
    guard_rebind_method_typeparams(a_sup, a_tps, b_tps);

  bool g1 = false;
  bool g2 = false;
  bool ab = is_subtype_constraint_exact_eph_noting_guard(a_sup, b_sup, &g1,
    opt);
  bool ba = is_subtype_constraint_exact_eph_noting_guard(b_sup, a_sup, &g2,
    opt);

  ast_free_unattached(a_sub);
  ast_free_unattached(a_sup);
  ast_free_unattached(b_sub);
  ast_free_unattached(b_sup);

  if((!ab && !g1) || (!ba && !g2))
    return GUARD_REL_NO;

  if(ab && ba && (subj == GUARD_REL_YES))
    return GUARD_REL_YES;

  return GUARD_REL_INDETERMINATE;
}

static ast_t* guard_first_clause(ast_t* guard)
{
  if((ast_id(guard) == TK_IFTYPEGUARD_AND) ||
    (ast_id(guard) == TK_IFTYPEGUARD_OR))
    return ast_child(guard);

  return guard;
}

static ast_t* guard_next_clause(ast_t* guard, ast_t* cur)
{
  if((ast_id(guard) == TK_IFTYPEGUARD_AND) ||
    (ast_id(guard) == TK_IFTYPEGUARD_OR))
    return ast_sibling(cur);

  (void)cur;
  return NULL;
}

// Clause-set matching (see "Pony compares `iftype` method specialization
// guards for override matching and shadowing" in
// design/PONY_LANGUAGE_DESIGN.md).
static guard_rel_t guard_matches_rec(ast_t* a, ast_t* a_owner, ast_t* a_tps,
  ast_t* b, ast_t* b_owner, ast_t* b_tps, pass_opt_t* opt)
{
  if((a == NULL) || (b == NULL))
    return GUARD_REL_NO;

  token_id aid = ast_id(a);
  token_id bid = ast_id(b);

  if((aid == TK_IFTYPEGUARD) && (bid == TK_IFTYPEGUARD))
    return guard_matches_clause(a, a_owner, a_tps, b, b_owner, b_tps, opt);

  bool mixed_and_or =
    ((aid == TK_IFTYPEGUARD_AND) && (bid == TK_IFTYPEGUARD_OR)) ||
    ((aid == TK_IFTYPEGUARD_OR) && (bid == TK_IFTYPEGUARD_AND));

  if(mixed_and_or)
  {
    bool any_indet = false;

    for(ast_t* ca = guard_first_clause(a); ca != NULL;
      ca = guard_next_clause(a, ca))
    {
      for(ast_t* cb = guard_first_clause(b); cb != NULL;
        cb = guard_next_clause(b, cb))
      {
        guard_rel_t r = guard_matches_clause(ca, a_owner, a_tps, cb, b_owner,
          b_tps, opt);

        if(r == GUARD_REL_NO)
          return GUARD_REL_NO;

        if(r == GUARD_REL_INDETERMINATE)
          any_indet = true;
      }
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
  }

  bool any_indet = false;

  for(ast_t* ca = guard_first_clause(a); ca != NULL;
    ca = guard_next_clause(a, ca))
  {
    bool matched = false;
    bool clause_indet = false;

    for(ast_t* cb = guard_first_clause(b); cb != NULL;
      cb = guard_next_clause(b, cb))
    {
      guard_rel_t r = guard_matches_clause(ca, a_owner, a_tps, cb, b_owner,
        b_tps, opt);

      if(r == GUARD_REL_YES)
      {
        matched = true;
        break;
      }

      if(r == GUARD_REL_INDETERMINATE)
        clause_indet = true;
    }

    if(!matched)
    {
      if(!clause_indet)
        return GUARD_REL_NO;

      any_indet = true;
    }
  }

  for(ast_t* cb = guard_first_clause(b); cb != NULL;
    cb = guard_next_clause(b, cb))
  {
    bool matched = false;
    bool clause_indet = false;

    for(ast_t* ca = guard_first_clause(a); ca != NULL;
      ca = guard_next_clause(a, ca))
    {
      guard_rel_t r = guard_matches_clause(ca, a_owner, a_tps, cb, b_owner,
        b_tps, opt);

      if(r == GUARD_REL_YES)
      {
        matched = true;
        break;
      }

      if(r == GUARD_REL_INDETERMINATE)
        clause_indet = true;
    }

    if(!matched)
    {
      if(!clause_indet)
        return GUARD_REL_NO;

      any_indet = true;
    }
  }

  return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
}

guard_rel_t guard_matches_3val(ast_t* a, ast_t* a_owner, ast_t* a_tps,
  ast_t* b, ast_t* b_owner, ast_t* b_tps, pass_opt_t* opt)
{
  if((a_tps != NULL) && (b_tps != NULL) &&
    (ast_childcount(a_tps) != ast_childcount(b_tps)))
    return GUARD_REL_NO;

  bool saved_comparing = opt->check.comparing_methods;
  opt->check.comparing_methods = true;

  guard_rel_t res = guard_matches_rec(a, a_owner, a_tps, b, b_owner, b_tps,
    opt);

  opt->check.comparing_methods = saved_comparing;
  return res;
}

static guard_rel_t guard_covered_by_clause_types(ast_t* super_sub,
  ast_t* super_sup, ast_t* super_tps, ast_t* sub_sub, ast_t* sub_sup,
  ast_t* sub_tps, pass_opt_t* opt)
{
  bool tuple_indet = false;

  if((ast_id(sub_sub) == TK_TUPLETYPE) && (ast_id(sub_sup) == TK_TUPLETYPE) &&
    (ast_childcount(sub_sub) == ast_childcount(sub_sup)))
  {
    ast_t* sub_c = ast_child(sub_sub);
    ast_t* sup_c = ast_child(sub_sup);

    while((sub_c != NULL) && (sup_c != NULL))
    {
      guard_rel_t r = guard_covered_by_clause_types(super_sub, super_sup,
        super_tps, sub_c, sup_c, sub_tps, opt);

      if(r == GUARD_REL_YES)
        return GUARD_REL_YES;

      if(r == GUARD_REL_INDETERMINATE)
        tuple_indet = true;

      sub_c = ast_sibling(sub_c);
      sup_c = ast_sibling(sup_c);
    }
  }

  guard_rel_t subj = guard_subjects_match(sub_sub, sub_tps, super_sub,
    super_tps, opt);

  if(subj == GUARD_REL_NO)
    return tuple_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;

  ast_t* sub_sup_cmp = ast_dup(sub_sup);

  if((sub_tps != NULL) && (super_tps != NULL) &&
    (ast_childcount(sub_tps) == ast_childcount(super_tps)))
    guard_rebind_method_typeparams(sub_sup_cmp, sub_tps, super_tps);

  bool g1 = false;
  bool g2 = false;
  bool ab = is_subtype_constraint_exact_eph_noting_guard(sub_sup_cmp,
    super_sup, &g1, opt);
  bool ba = is_subtype_constraint_exact_eph_noting_guard(super_sup,
    sub_sup_cmp, &g2, opt);
  ast_free_unattached(sub_sup_cmp);

  if((!ab && !g1) || (!ba && !g2))
    return tuple_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;

  if(ab && ba && (subj == GUARD_REL_YES))
    return GUARD_REL_YES;

  return GUARD_REL_INDETERMINATE;
}

static guard_rel_t guard_covered_by_clause(ast_t* super_c, ast_t* super_owner,
  ast_t* super_tps, ast_t* sub_c, ast_t* sub_owner, ast_t* sub_tps,
  pass_opt_t* opt)
{
  pony_assert(ast_id(super_c) == TK_IFTYPEGUARD);
  pony_assert(ast_id(sub_c) == TK_IFTYPEGUARD);

  ast_t* super_sub = ast_dup(ast_child(super_c));
  ast_t* super_sup = ast_dup(ast_childidx(super_c, 1));
  ast_t* sub_sub = ast_dup(ast_child(sub_c));
  ast_t* sub_sup = ast_dup(ast_childidx(sub_c, 1));

  guard_strip_method_narrowings(super_sub, super_owner);
  guard_strip_method_narrowings(super_sup, super_owner);
  guard_strip_method_narrowings(sub_sub, sub_owner);
  guard_strip_method_narrowings(sub_sup, sub_owner);

  guard_rel_t res = guard_covered_by_clause_types(super_sub, super_sup,
    super_tps, sub_sub, sub_sup, sub_tps, opt);

  ast_free_unattached(super_sub);
  ast_free_unattached(super_sup);
  ast_free_unattached(sub_sub);
  ast_free_unattached(sub_sup);
  return res;
}

static guard_rel_t guard_covered_by_rec(ast_t* super_g, ast_t* super_owner,
  ast_t* super_tps, ast_t* sub_alt, ast_t* sub_owner, ast_t* sub_tps,
  pass_opt_t* opt)
{
  if(ast_id(super_g) == TK_IFTYPEGUARD_AND)
  {
    bool any_indet = false;

    for(ast_t* sc = ast_child(super_g); sc != NULL; sc = ast_sibling(sc))
    {
      guard_rel_t r = guard_covered_by_rec(sc, super_owner, super_tps, sub_alt,
        sub_owner, sub_tps, opt);

      if(r == GUARD_REL_NO)
        return GUARD_REL_NO;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_YES;
  }

  if(ast_id(super_g) == TK_IFTYPEGUARD_OR)
  {
    bool any_indet = false;

    for(ast_t* sc = ast_child(super_g); sc != NULL; sc = ast_sibling(sc))
    {
      guard_rel_t r = guard_covered_by_rec(sc, super_owner, super_tps, sub_alt,
        sub_owner, sub_tps, opt);

      if(r == GUARD_REL_YES)
        return GUARD_REL_YES;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;
  }

  if(ast_id(sub_alt) == TK_IFTYPEGUARD_AND)
  {
    bool any_indet = false;

    for(ast_t* ac = ast_child(sub_alt); ac != NULL; ac = ast_sibling(ac))
    {
      guard_rel_t r = guard_covered_by_rec(super_g, super_owner, super_tps, ac,
        sub_owner, sub_tps, opt);

      if(r == GUARD_REL_YES)
        return GUARD_REL_YES;

      if(r == GUARD_REL_INDETERMINATE)
        any_indet = true;
    }

    return any_indet ? GUARD_REL_INDETERMINATE : GUARD_REL_NO;
  }

  return guard_covered_by_clause(super_g, super_owner, super_tps, sub_alt,
    sub_owner, sub_tps, opt);
}

guard_rel_t guard_covered_by_3val(ast_t* super_guard, ast_t* super_owner,
  ast_t* super_tps, ast_t* sub_alt, ast_t* sub_owner, ast_t* sub_tps,
  pass_opt_t* opt)
{
  if((super_tps != NULL) && (sub_tps != NULL) &&
    (ast_childcount(super_tps) != ast_childcount(sub_tps)))
    return GUARD_REL_NO;

  bool saved_comparing = opt->check.comparing_methods;
  opt->check.comparing_methods = true;

  guard_rel_t res = guard_covered_by_rec(super_guard, super_owner, super_tps,
    sub_alt, sub_owner, sub_tps, opt);

  opt->check.comparing_methods = saved_comparing;
  return res;
}
