#ifndef TYPE_GUARD_H
#define TYPE_GUARD_H

#include <platform.h>
#include "../ast/ast.h"
#include "../pass/pass.h"

PONY_EXTERN_C_BEGIN

/**
 * Four-valued evaluation outcome for an iftype method specialization guard
 * (design/PONY_LANGUAGE_DESIGN.md).
 */
typedef enum
{
  IFTYPE_FALSE,
  IFTYPE_TRUE,
  IFTYPE_UNDECIDED,
  IFTYPE_INDETERMINATE
} iftype_eval_t;

/**
 * Three-valued guard comparison outcome for override matching and shadowing.
 */
typedef enum
{
  GUARD_REL_NO,
  GUARD_REL_YES,
  GUARD_REL_INDETERMINATE
} guard_rel_t;

/**
 * Rebind TK_TYPEPARAMREF nodes inside `ast` whose root matches `src_tps[i]`
 * to `dst_tps[i]`, updating their capabilities to match `dst_tps[i]`.
 */
void guard_rebind_method_typeparams(ast_t* ast, ast_t* src_tps,
  ast_t* dst_tps);

/**
 * Duplicate a TK_TYPEPARAMS node into a new unattached copy whose internal
 * constraint references point to the copy's own TK_TYPEPARAM nodes. Caller
 * owns the returned AST.
 */
ast_t* guard_dup_rebound_typeparams(ast_t* tps);

/**
 * Strip type-parameter narrowings whose origin lies under `narrowing_owner`
 * (a method node: TK_FUN, TK_BE, or TK_NEW) from `ast` in place.
 */
void guard_strip_method_narrowings(ast_t* ast, ast_t* narrowing_owner);

/**
 * Evaluate an iftype guard under four-valued semantics. When `narrowing_owner`
 * is non-NULL, it must be the owning method node (TK_FUN, TK_BE, or TK_NEW);
 * guard narrowings owned by it are ignored during evaluation.
 */
iftype_eval_t guard_eval(ast_t* guard, ast_t* narrowing_owner,
  pass_opt_t* opt);

/**
 * Simplify the guard on `method` in place and return its four-valued
 * evaluation result.
 * - IFTYPE_TRUE: removes the guard and rewrites references to its narrowings.
 * - IFTYPE_UNDECIDED: simplifies compound guard clauses and rewrites
 *   references to dropped narrowings.
 * - IFTYPE_FALSE / IFTYPE_INDETERMINATE: leaves `method` unchanged.
 */
iftype_eval_t guard_simplify_on_method(ast_t* method, pass_opt_t* opt);

/**
 * Remove the guard on `method` in place (replacing child 5 with TK_NONE) and
 * rewrite references to its narrowing stores without re-evaluating the guard.
 */
void guard_clear_on_method(ast_t* method, pass_opt_t* opt);

/**
 * Non-mutating guard simplification that writes the four-valued outcome to
 * `*out_eval`. When `super_method_tps` is non-NULL with the same arity as
 * `sub_method_tps`, undecided or indeterminate clauses are re-evaluated under
 * `super_method_tps`. When `narrowing_owner` is non-NULL, it must be the
 * owning method node (TK_FUN, TK_BE, or TK_NEW). When `guard` is NULL or
 * TK_NONE, sets `*out_eval` to IFTYPE_TRUE and returns NULL. Otherwise, returns
 * a newly allocated stripped and rebound guard copy when `*out_eval` is
 * IFTYPE_UNDECIDED or IFTYPE_TRUE (caller owns and frees), and returns NULL
 * for IFTYPE_FALSE or IFTYPE_INDETERMINATE.
 */
ast_t* guard_simplify_copy(ast_t* guard, ast_t* narrowing_owner,
  ast_t* sub_method_tps, ast_t* super_method_tps, iftype_eval_t* out_eval,
  pass_opt_t* opt);

/**
 * Three-valued guard subject identity check. When `a_tps` and `b_tps` are
 * non-NULL, method type parameters are matched by position in those lists;
 * when both are NULL, method type parameters are matched by position in their
 * enclosing methods.
 */
guard_rel_t guard_subjects_match(ast_t* sub_a, ast_t* a_tps, ast_t* sub_b,
  ast_t* b_tps, pass_opt_t* opt);

/**
 * Three-valued guard shadowing check: whether `earlier` matches every
 * instantiation matched by `later`. Establishes a fresh non-monotone boundary.
 */
guard_rel_t guard_shadows_3val(ast_t* earlier, ast_t* earlier_owner,
  ast_t* earlier_tps, ast_t* later, ast_t* later_owner, ast_t* later_tps,
  pass_opt_t* opt);

/**
 * Three-valued override guard matching check. Inherits any active enclosing
 * non-monotone boundary without raising it.
 */
guard_rel_t guard_matches_3val(ast_t* a, ast_t* a_owner, ast_t* a_tps,
  ast_t* b, ast_t* b_owner, ast_t* b_tps, pass_opt_t* opt);

/**
 * Three-valued earlier-supertype coverage check: whether `super_guard` covers
 * every instantiation matching `sub_alt` through structural clause
 * decomposition, tuple element decomposition, and exact semantic clause
 * equivalence. Uses exact equivalence rather than one-way shadowing because
 * interface subtyping with `iftype` specializations is not transitive
 * (`X <: I1` and `I1 <: I2` does not imply `X <: I2`). `sub_alt` must be a
 * single alternative (TK_IFTYPEGUARD or TK_IFTYPEGUARD_AND, not
 * TK_IFTYPEGUARD_OR). Inherits any active enclosing non-monotone boundary
 * without raising it.
 */
guard_rel_t guard_covered_by_3val(ast_t* super_guard, ast_t* super_owner,
  ast_t* super_tps, ast_t* sub_alt, ast_t* sub_owner, ast_t* sub_tps,
  pass_opt_t* opt);

PONY_EXTERN_C_END

#endif
