/-
Copyright (c) 2025 Vasilii Nesterov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasilii Nesterov
-/
module

import all Lean.Elab.Tactic.Induction
public import Mathlib.Data.PNat.Basic
public meta import Mathlib.Tactic.ToAdditive


/-!
# `pnat_to_nat`

This file implements the `pnat_to_nat` tactic that shifts `PNat`s in the context to `Nat`.

## Implementation details
The implementation follows these steps:
1. For each `x : PNat` in the context, add the hypothesis `0 < (↑x : ℕ)`.
2. Translate arithmetic on `PNat` to `Nat` using the `pnat_to_nat_coe` simp set.

-/

public meta section

namespace Mathlib.Tactic.PNatToNat

open Lean Meta Elab Tactic Qq

/-- For each `x : PNat` in the context, add the hypothesis `0 < (↑x : ℕ)`. -/
elab "pnat_positivity" : tactic => withMainContext do
  let result ← (← getLCtx).foldlM (init := ← getMainGoal) fun g decl => do
    let ⟨1, declType, declExpr⟩ ← inferTypeQ decl.toExpr | return g
    let ~q(PNat) := declType | return g
    let pf := q(PNat.pos $declExpr)
    let ctx ← getLCtx
    let alreadyDeclared := Option.isSome <| ← ctx.findDeclM? fun ldecl => do
      if ← isDefEq ldecl.type q(0 < PNat.val $declExpr) then
        pure <| some ()
      else
        pure none
    if alreadyDeclared then
      return g
    let (_, mvarIdNew) ← (← g.assert .anonymous q(0 < PNat.val $declExpr) pf).intro1P
    return mvarIdNew
  setGoals [result]

@[pnat_to_nat_coe]
lemma coe_inj (m n : PNat) : m = n ↔ (m : ℕ) = (n : ℕ) := by
  -- `simp` knows `PNat.coe_inj`
  simp
