/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Aesop
public import Mathlib.CategoryTheory.Category.Basic
public meta import Mathlib.Tactic.ToDual

/-!
The `check_compositions` tactic,
which checks the typing of categorical compositions in the goal,
reporting discrepancies at "instances and reducible" transparency.

Reports from this tactic do not necessarily indicate a problem,
although typically `simp` should reduce rather than increase the reported discrepancies.

`check_compositions` may be useful in diagnosing uses of `erw` in the category theory library.
-/

public meta section

namespace Mathlib.Tactic.CheckCompositions

open CategoryTheory

open Lean Meta Elab Tactic

/-- Find appearances of `CategoryStruct.comp C inst X Y Z f g`, and apply `f` to each. -/
def forEachComposition (e : Expr) (f : Expr → MetaM Unit) : MetaM Unit := do
  e.forEach (fun e ↦ if e.isAppOfArity ``CategoryStruct.comp 7 then f e else pure ())
