/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Rify
public import Mathlib.Data.NNReal.Basic -- shake: keep (tactic dependency)

/-!
# NNReal linarith preprocessing

This file contains a `linarith` preprocessor for converting (in)equalities in `ℝ≥0` to `ℝ`.

By overriding the behaviour of the placeholder preprocessor `nnrealToReal` (which does nothing
unless this file is imported) `linarith` can still be used without importing `NNReal`.
-/

public meta section

namespace Mathlib.Tactic.Linarith

open Lean Meta

/--
`isNNRealProp tp` is true iff `tp` is an inequality or equality between nonnegative real numbers
or the negation thereof.
-/
partial def isNNRealProp (e : Expr) : MetaM Bool := succeeds do
  let (_, _, .const ``NNReal _, _, _) ← e.ineqOrNotIneq? | failure

/-- If `e` is of the form `((x : ℝ≥0) : ℝ)`, `NNReal.toReal e` returns `x`. -/
def getNNRealToRealArg? (e : Expr) : Option Expr :=
  match e with
  | .app (.const ``NNReal.toReal _) n => some n
  | _ => none

@[deprecated (since := "2026-05-27")] alias isNNRealtoReal := getNNRealToRealArg?
