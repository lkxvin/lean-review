/-
Copyright (c) 2019 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jovan Gerbscheid, Patrick Massot, Simon Hudon, Alice Laroche, Frédéric Dupuis,
Jireh Loreaux
-/
module

public meta import Lean.Elab.Tactic.Conv.Simp
public meta import Lean.Elab.ConfigEval
public import Mathlib.Logic.Basic
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Push.Attr
public import Mathlib.Util.AtLocation

/-!
# The `push` and `pull` tactics

The `push` tactic pushes a given constant inside expressions: it can be applied to goals as well
as local hypotheses and also works as a `conv` tactic.

The `pull` tactic does the reverse: it pulls the given constant towards the head of the expression.
-/

public meta section

namespace Mathlib.Tactic.Push

variable (p q : Prop) {α : Sort*} (s : α → Prop)

-- The more specific `Classical.not_imp` is attempted before the more general `not_forall_eq`.
-- This happens because `not_forall_eq` is handled manually in `pushNegBuiltin`.
attribute [push] not_not not_or Classical.not_imp not_false_eq_true not_true_eq_false
attribute [push ←] ne_eq

@[push] theorem not_iff : ¬ (p ↔ q) ↔ (p ∧ ¬ q) ∨ (¬ p ∧ q) :=
  _root_.not_iff.trans <| iff_iff_and_or_not_and_not.trans <| by rw [not_not, or_comm]
@[push] theorem not_exists : (¬ Exists s) ↔ (∀ x, binderNameHint x s <| ¬ s x) :=
  _root_.not_exists

-- TODO: lemmas involving `∃` should be tagged using `binderNameHint`,
-- and lemmas involving `∀` would need manual rewriting to keep the binder name.
attribute [push]
  forall_const forall_and forall_or_left forall_or_right forall_eq forall_eq' Classical.skolem
  exists_const exists_or exists_and_left exists_and_right exists_eq exists_eq'
  and_or_left and_or_right and_true true_and and_false false_and
  or_and_left or_and_right or_true true_or or_false false_or

-- these lemmas are only for the `pull` tactic
attribute [push low]
  forall_and_left forall_and_right -- needs lower priority than `forall_and` in the `pull` tactic

attribute [push ←] Function.id_def

-- TODO: decide if we want this lemma, and if so, fix the proofs that break as a result
-- @[push high] theorem Nat.not_nonneg_iff_eq_zero (n : Nat) : ¬ 0 < n ↔ n = 0 :=
--   Nat.not_lt.trans Nat.le_zero

theorem not_and_eq : (¬ (p ∧ q)) = (p → ¬ q) := propext not_and
theorem not_and_or_eq : (¬ (p ∧ q)) = (¬ p ∨ ¬ q) := propext not_and_or
theorem not_forall_eq : (¬ ∀ x, s x) = (∃ x, ¬ s x) := propext not_forall

/-- Set `distrib` to true in `push Not` and related tactics. -/
register_option push_neg.use_distrib : Bool :=
  { defValue := false
    descr := "Set `distrib` to true in `push_neg` and related tactics." }

open Lean Meta Elab.Tactic Parser.Tactic

/-- The configuration options for the `push` tactic. -/
structure Config where
  distrib : Bool := false
