/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Algebra.Order.Invertible
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Tactic.NormNum.Eq
public meta import Mathlib.Tactic.NormNum.Result

/-!
# `norm_num` extensions for inequalities.
-/

public meta section

open Lean Meta Qq

namespace Mathlib.Meta.NormNum

variable {u : Level}

/-- Helper function to synthesize typed `Semiring α` `PartialOrder α` `IsOrderedRing α`
expressions. -/
def inferOrderedSemiring (α : Q(Type u)) : MetaM <|
    (_ : Q(Semiring $α)) × (_ : Q(PartialOrder $α)) × Q(IsOrderedRing $α) :=
  let go := do
    let semiring ← synthInstanceQ q(Semiring $α)
    let partialOrder ← synthInstanceQ q(PartialOrder $α)
    let isOrderedRing ← synthInstanceQ q(IsOrderedRing $α)
    return ⟨semiring, partialOrder, isOrderedRing⟩
  go <|> throwError "not an ordered semiring"

/-- Helper function to synthesize typed `Ring α` `PartialOrder α` `IsOrderedRing α`
expressions. -/
def inferOrderedRing (α : Q(Type u)) : MetaM <|
    (_ : Q(Ring $α)) × (_ : Q(PartialOrder $α)) × Q(IsOrderedRing $α) :=
  let go := do
    let ring ← synthInstanceQ q(Ring $α)
    let partialOrder ← synthInstanceQ q(PartialOrder $α)
    let isOrderedRing ← synthInstanceQ q(IsOrderedRing $α)
    return ⟨ring, partialOrder, isOrderedRing⟩
  go <|> throwError "not an ordered ring"

/-- Helper function to synthesize typed `Semifield α` `LinearOrder α` `IsStrictOrderedRing α`
expressions. -/
def inferLinearOrderedSemifield (α : Q(Type u)) : MetaM <|
    (_ : Q(Semifield $α)) × (_ : Q(LinearOrder $α)) × Q(IsStrictOrderedRing $α) :=
  let go := do
    let semifield ← synthInstanceQ q(Semifield $α)
    let linearOrder ← synthInstanceQ q(LinearOrder $α)
    let isStrictOrderedRing ← synthInstanceQ q(IsStrictOrderedRing $α)
    return ⟨semifield, linearOrder, isStrictOrderedRing⟩
  go <|> throwError "not a linear ordered semifield"

/-- Helper function to synthesize typed `Field α` `LinearOrder α` `IsStrictOrderedRing α`
expressions. -/
def inferLinearOrderedField (α : Q(Type u)) : MetaM <|
    (_ : Q(Field $α)) × (_ : Q(LinearOrder $α)) × Q(IsStrictOrderedRing $α) :=
  let go := do
    let field ← synthInstanceQ q(Field $α)
    let linearOrder ← synthInstanceQ q(LinearOrder $α)
    let isStrictOrderedRing ← synthInstanceQ q(IsStrictOrderedRing $α)
    return ⟨field, linearOrder, isStrictOrderedRing⟩
  go <|> throwError "not a linear ordered field"

variable {α : Type*}

theorem isNat_le_true [Semiring α] [PartialOrder α] [IsOrderedRing α] : {a b : α} → {a' b' : ℕ} →
    IsNat a a' → IsNat b b' → Nat.ble a' b' = true → a ≤ b
  | _, _, _, _, ⟨rfl⟩, ⟨rfl⟩, h => Nat.mono_cast (Nat.le_of_ble_eq_true h)

theorem isNat_lt_false [Semiring α] [PartialOrder α] [IsOrderedRing α] {a b : α} {a' b' : ℕ}
    (ha : IsNat a a') (hb : IsNat b b') (h : Nat.ble b' a' = true) : ¬a < b :=
  not_lt_of_ge (isNat_le_true hb ha h)

theorem isNNRat_le_true [Semiring α] [LinearOrder α] [IsStrictOrderedRing α] :
    {a b : α} → {na nb : ℕ} → {da db : ℕ} →
    IsNNRat a na da → IsNNRat b nb db →
    decide (Nat.mul na (db) ≤ Nat.mul nb (da)) → a ≤ b
  | _, _, _, _, da, db, ⟨_, rfl⟩, ⟨_, rfl⟩, h => by
    have h := (Nat.cast_le (α := α)).mpr <| of_decide_eq_true h
    have ha : 0 ≤ ⅟(da : α) := invOf_nonneg.mpr <| Nat.cast_nonneg da
    have hb : 0 ≤ ⅟(db : α) := invOf_nonneg.mpr <| Nat.cast_nonneg db
    have h := (mul_le_mul_of_nonneg_left · hb) <| mul_le_mul_of_nonneg_right h ha
    rw [← mul_assoc, Nat.commute_cast] at h
    simp only [Nat.mul_eq, Nat.cast_mul, mul_invOf_cancel_right'] at h
    rwa [Nat.commute_cast] at h

theorem isNNRat_lt_true [Semiring α] [LinearOrder α] [IsStrictOrderedRing α] :
    {a b : α} → {na nb : ℕ} → {da db : ℕ} →
    IsNNRat a na da → IsNNRat b nb db → decide (na * db < nb * da) → a < b
  | _, _, _, _, da, db, ⟨_, rfl⟩, ⟨_, rfl⟩, h => by
    have h := (Nat.cast_lt (α := α)).mpr <| of_decide_eq_true h
    have ha : 0 < ⅟(da : α) := pos_invOf_of_invertible_cast da
    have hb : 0 < ⅟(db : α) := pos_invOf_of_invertible_cast db
    have h := (mul_lt_mul_of_pos_left · hb) <| mul_lt_mul_of_pos_right h ha
    rw [← mul_assoc, Nat.commute_cast] at h
    simp? at h says simp only [Nat.cast_mul, mul_invOf_cancel_right'] at h
    rwa [Nat.commute_cast] at h
