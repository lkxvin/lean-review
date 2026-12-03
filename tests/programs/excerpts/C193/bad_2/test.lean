/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module

public import Batteries.Data.List.Perm
public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.InsertIdx

/-!
# List Permutations

This file develops theory about the `List.Perm` relation.

## Notation

The notation `~` is used for permutation equivalence.
-/

public section

-- Make sure we don't import algebra
assert_not_exists Monoid Preorder

open Nat

namespace List
variable {α β : Type*} {l : List α}

open Perm (swap)

lemma perm_rfl : l ~ l := Perm.refl _

attribute [symm] Perm.symm
attribute [trans] Perm.trans

instance : Std.Symm (α := List α) Perm := ⟨fun _ _ ↦ .symm⟩

theorem Perm.subset_congr_left {l₁ l₂ l₃ : List α} (h : l₁ ~ l₂) : l₁ ⊆ l₃ ↔ l₂ ⊆ l₃ :=
  ⟨h.symm.subset.trans, h.subset.trans⟩

theorem Perm.subset_congr_right {l₁ l₂ l₃ : List α} (h : l₁ ~ l₂) : l₃ ⊆ l₁ ↔ l₃ ⊆ l₂ :=
  ⟨fun h' => h'.trans h.subset, fun h' => h'.trans h.symm.subset⟩

theorem set_perm_cons_eraseIdx {n : ℕ} (h : n < l.length) (a : α) :
    l.set n a ~ a :: l.eraseIdx n := by
  rw [← insertIdx_eraseIdx_self (Nat.ne_of_lt h)]
  convert perm_insertIdx _ _ ?_
  rw [length_eraseIdx_of_lt h]
  exact Nat.le_sub_one_of_lt h
