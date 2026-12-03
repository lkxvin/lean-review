/-
Copyright (c) 2025 Jeremy Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Tan
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation

/-!
# Properties of relative upper/lower sets

This file proves results on `IsRelUpperSet` and `IsRelLowerSet`.
-/

public section

open Set

variable {α : Type*} {ι : Sort*} {κ : ι → Sort*} {s t : Set α} {a b : α} {P : α → Prop}

section LE

variable [LE α]

@[simp] lemma isRelUpperSet_true_iff_isUpperSet :
    IsRelUpperSet s (fun _ ↦ True) ↔ IsUpperSet s := by
  grind [IsUpperSet, IsRelUpperSet]

@[simp] lemma isRelLowerSet_true_iff_isLowerSet :
    IsRelLowerSet s (fun _ ↦ True) ↔ IsLowerSet s := by
  grind [IsLowerSet, IsRelLowerSet]

variable (P) in
lemma IsUpperSet.isRelUpperSet_sep (hs : IsUpperSet s) : IsRelUpperSet {x ∈ s | P x} P :=
  fun _ h => ⟨h.2, fun _ ht hp => ⟨hs ht h.1, hp⟩⟩
