/-
Copyright (c) 2024 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.Data.Set.Functor
public import Mathlib.Order.Sublattice
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Complete Sublattices

This file defines complete sublattices. These are subsets of complete lattices which are closed
under arbitrary suprema and infima. As a standard example one could take the complete sublattice of
invariant submodules of some module with respect to a linear map.

## Main definitions:
* `CompleteSublattice`: the definition of a complete sublattice
* `CompleteSublattice.mk'`: an alternate constructor for a complete sublattice, demanding fewer
  hypotheses
* `CompleteSublattice.instCompleteLattice`: a complete sublattice is a complete lattice
* `CompleteSublattice.map`: complete sublattices push forward under complete lattice morphisms.
* `CompleteSublattice.comap`: complete sublattices pull back under complete lattice morphisms.

-/

@[expose] public section

open Function Set

variable (α β : Type*) [CompleteLattice α] [CompleteLattice β] (f : CompleteLatticeHom α β)

/-- A complete sublattice is a subset of a complete lattice that is closed under arbitrary suprema
and infima. -/
structure CompleteSublattice extends Sublattice α where
  sSupClosed' : ∀ ⦃s : Set α⦄, s ⊆ carrier → sSup s ∈ carrier
  sInfClosed' : ∀ ⦃s : Set α⦄, s ⊆ carrier → sInf s ∈ carrier

variable {α β}

namespace CompleteSublattice

/-- To check that a subset is a complete sublattice, one does not need to check that it is closed
under binary `Sup` since this follows from the stronger `sSup` condition. Likewise for infima. -/
@[simps] def mk' (carrier : Set α)
    (sSupClosed' : ∀ ⦃s : Set α⦄, s ⊆ carrier → sSup s ∈ carrier)
    (sInfClosed' : ∀ ⦃s : Set α⦄, s ⊆ carrier → sInf s ∈ carrier) :
    CompleteSublattice α where
  carrier := carrier
  sSupClosed' := sSupClosed'
  sInfClosed' := sInfClosed'
  supClosed' := fun x hx y hy ↦ by
    suffices x ⊔ y = sSup {x, y} by exact this ▸ sSupClosed' (fun z hz ↦ by aesop)
    simp [sSup_singleton]
  infClosed' := fun x hx y hy ↦ by
    suffices x ⊓ y = sInf {x, y} by exact this ▸ sInfClosed' (fun z hz ↦ by aesop)
    simp [sInf_singleton]

variable {L : CompleteSublattice α}

instance instSetLike : SetLike (CompleteSublattice α) α where
  coe L := L.carrier
  coe_injective L M h := by cases L; cases M; congr; exact SetLike.coe_injective h

instance : PartialOrder (CompleteSublattice α) := .ofSetLike (CompleteSublattice α) α

theorem top_mem : ⊤ ∈ L := by simpa using! L.sInfClosed' <| empty_subset _

theorem bot_mem : ⊥ ∈ L := by simpa using! L.sSupClosed' <| empty_subset _

instance instBot : Bot L where
  bot := ⟨⊥, bot_mem⟩

instance instTop : Top L where
  top := ⟨⊤, top_mem⟩

instance instSupSet : SupSet L where
  sSup s := ⟨sSup <| (↑) '' s, L.sSupClosed' image_val_subset⟩

instance instInfSet : InfSet L where
  sInf s := ⟨sInf <| (↑) '' s, L.sInfClosed' image_val_subset⟩

theorem sSupClosed {s : Set α} (h : s ⊆ L) : sSup s ∈ L := L.sSupClosed' h

theorem sInfClosed {s : Set α} (h : s ⊆ L) : sInf s ∈ L := L.sInfClosed' h

@[simp] theorem coe_bot : Subtype.val (⊥ : L) = ⊥ := rfl
