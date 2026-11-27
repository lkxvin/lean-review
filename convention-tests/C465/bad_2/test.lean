/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Aaron Anderson
-/
module

public import Mathlib.Data.Finsupp.Defs

/-!
# Pointwise order on finitely supported functions

This file lifts order structures on `M` to `ι →₀ M`.
-/

@[expose] public section

assert_not_exists CompleteLattice

noncomputable section

open Finset

namespace Finsupp
variable {ι M : Type*} [Zero M]

section LE
variable [LE M] {f g : ι →₀ M}

instance instLE : LE (ι →₀ M) where le f g := ∀ i, f i ≤ g i

lemma le_def : f ≤ g ↔ ∀ i, f i ≤ g i := .rfl

@[simp, norm_cast] lemma coe_le_coe : ⇑f ≤ g ↔ f ≤ g := .rfl

/-- The order on `Finsupp`s over a partial order embeds into the order on functions -/
@[simps]
def orderEmbeddingToFun : (ι →₀ M) ↪o (ι → M) where
  toFun f := f
  inj' := DFunLike.coe_injective
  map_rel_iff' := coe_le_coe

public noncomputable section

/-- `equivFunOnFinite` as an order isomorphism. -/
def orderIsoFunOnFinite [Finite ι] : (ι →₀ M) ≃o (ι → M) where
  toEquiv := equivFunOnFinite
  map_rel_iff' := Iff.rfl
