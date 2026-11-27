/-
Copyright (c) 2025 Jasper Mulder-Sohn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward van de Meent, Jasper Mulder-Sohn
-/
module

public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Preorder.Chain

/-!
# Pairwise results for chains

In this file `Pairwise` results are applied to chains of sets.
-/

public section

open Set

variable {α β : Type*} {c : Set (Set α)} {r : α → α → Prop}
variable (hc : IsChain (· ⊆ ·) c)

namespace IsChain

include hc

lemma pairwise_iUnion₂ : (⋃ s ∈ c, s).Pairwise r ↔ ∀ (s) (_ : s ∈ c), s.Pairwise r :=
  pairwise_iUnion₂_iff hc.directedOn
