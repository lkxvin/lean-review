/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Nat
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Order.SuccPred.WithBot

/-!
# Successors and predecessors of naturals

In this file, we show that `ℕ` is both an archimedean `succOrder` and an archimedean `predOrder`.
-/

public section


open Function Order

namespace Nat
variable {m n : ℕ}

instance instSuccOrder : SuccOrder ℕ :=
  SuccOrder.ofSuccLeIff succ Nat.succ_le_iff

instance instSuccAddOrder : SuccAddOrder ℕ := ⟨fun _ => rfl⟩
