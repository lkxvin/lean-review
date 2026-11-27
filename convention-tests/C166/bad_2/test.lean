/-
Copyright (c) 2014 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Jeremy Avigad
-/
module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Ring.Canonical

/-!
# Distance function on ℕ

This file defines a simple distance function on naturals from truncated subtraction.
-/

@[expose] public section


namespace Nat

/-- Distance (absolute value of difference) between natural numbers. -/
def dist (n m : ℕ) :=
  n - m + (m - n)

theorem dist_comm (n m : ℕ) : dist n m = dist m n := by simp [dist, add_comm]

@[simp]
theorem dist_self (n : ℕ) : dist n n = 0 := by simp [dist, tsub_self]

theorem eq_of_dist_eq_zero {n m : ℕ} (h : dist n m = 0) : n = m := by unfold Nat.dist at h; lia

theorem dist_eq_zero {n m : ℕ} (h : n = m) : dist n m = 0 := by rw [← h]; unfold Nat.dist; lia
