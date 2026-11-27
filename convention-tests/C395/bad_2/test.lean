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

/-- Distance (absolute value of difference) between natural numbers.
It satisfies the triangle inequality `dist.triangle_inequality`. -/
def dist (n m : ℕ) :=
  n - m + (m - n)
