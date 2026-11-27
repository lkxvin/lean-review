/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad
-/
module

public import Mathlib.Logic.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Booleans

This file proves various trivial lemmas about Booleans and their
relation to decidable propositions.

## Tags
bool, boolean, Bool, De Morgan

-/

@[expose] public section

namespace Bool

section

/-!
This section contains lemmas about Booleans which were present in core Lean 3.
The remainder of this file contains lemmas about Booleans from mathlib 3.
-/

theorem true_eq_false_eq_False : ¬(true = false) := by decide

theorem false_eq_true_eq_False : ¬(false = true) := by decide

theorem eq_false_eq_not_eq_true (b : Bool) : (¬(b = true)) = (b = false) := by simp

theorem eq_true_eq_not_eq_false (b : Bool) : (¬(b = false)) = (b = true) := by simp

theorem eq_false_of_not_eq_true {b : Bool} : ¬b = true → b = false :=
  Eq.mp (eq_false_eq_not_eq_true b)

theorem eq_true_of_not_eq_false {b : Bool} : ¬b = false → b = true :=
  Eq.mp (eq_true_eq_not_eq_false b)

theorem and_eq_true_eq_eq_true_and_eq_true (a b : Bool) :
    ((a && b) = true) = (a = true ∧ b = true) := by simp

theorem or_eq_true_eq_eq_true_or_eq_true (a b : Bool) :
    ((a || b) = true) = (a = true ∨ b = true) := by simp

theorem not_eq_true_eq_eq_false (a : Bool) : (not a = true) = (a = false) := by grind

theorem and_eq_false_eq_eq_false_or_eq_false (a b : Bool) :
    ((a && b) = false) = (a = false ∨ b = false) := by grind

theorem or_eq_false_eq_eq_false_and_eq_false (a b : Bool) :
    ((a || b) = false) = (a = false ∧ b = false) := by grind

theorem not_eq_false_eq_eq_true (a : Bool) : (not a = false) = (a = true) := by grind

theorem coe_false : ↑false = False := by simp

theorem coe_true : ↑true = True := by simp
