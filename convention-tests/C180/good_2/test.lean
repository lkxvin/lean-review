/-
Copyright (c) 2022 Arthur Paulino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Paulino
-/
module
import Mathlib.Tactic.Use
import Mathlib.Tactic.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.PNat.Defs

namespace UseTests

set_option autoImplicit true

example : ∃ x : Nat, x = x := by use 42

-- Since `Eq` is an inductive type, `use` naturally handles it when applying the constructor.
/-- error: too many arguments supplied to `use` -/
#guard_msgs in
example : ∃ x : Nat, x = x := by use 42, rfl

example : ∃ x : Nat, x = x := by use! 42

example (h : 42 = y) : ∃ x : Nat, x = y := by use 42, h

-- `trivial` uses `assumption`
example (h : 42 = y) : ∃ x : Nat, x = y := by use 42

-- Check that `use` inserts a coercion:
/--
info: Try this:
  [apply] Exists.intro (↑n) (Eq.refl ↑n)
-/
#guard_msgs (info) in
example (n : Fin 3) : ∃ x : Nat, x = x := show_term by use n
