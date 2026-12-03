module

public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.PNat
public import Mathlib.Tactic.Ring.RingNF

set_option linter.style.header false

theorem ring_example (a b : ℕ) : a + b = b + a := by ring
