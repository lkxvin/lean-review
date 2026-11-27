import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option linter.style.setOption false
set_option pp.unicode.fun true

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {s : Set V} {x : V}

variable (h : LinearIndependent K (fun b => b : s → V)) in
/-- info: h : LinearIndependent K fun (b : ↑s) ↦ ↑b -/
#guard_msgs in #check h

variable (h : LinearIndependent K (Subtype.val : s → V)) in
/-- info: h : LinearIndependent K Subtype.val -/
#guard_msgs in #check h
set_option pp.explicit true in
#check LinearIndependent
