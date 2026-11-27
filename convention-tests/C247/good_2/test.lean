/-
Copyright (c) 2021 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Init
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.BitVec


/-!
# Adds Mathlib specific instances to the `UIntX` data types.

The `CommRing` instances (and the `NatCast` and `IntCast` instances from which they is built) are
scoped in the `UIntX.CommRing` namespace, rather than available globally. As a result, the `ring`
tactic will not work on `UIntX` types without `open scoped UIntX.Ring`.

This is because the presence of these casting operations contradicts assumptions made by the
expression tree elaborator, namely that coercions do not form a cycle.

The UInt
version also interferes more with software-verification use-cases, which is reason to be more
cautious here.
-/

@[expose] public section

set_option linter.style.emptyLine false in
-- these theorems are fragile, so do them first
set_option hygiene false in
run_cmd
  for typeName' in [`UInt8, `UInt16, `UInt32, `UInt64, `USize] do
  let typeName := Lean.mkIdent typeName'
  Lean.Elab.Command.elabCommand (← `(
    namespace $typeName

      open $typeName (toBitVec_mul) in
      protected theorem toBitVec_nsmul (n : ℕ) (a : $typeName) :
          (n • a).toBitVec = n • a.toBitVec := by
        rw [Lean.Grind.Semiring.nsmul_eq_natCast_mul, toBitVec_mul,
          nsmul_eq_mul, BitVec.natCast_eq_ofNat]
        rfl

      attribute [local instance] natCast intCast

      @[simp, int_toBitVec]
      protected theorem toBitVec_natCast (n : ℕ) :
          (n : $typeName).toBitVec = n := rfl

      open $typeName (toBitVec_neg) in
      @[simp, int_toBitVec]
      protected theorem toBitVec_intCast (z : ℤ) :
          (z : $typeName).toBitVec = z := by
        obtain ⟨z, rfl | rfl⟩ := z.eq_nat_or_neg
        · erw [intCast_ofNat]; rfl
        · rw [intCast_neg, toBitVec_neg]
          erw [intCast_ofNat]
          simp

      open $typeName (toBitVec_mul toBitVec_intCast) in
      @[simp, int_toBitVec]
      protected theorem toBitVec_zsmul (z : ℤ) (a : $typeName) :
          (z • a).toBitVec = z • a.toBitVec := by
        change (z * a).toBitVec = BitVec.ofInt _ z * a.toBitVec
        rw [toBitVec_mul]
        congr 1
        rw [toBitVec_intCast]
        rfl

    end $typeName
  ))
