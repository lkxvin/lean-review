/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura
-/
module

public import Mathlib.Lean.Meta.Simp
public import Batteries.Logic
public import Batteries.Util.LibraryNote

public import Mathlib.Tactic.Attr.Register

/-!
# Basic logic properties

This file is one of the earliest imports in mathlib.

## Implementation notes

Theorems that require decidability hypotheses are in the namespace `Decidable`.
Classical versions are in the namespace `Classical`.
-/

@[expose] public section

open Function

section Miscellany

section CommSimproc

open Lean Meta Simp

theorem eq_comm_eq {α : Sort*} (a b : α) : (a = b) = (b = a) := by rw (transparency := .default) [@eq_comm _ a b]
