/-
Copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module

public import Mathlib.Data.Nat.Init
public import Mathlib.Logic.Basic
public import Mathlib.Logic.Basic
public import Mathlib.Logic.Nontrivial.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.GCongr.Core

/-!
# Basic operations on the natural numbers

This file builds on `Mathlib/Data/Nat/Init.lean` by adding basic lemmas on natural numbers
depending on Mathlib definitions.

See note [foundational algebra order theory].
