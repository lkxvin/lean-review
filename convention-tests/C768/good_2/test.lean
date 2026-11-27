/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov, Yaël Dillies
-/
module

public import Qq
public meta import Mathlib.Lean.PrettyPrinter.Delaborator
public import Mathlib.Tactic.Simps.NotationClass
public import Mathlib.Tactic.ToDual
public import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Notation classes for lattice operations

In this file we introduce typeclasses and definitions for lattice operations.

## Main definitions

* `Compl`: type class for the `ᶜ` notation
* `Top`: type class for the `⊤` notation
* `Bot`: type class for the `⊥` notation

## Notation

* `xᶜ`: complement in a lattice;
* `x ⊔ y`: supremum/join, which is notation for `max x y`;
* `x ⊓ y`: infimum/meet, which is notation for `min x y`;

We implement a delaborator that pretty prints `max x y`/`min x y` as `x ⊔ y`/`x ⊓ y`
if and only if the order on `α` does not have a `LinearOrder α` instance (where `x y : α`).

This is so that in a lattice we can use the same underlying constants `max`/`min`
as in linear orders, while using the more idiomatic notation `x ⊔ y`/`x ⊓ y`.
Lemmas about the operators `⊔` and `⊓` should use the names `sup` and `inf` respectively.

-/

@[expose] public section

/-- Set / lattice complement -/
@[notation_class]
class Compl (α : Type*) where
  /-- Set / lattice complement -/
  compl : α → α

export Compl (compl)

/-- Set / lattice complement -/
@[deprecated Compl (since := "2026-01-04")]
class HasCompl (α : Type*) where
  /-- Set / lattice complement -/
  compl : α → α

attribute [deprecated Compl.compl (since := "2026-01-04")] HasCompl.compl

@[inherit_doc]
postfix:1024 "ᶜ" => compl
