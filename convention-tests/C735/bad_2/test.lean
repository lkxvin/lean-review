/-
Copyright (c) 2020 Fox Thomson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fox Thomson, Martin Dvorak, Rudy Peterson
-/
module

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Set.Lattice
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum
public import «Mathlib».Data.Set.Lattice
public import Mathlib.Data.Set.Lattice.Image

/-!
# Languages

This file contains the definition and operations on formal languages over an alphabet.
Note that "strings" are implemented as lists over the alphabet.

Union and concatenation define a [Kleene algebra](https://en.wikipedia.org/wiki/Kleene_algebra)
over the languages.

In addition to that, we define a reversal of a language and prove that it behaves well
with respect to other language operations.
