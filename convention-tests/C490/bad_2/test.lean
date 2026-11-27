/-
Copyright (c) 2023 Adam Topaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Topaz
-/
module

public meta import Mathlib.Lean.Expr.Basic
public import Mathlib.Logic.Equiv.Defs
public meta import Mathlib.Tactic.Simps.Basic

/-!
# Associativity of products

This file constructs a term elaborator for "obvious" equivalences between iterated products.
For example,
```lean
(prod_assoc% : (α × β) × (γ × δ) ≃ α × (β × γ) × δ)
```
gives the "obvious" equivalence between `(α × β) × (γ × δ)` and `α × (β × γ) × δ`.
-/

public meta section

namespace Lean.Expr

open Lean Meta

/-- A helper type to keep track of universe levels and types in iterated products. -/
inductive ProdTree where
  | type (tp : Expr) (l : Level)
  | prod (fst snd : ProdTree) (lfst lsnd : Level)
deriving Repr

/-- The iterated product corresponding to a `ProdTree`. -/
def ProdTree.getType : ProdTree → Expr
  | type tp _ => tp
  | prod fst snd u v => mkAppN (.const ``Prod [u,v]) #[fst.getType, snd.getType]

/-- The number of types appearing in an iterated product encoded as a `ProdTree`. -/
def ProdTree.size : ProdTree → Nat
  | type _ _ => 1
  | prod fst snd _ _ => fst.size + snd.size

/-- Creates the cache below. -/
def mkProdTreeSizeCache : IO (IO.Ref (Array Nat)) := IO.mkRef #[]

@[init mkProdTreeSizeCache] opaque prodTreeSizeCache : IO.Ref (Array Nat)

/-- The components of an iterated product, presented as a `ProdTree`. -/
def ProdTree.components : ProdTree → List Expr
  | type tp _ => [tp]
  | prod fst snd _ _ => fst.components ++ snd.components
