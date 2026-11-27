/-
Copyright (c) 2017 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stephen Morgan, Kim Morrison, Johannes Hölzl, Reid Barton
-/
module

public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Tactic.PPWithUniv
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.TryThis

/-!
# Categories

Defines a category, as a type class parametrised by the type of objects.

## Notation

Introduces notations in the `CategoryTheory` scope
* `X ⟶ Y` for the morphism spaces (type as `\hom`),
* `𝟙 X` for the identity morphism on `X` (type as `\b1`),
* `f ≫ g` for composition in the 'arrows' convention (type as `\gg`).

Users may like to add `g ⊚ f` for composition in the standard convention, using
```lean
local notation:80 g " ⊚ " f:80 => CategoryTheory.CategoryStruct.comp f g    -- type as \oo
```

-/

@[expose] public section


library_note «category theory universes»
/--
The typeclass `Category C` describes morphisms associated to objects of type `C : Type u`.

The universe levels of the objects and morphisms are independent, and will often need to be
specified explicitly, as `Category.{v} C`.

Typically any concrete example will either be a `SmallCategory`, where `v = u`,
which can be introduced as
```
universe u
variable {C : Type u} [SmallCategory C]
```
or a `LargeCategory`, where `u = v+1`, which can be introduced as
```
universe u
variable {C : Type (u+1)} [LargeCategory C]
```

In order for the library to handle these cases uniformly,
we generally work with the unconstrained `Category.{v u}`,
for which objects live in `Type u` and morphisms live in `Type v`.

Because the universe parameter `u` for the objects can be inferred from `C`
when we write `Category C`, while the universe parameter `v` for the morphisms
cannot be automatically inferred, through the category theory library
we introduce universe parameters with morphism levels listed first,
as in
```
universe v u
```
or
```
universe v₁ v₂ u₁ u₂
```
when multiple independent universes are needed.

This has the effect that we can simply write `Category.{v} C`
(that is, only specifying a single parameter) while `u` will be inferred.

Often, however, it's not even necessary to include the `.{v}`.
(Although it was in earlier versions of Lean.)
If it is omitted a "free" universe will be used.
-/

library_note «universe output parameters and typeclass caching»
/--
Many classes in Mathlib have universe parameters that do not appear in their
input parameter types. For example:
* `Category.{v} (C : Type u)` — the morphism universe `v` is not determined by `C`
* `HasLimitsOfSize.{v₁, u₁} (C : Type u) [Category.{v} C]` — the shape universes `v₁, u₁`
  are not determined by `C`
* `Small.{w} (α : Type v)` — the target universe `w` is not determined by `α`
  (but `v` is determined by `α`, so `v` *is* an output)
* `Functor.IsContinuous.{t} (F) (J) (K)` — the sheaf type universe `t` is not determined
  by `F`, `J`, `K`
* `UnivLE.{u, v}` — has no input parameters at all

By default (since https://github.com/leanprover/lean4/pull/12286), Lean treats any universe
parameter not occurring in input types as an output parameter, and erases it from typeclass
resolution cache keys. This means that queries differing only in such a universe share a
cache entry — the first result found is reused.

This is correct when the universe truly is determined by the inputs (e.g., `v` in
`Small.{w} (α : Type v)`), but incorrect when the universe is part of the *question*
(e.g., `v` in `Category.{v} C`). Cache collisions cause "stuck at solving universe constraint"
errors or silent misresolution.

The `@[univ_out_params]` attribute
(from https://github.com/leanprover/lean4/pull/12423) overrides the default:
* `@[univ_out_params]` — no universe parameters are output (all kept in cache key)
* `@[univ_out_params v]` — only `v` is output

**Rule of thumb:** if the class is typically used with explicit universe annotations
(e.g., `HasLimitsOfSize.{v₁, u₁} C`) or is marked `@[pp_with_univ]`, its "extra" universe
parameters are likely inputs, not outputs, and the class should be annotated with
`@[univ_out_params]`.
-/

universe v u

namespace CategoryTheory

/-- A preliminary structure on the way to defining a category,
containing the data, but none of the axioms. -/
@[pp_with_univ]
class CategoryStruct (obj : Type u) : Type max u (v + 1) extends Quiver.{v} obj where
  /-- The identity morphism on an object. -/
  id : ∀ X : obj, Hom X X
  /-- Composition of morphisms in a category, written `f ≫ g`. -/
  comp : ∀ {X Y Z : obj}, (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)

attribute [trans, to_dual self (reorder := X Z, 6 7)] CategoryStruct.comp
attribute [to_dual self (reorder := comp (X Z, 4 5))] CategoryStruct.mk

initialize_simps_projections CategoryStruct (-toQuiver_Hom, -Hom)

/-- Notation for the identity morphism in a category. -/
scoped notation "𝟙" => CategoryStruct.id  -- type as \b1

/-- Notation for composition of morphisms in a category. -/
scoped infixr:80 " ≫ " => CategoryStruct.comp -- type as \gg

/-- Close the main goal with `sorry` if its type contains `sorry`, and fail otherwise. -/
syntax (name := sorryIfSorry) "sorry_if_sorry" : tactic

open Lean Meta Elab.Tactic in
@[tactic sorryIfSorry, inherit_doc sorryIfSorry] meta def evalSorryIfSorry : Tactic := fun _ => do
  let goalType ← getMainTarget
  if goalType.hasSorry then
    closeMainGoal `sorry_if_sorry (← mkSorry goalType true)
  else
    throwError "The goal does not contain `sorry`"
