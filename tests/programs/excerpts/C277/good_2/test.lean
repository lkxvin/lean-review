/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Logic.Nontrivial.Basic
public import Mathlib.Order.TypeTags
public import Mathlib.Data.Option.NAry
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Lift
public import Mathlib.Data.Option.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic

/-!
# `WithBot`, `WithTop`

Adding a `bot` or a `top` to an order.

## Main declarations

* `With<Top/Bot> α`: Equips `Option α` with the order on `α` plus `none` as the top/bottom element.

-/

@[expose] public section

variable {α β γ δ : Type*}

namespace WithBot

variable {a b : α}

@[to_dual]
instance nontrivial [Nonempty α] : Nontrivial (WithBot α) :=
  inferInstanceAs <| Nontrivial (Option α)

@[to_dual]
instance [IsEmpty α] : Unique (WithBot α) :=
  inferInstanceAs <| Unique (Option α)

open Function

@[to_dual]
theorem coe_injective : Injective ((↑) : α → WithBot α) :=
  Option.some_injective _

@[to_dual (attr := simp, norm_cast)]
theorem coe_inj : (a : WithBot α) = b ↔ a = b :=
  Option.some_inj

@[to_dual]
protected theorem «forall» {p : WithBot α → Prop} : (∀ x, p x) ↔ p ⊥ ∧ ∀ x : α, p x :=
  Option.forall

@[to_dual]
protected theorem «exists» {p : WithBot α → Prop} : (∃ x, p x) ↔ p ⊥ ∨ ∃ x : α, p x :=
  Option.exists

@[to_dual]
theorem none_eq_bot : (none : WithBot α) = (⊥ : WithBot α) :=
  rfl

@[to_dual]
theorem some_eq_coe (a : α) : (Option.some a : WithBot α) = (↑a : WithBot α) :=
  rfl

@[to_dual (attr := simp)]
theorem bot_ne_coe : ⊥ ≠ (a : WithBot α) :=
  nofun

@[to_dual (attr := simp)]
theorem coe_ne_bot : (a : WithBot α) ≠ ⊥ :=
  nofun

/-- Specialization of `Option.getD` to values in `WithBot α` that respects API boundaries. -/
@[to_dual
/-- Specialization of `Option.getD` to values in `WithTop α` that respects API boundaries. -/]
def unbotD (d : α) (x : WithBot α) : α :=
  recBotCoe d id x

@[to_dual (attr := simp)]
theorem unbotD_bot {α} (d : α) : unbotD d ⊥ = d :=
  rfl

@[to_dual (attr := simp)]
theorem unbotD_coe {α} (d x : α) : unbotD d x = x :=
  rfl

@[to_dual]
theorem coe_eq_coe : (a : WithBot α) = b ↔ a = b := coe_inj

@[to_dual]
theorem unbotD_eq_iff {d y : α} {x : WithBot α} : unbotD d x = y ↔ x = y ∨ x = ⊥ ∧ y = d := by
  induction x <;> simp [@eq_comm _ d]

@[to_dual (attr := simp)]
theorem unbotD_eq_self_iff {d : α} {x : WithBot α} : unbotD d x = d ↔ x = d ∨ x = ⊥ := by
  simp [unbotD_eq_iff]

@[to_dual]
theorem unbotD_eq_unbotD_iff {d : α} {x y : WithBot α} :
    unbotD d x = unbotD d y ↔ x = y ∨ x = d ∧ y = ⊥ ∨ x = ⊥ ∧ y = d := by
  induction y <;> simp [unbotD_eq_iff, or_comm]

/-- Lift a map `f : α → β` to `WithBot α → WithBot β`. Implemented using `Option.map`. -/
@[to_dual
/-- Lift a map `f : α → β` to `WithTop α → WithTop β`. Implemented using `Option.map`. -/]
def map (f : α → β) : WithBot α → WithBot β :=
  Option.map f

@[to_dual (attr := simp)]
theorem map_bot (f : α → β) : map f ⊥ = ⊥ :=
  rfl

@[to_dual (attr := simp)]
theorem map_coe (f : α → β) (a : α) : map f a = f a :=
  rfl

@[to_dual (attr := simp)]
lemma map_eq_bot_iff {f : α → β} {a : WithBot α} :
    map f a = ⊥ ↔ a = ⊥ := Option.map_eq_none_iff

@[to_dual]
theorem map_eq_some_iff {f : α → β} {y : β} {v : WithBot α} :
    WithBot.map f v = .some y ↔ ∃ x, v = .some x ∧ f x = y := Option.map_eq_some_iff

@[to_dual]
theorem some_eq_map_iff {f : α → β} {y : β} {v : WithBot α} :
    .some y = WithBot.map f v ↔ ∃ x, v = .some x ∧ f x = y := by
  cases v <;> simp [eq_comm]

@[to_dual (attr := simp)]
theorem map_id : map (id : α → α) = id :=
  Option.map_id

@[to_dual (attr := simp)]
theorem map_map (h : β → γ) (g : α → β) (a : WithBot α) : map h (map g a) = map (h ∘ g) a :=
  Option.map_map h g a

@[to_dual]
theorem comp_map (h : β → γ) (g : α → β) (x : WithBot α) : x.map (h ∘ g) = (x.map g).map h :=
  (map_map ..).symm

@[to_dual (attr := simp)]
theorem map_comp_map (f : α → β) (g : β → γ) :
    WithBot.map g ∘ WithBot.map f = WithBot.map (g ∘ f) :=
  Option.map_comp_map f g

@[to_dual]
theorem map_comm {f₁ : α → β} {f₂ : α → γ} {g₁ : β → δ} {g₂ : γ → δ}
    (h : g₁ ∘ f₁ = g₂ ∘ f₂) (a : α) :
    map g₁ (map f₁ a) = map g₂ (map f₂ a) :=
  Option.map_comm h _

@[to_dual]
theorem map_injective {f : α → β} (Hf : Injective f) : Injective (WithBot.map f) :=
  Option.map_injective Hf

/-- The image of a binary function `f : α → β → γ` as a function
`WithBot α → WithBot β → WithBot γ`.

Mathematically this should be thought of as the image of the corresponding function `α × β → γ`. -/
@[to_dual
/-- The image of a binary function `f : α → β → γ` as a function
`WithTop α → WithTop β → WithTop γ`.

Mathematically this should be thought of as the image of the corresponding function `α × β → γ`. -/]
def map₂ : (α → β → γ) → WithBot α → WithBot β → WithBot γ := Option.map₂

@[to_dual] lemma map₂_coe_coe (f : α → β → γ) (a : α) (b : β) : map₂ f a b = f a b := rfl

@[to_dual (attr := simp)]
lemma map₂_bot_left (f : α → β → γ) (b) : map₂ f ⊥ b = ⊥ := rfl
@[to_dual (attr := simp)]
lemma map₂_bot_right (f : α → β → γ) (a) : map₂ f a ⊥ = ⊥ := by cases a <;> rfl
