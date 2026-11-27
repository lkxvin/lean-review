theorem dcomp_apply : dcomp @f g i = f (g i) := rfl

@[simp] theorem dcomp_eq_comp {α β γ} (f : β → γ) (g : α → β) : id (f ∘' g) = f ∘ g := rfl
