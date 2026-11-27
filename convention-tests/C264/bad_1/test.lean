@[to_dual lt_iff_le_and_ne']
theorem lt_iff_le_and_ne : a < b ↔ a ≤ b ∧ a ≠ b
    :=
  ⟨fun h ↦ ⟨le_of_lt h, ne_of_lt h⟩, fun ⟨h1, h2⟩ ↦ h1.lt_of_ne h2⟩
