@[to_dual ge_iff_gt]
theorem Ne.le_iff_lt (h : a ≠ b) : a ≤ b ↔ a < b := ⟨fun h' => lt_of_le_of_ne h' h, fun h ↦ h.le⟩
