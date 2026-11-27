lemma pow_left_injective (hn : n ≠ 0) : Injective (fun a : ℕ ↦ a ^ n) := by
  simp? [Injective, le_antisymm_iff, Nat.pow_le_pow_iff_left hn]
