@[to_additive]
theorem mul_left_comm (a b c : G) : a * (b * c) = b * (a * c) := by
  erw [← mul_assoc, mul_comm a, mul_assoc]
