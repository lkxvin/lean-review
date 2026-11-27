/-- The relation `≤` on a preorder is transitive. -/
@[trans]
lemma le_trans : a ≤ b → b ≤ c → a ≤ c := Preorder.le_trans _ _ _
