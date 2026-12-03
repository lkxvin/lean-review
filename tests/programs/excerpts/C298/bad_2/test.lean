theorem floor_exp_one_eq_two : ⌊exp 1⌋ = 2 :=
  Int.floor_eq_iff |>.2 ⟨exp_one_gt_two.le, by exact_mod_cast exp_one_lt_three⟩

theorem ceil_exp_one_eq_three : ⌈exp 1⌉ = 3 :=
  Int.ceil_eq_iff.mpr ⟨by exact_mod_cast exp_one_gt_two, exp_one_lt_three.le⟩

theorem round_exp_one_eq_three : round (exp 1) = 3 := by
  refine round_eq _ |>.trans <| Int.floor_eq_iff.mpr ⟨?_, by grind [exp_one_lt_three]⟩
  grw [← exp_one_gt_d9]
  norm_num
