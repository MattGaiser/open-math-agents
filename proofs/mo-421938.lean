import OMAStatements.S_mo_421938

namespace D7Heat

lemma whole : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  constructor
  · simp only [zero_sub,zero_add,neg_sq,sub_self,zero_div]
  · apply div_pos
    · apply sub_pos.mpr
      apply Real.exp_lt_exp.mpr
      apply (div_lt_div_iff_of_pos_right (show 0 < 4*t by positivity)).mpr
      nlinarith [mul_pos hx hy]
    · apply Real.sqrt_pos.mpr
      positivity

end D7Heat

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := D7Heat.whole
