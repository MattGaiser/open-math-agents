import OMAStatements.S_mo_320767

open OMA.S_mo_320767
namespace D7ReLU320767

theorem whole : ∃ (W η₁ η₂ : Weight) (x : Input),
    ‖W‖ = 1 ∧ ‖x‖ = 1 ∧ ‖η₁‖ = ‖W‖ / 10 ∧ ‖η₂‖ = ‖W‖ / 10 ∧
      symmetricError W η₁ x = 1 / 10 ∧ symmetricError W η₂ x = 0 := by
  let W : Weight := ContinuousLinearMap.id ℝ Input
  let P : Weight := (0 : Input →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hW : ‖W‖ = 1 := by simp [W, ContinuousLinearMap.norm_id]
  have hP : ‖P‖ = 1 := by
    simp [P, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  refine ⟨W, (1/10 : ℝ) • W, (1/10 : ℝ) • P, (1, 0), hW, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Prod.norm_def]
  · rw [norm_smul, hW]
    norm_num
  · rw [norm_smul, hW, hP]
    norm_num
  · norm_num [symmetricError, relu, W, P, Prod.norm_def, Real.norm_eq_abs]
  · norm_num [symmetricError, relu, W, P, Prod.norm_def, Real.norm_eq_abs]

end D7ReLU320767

theorem OMA.solution : type_of% @OMA.S_mo_320767.main := D7ReLU320767.whole
