import OMAStatements.S_mo_369965

open MeasureTheory
namespace D7Travel
open OMA.S_mo_369965

lemma whole : type_of% @OMA.S_mo_369965.main := by
  intro D _ Ω _ μ n X v t hv ht
  constructor
  · intro Y hY
    apply lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    unfold totalDirectDistance totalDetourDistance
    apply Finset.sum_le_sum
    intro i hi
    exact dist_triangle _ _ _
  · refine ⟨fun i ω => X (Fin.castSucc i) ω, ?_, ?_⟩
    · intro i ω
      simpa only [dist_self] using (mul_nonneg hv.le ht.le)
    · apply lintegral_congr
      intro ω
      congr 1
      simp only [totalDetourDistance,totalDirectDistance,dist_self,zero_add]

end D7Travel

theorem OMA.solution : type_of% @OMA.S_mo_369965.main := D7Travel.whole
