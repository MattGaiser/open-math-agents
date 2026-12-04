import OMAStatements.S_mo_67675
import Mathlib

open OMA.S_mo_67675 MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_67675.main := by
  intro C hC
  constructor
  · rintro ⟨F, hF, hmap⟩
    refine ⟨fun i ω => F ω i, fun i => (measurable_pi_iff.mp hF) i, ?_⟩
    intro μ hμ
    letI : IsProbabilityMeasure μ := hC μ hμ
    have hm : ∀ i, μ.map (fun ω => F ω i) = fairCoin := by
      intro i
      change μ.map ((fun f : ℕ → Bool => f i) ∘ F) = fairCoin
      rw [← Measure.map_map (measurable_pi_apply i) hF, hmap μ hμ]
      exact Measure.infinitePi_map_eval (fun _ : ℕ => fairCoin) i
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (measurable_pi_iff.mp hF) i)).2 ?_, hm⟩
    simpa [cantorLebesgue, hm] using hmap μ hμ
  · rintro ⟨B, hB, h⟩
    refine ⟨fun ω i => B i ω, measurable_pi_iff.mpr hB, ?_⟩
    intro μ hμ
    obtain ⟨hi, hm⟩ := h μ hμ
    simpa [cantorLebesgue, hm] using hi.map_fun_eq_infinitePi_map hB
