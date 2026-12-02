import OMAStatements.S_mo_51281
open MeasureTheory
open scoped MeasureTheory
namespace OMA.Gibbs51281
lemma tilt_factor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u f : Ω → ℝ) :
    (∫ x, f x ∂μ.tilted u) =
      (∫ x, Real.exp (u x) ∂μ)⁻¹ * ∫ x, Real.exp (u x)*f x ∂μ := by
  rw [integral_tilted]
  simp only [smul_eq_mul]
  calc
    _ = ∫ x, (∫ y, Real.exp (u y) ∂μ)⁻¹ * (Real.exp (u x)*f x) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    _ = _ := integral_const_mul _ _
lemma whole : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (R : Ω → ℝ), Measurable R →
      Integrable (fun x => Real.exp (-R x)) μ →
    ∀ s : Set Ω, MeasurableSet s →
      let ν := μ.tilted (fun x => -R x)
      (ν s).toReal = ∫ x, condExp (MeasurableSpace.comap R inferInstance) μ
        (s.indicator (fun _ => (1:ℝ))) x ∂ν := by
  intro Ω mΩ μ _ R hR hW s hs
  let m : MeasurableSpace Ω := MeasurableSpace.comap R inferInstance
  let w : Ω → ℝ := fun x => Real.exp (-R x)
  let f : Ω → ℝ := s.indicator (fun _ => (1:ℝ))
  let ν : @Measure Ω mΩ := μ.tilted (fun x => -R x)
  have hm : m ≤ mΩ := measurable_iff_comap_le.mp hR
  have hRm : @Measurable Ω ℝ m inferInstance R := measurable_iff_comap_le.mpr le_rfl
  have hw : StronglyMeasurable[m] w :=
    (Real.continuous_exp.measurable.comp hRm.neg).stronglyMeasurable
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator hs
  have hprod : Integrable (w*f) μ := by
    have he : w*f = s.indicator w := by
      funext x
      by_cases hx : x ∈ s <;> simp [f,Pi.mul_apply,hx]
    rw [he]
    exact hW.indicator hs
  have hce := condExp_mul_of_stronglyMeasurable_left hw hprod hf
  have hid : (∫ x, w x*f x ∂μ) = ∫ x, w x*(condExp m μ f x) ∂μ := by
    calc
      _ = ∫ x, condExp m μ (w*f) x ∂μ := (integral_condExp hm).symm
      _ = _ := integral_congr_ae hce
  have hset : (ν s).toReal = ∫ x, f x ∂ν := by
    simp only [f,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  change (ν s).toReal = ∫ x, condExp m μ f x ∂ν
  calc
    _ = ∫ x, f x ∂ν := hset
    _ = (∫ x, w x ∂μ)⁻¹ * ∫ x, w x*f x ∂μ := @tilt_factor Ω mΩ μ (fun x => -R x) f
    _ = (∫ x, w x ∂μ)⁻¹ * ∫ x, w x*(condExp m μ f x) ∂μ := by rw [hid]
    _ = ∫ x, condExp m μ f x ∂ν := (@tilt_factor Ω mΩ μ (fun x => -R x) (condExp m μ f)).symm
end OMA.Gibbs51281

theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  exact OMA.Gibbs51281.whole
