import OMAStatements.S_mo_103199

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_103199

lemma box_mass (a b : ℝ) (hab : a < b) :
    (∫ _ in Ioo a b, (1 : ℝ) / (b-a)) = 1 := by
  rw [setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, (sub_pos.mpr hab).le, smul_eq_mul, (sub_pos.mpr hab).ne']

noncomputable def boxDensity (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : Density := by
  classical
  let f : ℝ → ℝ := (Ioo a b).indicator (fun _ => 1 / (b-a))
  have hInt : Integrable f volume := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (by simp [Real.volume_Ioo])
  refine ⟨f, hInt.integrableOn, ?_, ?_⟩
  · filter_upwards [] with x
    by_cases hx : x ∈ Ioo a b
    · simpa only [f, indicator_of_mem hx] using (one_div_nonneg.mpr (sub_nonneg.mpr hab.le))
    · simp [f, hx]
  · change (∫ x in Ioi (0 : ℝ), (Ioo a b).indicator (fun _ => 1 / (b-a)) x) = 1
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (show Ioo a b ⊆ Ioi (0 : ℝ) from fun x hx => lt_of_le_of_lt ha hx.1)]
    exact box_mass a b hab

theorem whole : ∀ τ : ℝ, 0 < τ →
    (∃ tail : Density → Lp ℝ 1 (volume.restrict (Ioi τ)),
      (∀ f, (tail f : ℝ → ℝ) =ᵐ[volume.restrict (Ioi τ)] f.val) ∧
      (∀ f g, dist (tail f) (tail g) = partialVariation τ f g)) ∧
    ∃ f g : Density, ¬ (f.val =ᵐ[volume.restrict (Ioi (0 : ℝ))] g.val) ∧
      partialVariation τ f g = 0 := by
  intro τ hτ
  constructor
  · have hint (f : Density) : Integrable f.val (volume.restrict (Ioi τ)) :=
      f.property.1.mono_set (Ioi_subset_Ioi hτ.le)
    let tail (f : Density) : Lp ℝ 1 (volume.restrict (Ioi τ)) := (hint f).toL1 f.val
    refine ⟨tail, fun f => (hint f).coeFn_toL1, ?_⟩
    intro f g
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(hint f).coeFn_toL1, (hint g).coeFn_toL1] with x hf hg
    change |((hint f).toL1 f.val : ℝ → ℝ) x - ((hint g).toL1 g.val : ℝ → ℝ) x| = |f.val x - g.val x|
    rw [hf, hg]
  · let a : ℝ := τ/2
    have ha : 0 < a := by dsimp [a]; linarith
    have hat : a < τ := by dsimp [a]; linarith
    let f : Density := boxDensity 0 a (le_refl 0) ha
    let g : Density := boxDensity a τ ha.le hat
    refine ⟨f, g, ?_, ?_⟩
    · intro h
      have h' : f.val =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] g.val :=
        ae_restrict_of_ae_restrict_of_subset (fun x hx => hx.1) h
      have he := integral_congr_ae h'
      have hf : (∫ x in Ioo (0 : ℝ) a, f.val x) = 1 := by
        change (∫ x in Ioo (0 : ℝ) a, (Ioo (0 : ℝ) a).indicator (fun _ => 1/(a-0)) x) = 1
        rw [setIntegral_indicator measurableSet_Ioo, inter_self]
        exact box_mass 0 a ha
      have hg : (∫ x in Ioo (0 : ℝ) a, g.val x) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        change (Ioo a τ).indicator (fun _ : ℝ => 1/(τ-a)) x = 0
        apply indicator_of_notMem
        intro hxg
        linarith [hx.2, hxg.1]
      linarith
    · unfold partialVariation
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      change τ < x at hx
      have hxf : x ∉ Ioo (0 : ℝ) a := by intro h; linarith [h.2]
      have hxg : x ∉ Ioo a τ := by intro h; linarith [h.2]
      change |(Ioo (0 : ℝ) a).indicator (fun _ : ℝ => 1/(a-0)) x -
        (Ioo a τ).indicator (fun _ : ℝ => 1/(τ-a)) x| = 0
      simp [hxf, hxg]

end OMA.S_mo_103199

theorem OMA.solution : type_of% @OMA.S_mo_103199.main := OMA.S_mo_103199.whole
