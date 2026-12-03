import OMAStatements.S_mo_187703

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open OMA.S_mo_187703

namespace D7Empirical

noncomputable def normal : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure normal := by dsimp [normal]; infer_instance

lemma normal_smooth : SmoothLaw normal := by
  refine ⟨gaussianPDFReal 0 1, ?_, gaussianPDFReal_nonneg 0 1, ?_⟩
  · unfold gaussianPDFReal
    fun_prop
  · exact gaussianReal_of_var_ne_zero 0 (by norm_num)

lemma normal_half : (normal (Iic 0)).toReal = 1 / 2 := by
  letI : NullSingletonClass normal := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  have hp : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
  have hs := congrArg (fun ν : Measure ℝ => ν (Iic 0)) (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [Measure.map_apply measurable_neg measurableSet_Iic, hp] at hs
  have hs' : normal (Ici 0) = normal (Iic 0) := by simpa only [normal, neg_zero] using hs
  have hEq : normal.real (Iic 0) = normal.real (Ioi 0) := by
    calc
      normal.real (Iic 0) = normal.real (Ici 0) := congrArg ENNReal.toReal hs'.symm
      _ = normal.real (Ioi 0) := measureReal_congr Ioi_ae_eq_Ici.symm
  have h := probReal_add_probReal_compl (μ := normal) (s := Iic (0 : ℝ)) measurableSet_Iic
  simp only [compl_Iic] at h
  rw [← hEq] at h
  change normal.real (Iic 0) = _
  linarith

noncomputable def tent : BoundedContinuousFunction ℝ ℝ where
  toFun x := max 0 (1 - 4 * |x|)
  continuous_toFun := continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))
  map_bounded' := ⟨1, by
    intro x y
    have hx0 : 0 ≤ max 0 (1 - 4 * |x|) := le_max_left _ _
    have hy0 : 0 ≤ max 0 (1 - 4 * |y|) := le_max_left _ _
    have hx1 : max 0 (1 - 4 * |x|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg x])
    have hy1 : max 0 (1 - 4 * |y|) ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg y])
    change |max 0 (1 - 4 * |x|) - max 0 (1 - 4 * |y|)| ≤ 1
    rw [abs_le]
    constructor <;> linarith⟩

@[simp] lemma tent_zero : tent 0 = 1 := by norm_num [tent]

lemma tent_of_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : tent x = 0 := by
  change max 0 (1 - 4 * |x|) = 0
  apply max_eq_left
  linarith

lemma odd_gap (k m : ℕ) : 1 / 2 ≤ |(m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) / 2| := by
  have hz : (1 : ℤ) ≤ |2 * (m : ℤ) - (2 * (k : ℤ) + 1)| := Int.one_le_abs (by omega)
  have hr : (1 : ℝ) ≤ |2 * (m : ℝ) - (2 * (k : ℝ) + 1)| := by exact_mod_cast hz
  have heq : 2 * (m : ℝ) - (2 * (k : ℝ) + 1) = 2 * ((m : ℝ) - (2 * (k : ℝ) + 1) / 2) := by ring
  rw [heq, abs_mul] at hr
  norm_num at hr
  push_cast
  linarith

lemma empirical_odd (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    tent (empirical (2 * k + 1) (1 / 2) 0 normal x) = 0 := by
  classical
  let m := (Finset.univ.filter fun i => x i ≤ 0).card
  have hc : (∑ i, if x i ≤ 0 then (1 : ℝ) else 0) = (m : ℝ) := by
    simp [m, Finset.sum_boole]
  have hn : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : empirical (2 * k + 1) (1 / 2) 0 normal x =
      (m : ℝ) - ((2 * k + 1 : ℕ) : ℝ) / 2 := by
    unfold empirical
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    simp only [zero_mul, normal_half]
    rw [hc]
    field_simp
    <;> ring
  rw [heq]
  exact tent_of_abs (odd_gap k m)


lemma empirical_measurable (n : ℕ) (α t : ℝ) (μ : Measure ℝ) :
    Measurable (empirical n α t μ) := by
  unfold empirical
  have hs : Measurable (fun x : Fin n → ℝ =>
      ∑ i, if x i ≤ t * (n : ℝ) ^ (-α) then (1 : ℝ) else 0) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact (hs.div_const _ |>.sub measurable_const).const_mul _

lemma integral_odd_zero (k : ℕ) :
    (∫ y, tent y ∂(empiricalLaw normal (2 * k + 1) (1 / 2) 0 : Measure ℝ)) = 0 := by
  change (∫ y, tent y ∂(Measure.pi (fun _ : Fin (2 * k + 1) => normal)).map
    (empirical (2 * k + 1) (1 / 2) 0 normal)) = 0
  rw [integral_map_of_stronglyMeasurable (empirical_measurable _ _ _ _)
    tent.continuous.stronglyMeasurable]
  simp only [empirical_odd, integral_zero]

theorem whole : ¬ (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], SmoothLaw μ →
    ∀ α : ℝ, 0 < α → ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n : ℕ => empiricalLaw μ n α t) atTop (𝓝 (brownianMarginal t))) := by
  intro h
  have hLaw := h normal normal_smooth (1 / 2) (by norm_num) 0 le_rfl
  have hT : Tendsto (fun n : ℕ => ∫ y, tent y ∂(empiricalLaw normal n (1 / 2) 0 : Measure ℝ))
      atTop (𝓝 (1 : ℝ)) := by
    simpa [brownianMarginal] using
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw tent
  have hEv := hT.eventually (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  have hBad := hN (2 * N + 1) (by omega)
  rw [integral_odd_zero] at hBad
  norm_num at hBad

end D7Empirical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187703.main) := D7Empirical.whole
