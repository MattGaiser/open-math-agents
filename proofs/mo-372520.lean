import OMAStatements.S_mo_372520
open Set MeasureTheory Filter Topology
namespace D7Delay372520

abbrev J := Set.Icc (0 : ℝ) 1
abbrev Sol (φ : J → J) (y : J → ℝ) : Prop :=
  ∀ t : J, HasDerivWithinAt (Set.IccExtend zero_le_one y) (y (φ t)) (Set.Icc 0 1) t

noncomputable def mid : J := ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def ext (φ : J → J) (g : C(J, ℝ)) : ℝ → ℝ :=
  Set.IccExtend zero_le_one (fun t => g (φ t))

lemma ext_cont {φ : J → J} (hφ : Continuous φ) (g : C(J, ℝ)) : Continuous (ext φ g) :=
  (g.continuous.comp hφ).Icc_extend'

noncomputable def op (φ : J → J) (hφ : Continuous φ) (a : ℝ) (g : C(J, ℝ)) : C(J, ℝ) where
  toFun t := a + ∫ x in (1 / 2 : ℝ)..(t : ℝ), ext φ g x
  continuous_toFun := by
    have hi : Continuous (fun t : ℝ => ∫ x in (1 / 2 : ℝ)..t, ext φ g x) :=
      (intervalIntegral.differentiable_integral_of_continuous (ext_cont hφ g)).continuous
    exact (continuous_const.add hi).comp continuous_subtype_val

lemma op_mid (φ : J → J) (hφ : Continuous φ) (a : ℝ) (g : C(J, ℝ)) :
    op φ hφ a g mid = a := by simp [op, mid]

lemma op_bound (φ : J → J) (hφ : Continuous φ) (a : ℝ) (f g : C(J, ℝ)) :
    ‖op φ hφ a f - op φ hφ a g‖ ≤ (1 / 2 : ℝ) * ‖f - g‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖f - g‖)).2
  intro t
  change ‖(a + ∫ x in (1 / 2 : ℝ)..(t : ℝ), ext φ f x) -
    (a + ∫ x in (1 / 2 : ℝ)..(t : ℝ), ext φ g x)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((ext_cont hφ f).intervalIntegrable _ _) ((ext_cont hφ g).intervalIntegrable _ _)]
  have hi : ‖∫ x in (1 / 2 : ℝ)..(t : ℝ), ext φ f x - ext φ g x‖ ≤
      ‖f - g‖ * |(t : ℝ) - 1 / 2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    change ‖(f - g) (φ (Set.projIcc (0 : ℝ) 1 zero_le_one x))‖ ≤ ‖f - g‖
    exact (f - g).norm_coe_le_norm _
  have ht : |(t : ℝ) - 1 / 2| ≤ (1 / 2 : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [t.property.1, t.property.2]
  nlinarith [norm_nonneg (f - g)]

lemma op_contract (φ : J → J) (hφ : Continuous φ) (a : ℝ) :
    ContractingWith (1 / 2 : NNReal) (op φ hφ a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    op_bound φ hφ a f g

lemma exists_cont_sol (φ : J → J) (hφ : Continuous φ) (a : ℝ) :
    ∃ g : C(J, ℝ), Sol φ g ∧ g mid = a := by
  let hc := op_contract φ hφ a
  let g := ContractingWith.fixedPoint (op φ hφ a) hc
  have hg : op φ hφ a g = g := hc.fixedPoint_isFixedPt
  have hgeq (t : J) : g t = a + ∫ x in (1 / 2 : ℝ)..(t : ℝ), ext φ g x := by
    exact (congrArg (fun u : C(J, ℝ) => u t) hg).symm
  refine ⟨g, ?_, ?_⟩
  · intro t
    have hext := ext_cont hφ g
    have hd : HasDerivAt (fun u : ℝ => a + ∫ x in (1 / 2 : ℝ)..u, ext φ g x)
        (ext φ g t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hext.intervalIntegrable _ _)
        hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt).const_add a
    have hval : ext φ g t = g (φ t) := by exact Set.IccExtend_val zero_le_one (fun u => g (φ u)) t
    rw [hval] at hd
    apply hd.hasDerivWithinAt.congr_of_mem
    · intro x hx
      rw [Set.IccExtend_of_mem zero_le_one (g : J → ℝ) hx]
      exact hgeq ⟨x, hx⟩
    · exact t.property
  · rw [← hg]
    exact op_mid φ hφ a g


lemma sol_cont (φ : J → J) (y : J → ℝ) (hy : Sol φ y) : Continuous y := by
  have hc : ContinuousOn (Set.IccExtend zero_le_one y) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    exact (hy ⟨x, hx⟩).continuousWithinAt
  have hc' : Continuous (fun t : J => Set.IccExtend zero_le_one y (t : ℝ)) :=
    (continuousOn_iff_continuous_domRestrict).mp hc
  exact hc'.congr (fun t => Set.IccExtend_val zero_le_one y t)

lemma sol_zero (φ : J → J) (y : J → ℝ) (hy : Sol φ y) (hz : y mid = 0) : y = 0 := by
  let Y : C(J, ℝ) := ⟨y, sol_cont φ y hy⟩
  let d : ℝ → ℝ := Set.IccExtend zero_le_one (fun t => y (φ t))
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Set.IccExtend zero_le_one y) (d x) (Set.Icc 0 1) x := by
    intro x hx
    dsimp only [d]
    rw [Set.IccExtend_of_mem zero_le_one (fun t => y (φ t)) hx]
    exact hy ⟨x, hx⟩
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖d x‖ ≤ ‖Y‖ := by
    intro x hx
    dsimp only [d]
    rw [Set.IccExtend_of_mem zero_le_one (fun t => y (φ t)) hx]
    exact Y.norm_coe_le_norm (φ ⟨x, hx⟩)
  have hb (t : J) : ‖Y t‖ ≤ ‖Y‖ / 2 := by
    have hk := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
      (convex_Icc (0 : ℝ) 1) mid.property t.property
    have hk' : ‖y t‖ ≤ ‖Y‖ * ‖(t : ℝ) - (mid : ℝ)‖ := by
      simpa only [Set.IccExtend_val, hz, sub_zero] using hk
    have ht : ‖(t : ℝ) - (mid : ℝ)‖ ≤ (1 / 2 : ℝ) := by
      rw [Real.norm_eq_abs]
      dsimp [mid]
      apply abs_le.mpr
      constructor <;> linarith [t.property.1, t.property.2]
    change ‖y t‖ ≤ ‖Y‖ / 2
    nlinarith [norm_nonneg Y]
  have hM : ‖Y‖ ≤ ‖Y‖ / 2 := (ContinuousMap.norm_le Y (by positivity)).2 hb
  have hMzero : ‖Y‖ = 0 := by nlinarith [norm_nonneg Y]
  have hY : Y = 0 := norm_eq_zero.mp hMzero
  funext t
  have he := congrArg (fun f : C(J, ℝ) => f t) hY
  simpa [Y] using he

lemma proportional (φ : J → J) (y g : J → ℝ) (hy : Sol φ y) (hg : Sol φ g)
    (hgmid : g mid = 1) : y = y mid • g := by
  have hs : Sol φ (fun t => y t - y mid * g t) := by
    intro t
    change HasDerivWithinAt
      (fun x => Set.IccExtend zero_le_one y x - y mid * Set.IccExtend zero_le_one g x)
      (y (φ t) - y mid * g (φ t)) (Set.Icc 0 1) t
    exact (hy t).sub ((hg t).const_mul (y mid))
  have h0 : (fun t => y t - y mid * g t) mid = 0 := by simp [hgmid]
  have he := sol_zero φ _ hs h0
  funext t
  have hp := congrFun he t
  change y t = y mid * g t
  dsimp at hp
  linarith

theorem whole (φ : J → J) (hφ : Continuous φ) :
    Module.finrank ℝ (Submodule.span ℝ {y : J → ℝ | Sol φ y}) = 1 := by
  obtain ⟨g, hg, hgmid⟩ := exists_cont_sol φ hφ 1
  have hg0 : (g : J → ℝ) ≠ 0 := by
    intro he
    have hz := congrFun he mid
    change g mid = 0 at hz
    linarith
  have hspan : Submodule.span ℝ {y : J → ℝ | Sol φ y} =
      Submodule.span ℝ {(g : J → ℝ)} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro y hy
      apply Submodule.mem_span_singleton.mpr
      exact ⟨y mid, (proportional φ y g hy hg hgmid).symm⟩
    · apply Submodule.span_mono
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hg
  rw [hspan]
  exact finrank_span_singleton (K := ℝ) hg0

end D7Delay372520

theorem OMA.solution : type_of% @OMA.S_mo_372520.main := D7Delay372520.whole
