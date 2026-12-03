import OMAStatements.S_mo_458307

open MeasureTheory Set Filter
open scoped ENNReal Topology FourierTransform LineDeriv SchwartzMap
open OMA.S_mo_458307
namespace D7Mixed

lemma weighted_eq_ae {d : ℕ} (F G : Lp ℂ 2 (volume : Measure (Space d)))
    (m : Space d → ℝ) (hm : m.HasTemperateGrowth)
    (A : ℝ) (hA : 0 ≤ A) (hm_bound : ∀ x, |m x| ≤ A*(1+‖x‖^2))
    (h : (G : 𝓢'(Space d, ℂ)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x => (m x : ℂ)) (F : 𝓢'(Space d, ℂ))) :
    ∀ᵐ x ∂(volume : Measure (Space d)), G x = (m x : ℂ)*F x := by
  let w : Space d → ℝ := fun x => (1+‖x‖^2)^(-1:ℝ)
  have hwgr : w.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space d) (-1)
  have hmC : (fun x => (m x : ℂ)).HasTemperateGrowth := by fun_prop
  let b : Space d → ℂ := fun x => (w x : ℂ)
  have hbgr : b.HasTemperateGrowth := by fun_prop
  have hwpos (x : Space d) : 0 < w x := by
    dsimp only [w]
    rw [Real.rpow_neg_one]
    positivity
  have hbw (x : Space d) : ‖b x‖ ≤ 1 := by
    change ‖(w x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hwpos x)]
    dsimp only [w]
    rw [Real.rpow_neg_one]
    apply inv_le_one_of_one_le₀
    nlinarith [sq_nonneg ‖x‖]
  have hbc (x : Space d) : ‖(b * (fun x => (m x : ℂ))) x‖ ≤ A := by
    change ‖(w x : ℂ)*(m x : ℂ)‖ ≤ A
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hwpos x)]
    have hn : (1+‖x‖^2) ≠ 0 := by positivity
    calc
      _ ≤ w x*(A*(1+‖x‖^2)) := mul_le_mul_of_nonneg_left (hm_bound x) (hwpos x).le
      _ = A := by dsimp only [w]; rw [Real.rpow_neg_one]; field_simp
  have hb : MemLp b ∞ (volume : Measure (Space d)) :=
    memLp_top_of_bound hbgr.1.continuous.aestronglyMeasurable 1 (Eventually.of_forall hbw)
  have hc : MemLp (b*(fun x => (m x : ℂ))) ∞ (volume : Measure (Space d)) :=
    memLp_top_of_bound (hbgr.mul hmC).1.continuous.aestronglyMeasurable A (Eventually.of_forall hbc)
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ volume 2 :
      Lp ℂ 2 (volume : Measure (Space d)) →L[ℂ] 𝓢'(Space d, ℂ)) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2))
  have heq : ((hb.toLp b) • G : Lp ℂ 2 (volume : Measure (Space d))) =
      ((hc.toLp _) • F : Lp ℂ 2 (volume : Measure (Space d))) := by
    apply hinj
    change (((hb.toLp b) • G : Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ)) =
      (((hc.toLp _) • F : Lp ℂ 2 (volume : Measure (Space d))) : 𝓢'(Space d, ℂ))
    rw [Lp.toTemperedDistribution_smul_eq hbgr hb G,
      Lp.toTemperedDistribution_smul_eq (hbgr.mul hmC) hc F, h,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hmC hbgr]
    congr 1
    rw [mul_comm]
  filter_upwards [Lp.ext_iff.mp heq,
    Lp.coeFn_lpSMul (r := 2) (hb.toLp b) G,
    Lp.coeFn_lpSMul (r := 2) (hc.toLp _) F,
    hb.coeFn_toLp, hc.coeFn_toLp] with x hx hG hF hb' hc'
  have hh : b x*G x = (b x*(m x : ℂ))*F x := by
    simpa only [hG,hF,hb',hc',Pi.mul_apply,smul_eq_mul] using hx
  have hbne : b x ≠ 0 := by
    change (w x : ℂ) ≠ 0
    exact_mod_cast (hwpos x).ne'
  apply mul_left_cancel₀ hbne
  simpa only [mul_assoc] using hh

lemma fourier_second {d : ℕ} (v w : Space d) (F : 𝓢'(Space d, ℂ)) :
    𝓕 (∂_{v} (∂_{w} F)) = TemperedDistribution.smulLeftCLM ℂ
      (fun x => ((-(2*Real.pi)^2*(inner ℝ x v * inner ℝ x w) : ℝ) : ℂ)) (𝓕 F) := by
  let V : Space d → ℂ := fun x => (inner ℝ x v : ℂ)
  let W : Space d → ℂ := fun x => (inner ℝ x w : ℂ)
  let C : ℂ := 2*Real.pi*Complex.I
  have hV : V.HasTemperateGrowth := by fun_prop
  have hW : W.HasTemperateGrowth := by fun_prop
  have hcoef : C*C = ((-(2*Real.pi)^2 : ℝ) : ℂ) := by
    dsimp only [C]
    rw [← pow_two, mul_pow, Complex.I_sq]
    push_cast
    ring
  have he : (fun x => ((-(2*Real.pi)^2*(inner ℝ x v * inner ℝ x w) : ℝ) : ℂ)) =
      (C*C) • (W*V) := by
    funext x
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, hcoef]
    dsimp only [V,W]
    push_cast
    ring
  rw [he, TemperedDistribution.smulLeftCLM_smul (hW.mul hV)]
  simp only [ContinuousLinearMap.smul_apply]
  rw [TemperedDistribution.fourier_lineDerivOp_eq,
    TemperedDistribution.fourier_lineDerivOp_eq]
  change C • (TemperedDistribution.smulLeftCLM ℂ V
    (C • TemperedDistribution.smulLeftCLM ℂ W (𝓕 F))) = _
  rw [map_smul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hW hV, smul_smul]

noncomputable def symbol (d : ℕ) (x : Space d) : ℝ :=
  ∑ i : Fin d, -(2*Real.pi)^2*(inner ℝ x (xDirection i) * inner ℝ x (yDirection i))

lemma symbol_growth (d : ℕ) : (symbol d).HasTemperateGrowth := by
  unfold symbol
  fun_prop

noncomputable def amplitude (d : ℕ) : ℝ :=
  ∑ i : Fin d, (2*Real.pi)^2*‖xDirection i‖*‖yDirection i‖

lemma symbol_bound (d : ℕ) (x : Space d) : |symbol d x| ≤ amplitude d*(1+‖x‖^2) := by
  have hA : 0 ≤ amplitude d := by unfold amplitude; positivity
  calc
    _ ≤ ∑ i : Fin d, |-(2*Real.pi)^2*(inner ℝ x (xDirection i) * inner ℝ x (yDirection i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ((2*Real.pi)^2*‖xDirection i‖*‖yDirection i‖)*‖x‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := mul_le_mul (abs_real_inner_le_norm x (xDirection i))
        (abs_real_inner_le_norm x (yDirection i)) (abs_nonneg _) (by positivity)
      have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (2*Real.pi))
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*Real.pi)),abs_mul]
      convert! hh using 1 <;> ring
    _ = amplitude d*‖x‖^2 := by unfold amplitude; rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith

lemma fourier_mixed {d : ℕ} (F : 𝓢'(Space d, ℂ)) :
    𝓕 (mixed F) = TemperedDistribution.smulLeftCLM ℂ
      (fun x => (symbol d x : ℂ)) (𝓕 F) := by
  have he : (fun x => (symbol d x : ℂ)) =
      fun x => ∑ i : Fin d,
        ((-(2*Real.pi)^2*(inner ℝ x (xDirection i)*inner ℝ x (yDirection i)) : ℝ) : ℂ) := by
    funext x
    simp only [symbol, Complex.ofReal_sum]
  rw [he, TemperedDistribution.smulLeftCLM_sum (fun i hi => by fun_prop)]
  simp only [ContinuousLinearMap.sum_apply]
  unfold mixed
  rw [FourierTransform.fourier_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact fourier_second _ _ F

lemma inner_symmetric {d : ℕ} (F G : Lp ℂ 2 (volume : Measure (Space d)))
    (m : Space d → ℝ) (h : ∀ᵐ x ∂(volume : Measure (Space d)), G x = (m x : ℂ)*F x) :
    inner ℂ F G = inner ℂ G F := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma whole : type_of% @OMA.S_mo_458307.main := by
  intro d hd f g h
  let F : Lp ℂ 2 (volume : Measure (Space d)) := 𝓕 f
  let G : Lp ℂ 2 (volume : Measure (Space d)) := 𝓕 g
  have hg : (G : 𝓢'(Space d, ℂ)) = TemperedDistribution.smulLeftCLM ℂ
      (fun x => (symbol d x : ℂ)) (F : 𝓢'(Space d, ℂ)) := by
    calc
      _ = 𝓕 (g : 𝓢'(Space d, ℂ)) := (Lp.fourier_toTemperedDistribution_eq g).symm
      _ = 𝓕 (mixed (f : 𝓢'(Space d, ℂ))) := by rw [h]
      _ = _ := by rw [fourier_mixed, Lp.fourier_toTemperedDistribution_eq f]
  have hae := weighted_eq_ae F G (symbol d) (symbol_growth d) (amplitude d)
    (by unfold amplitude; positivity) (symbol_bound d) hg
  have hi := inner_symmetric F G (symbol d) hae
  have hi' : inner ℂ f g = inner ℂ g f := by
    simpa only [F,G,Lp.inner_fourier_eq] using hi
  simpa only [L2.inner_def, RCLike.inner_apply, starRingEnd_apply, mul_comm] using hi'

end D7Mixed

theorem OMA.solution : type_of% @OMA.S_mo_458307.main := D7Mixed.whole
