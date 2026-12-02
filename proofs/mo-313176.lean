import OMAStatements.S_mo_313176

open MeasureTheory Set Filter Topology

namespace ODECounter

noncomputable def C : ℝ := Real.exp 2
lemma Cpos : 0 < C := Real.exp_pos _
lemma log_C : Real.log C = 2 := Real.log_exp _
noncomputable def p (t : ℝ) : ℝ := 2 * Real.log (t+C) / (t+C)
noncomputable def g (t : ℝ) : ℝ := if t ≤ 0 then 4/C-t else p t
noncomputable def f (t : ℝ) : ℝ := 4 + ∫ s in (0 : ℝ)..t, g s

lemma p_deriv (t : ℝ) (ht : 0 < t+C) : HasDerivAt p
    ((2 - 2*Real.log (t+C))/(t+C)^2) t := by
  have hh := (hasDerivAt_id t).add_const C
  have h := ((hh.log ht.ne').const_mul 2).div hh ht.ne'
  dsimp only [id_eq] at h
  exact h.congr_deriv (by field_simp [ht.ne'])

lemma p_cont : ContinuousOn p (Ici 0) := by
  intro t ht
  exact (p_deriv t (add_pos_of_nonneg_of_pos ht Cpos)).continuousAt.continuousWithinAt

lemma g_nonneg_eq (t : ℝ) (ht : 0 ≤ t) : g t = p t := by
  by_cases h : t ≤ 0
  · have he : t = 0 := by linarith
    subst t
    norm_num [g, p, log_C]
  · simp [g, h]

lemma g_cont : Continuous g := by
  unfold g
  apply continuous_if
  · intro t ht
    have he : t = 0 := by
      change t ∈ frontier (Iic (0 : ℝ)) at ht
      simpa using ht
    subst t
    norm_num [p, log_C]
  · exact (continuous_const.sub continuous_id).continuousOn
  · have hs : {x : ℝ | ¬ x ≤ 0} = Ioi (0 : ℝ) := by ext x; simp
    rw [hs, closure_Ioi]
    exact p_cont

lemma log_lower (t : ℝ) (ht : 0 ≤ t) : 2 ≤ Real.log (t+C) := by
  rw [← log_C]
  exact Real.log_le_log Cpos (by linarith)

lemma g_pos (t : ℝ) : 0 < g t := by
  by_cases ht : t ≤ 0
  · rw [g, if_pos ht]
    have h := div_pos (by norm_num : (0 : ℝ) < 4) Cpos
    linarith
  · rw [g_nonneg_eq t (le_of_lt (lt_of_not_ge ht))]
    exact div_pos (by have h := log_lower t (le_of_lt (lt_of_not_ge ht)); linarith)
      (add_pos (lt_of_not_ge ht) Cpos)

lemma p_anti : StrictAntiOn p (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) p_cont
  intro t ht
  have ht0 : 0 < t := by simpa only [interior_Ici, mem_Ioi] using ht
  rw [(p_deriv t (add_pos ht0 Cpos)).deriv]
  exact div_neg_of_neg_of_pos (by have h := log_lower t ht0.le; linarith)
    (sq_pos_of_pos (add_pos ht0 Cpos))

lemma g_anti : StrictAnti g := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · have hx : x ≤ 0 := le_trans hxy.le hy
    simp only [g, if_pos hx, if_pos hy]
    linarith
  · have hy0 : 0 < y := lt_of_not_ge hy
    by_cases hx : x ≤ 0
    · have hgy : g y < g 0 := by
        rw [g_nonneg_eq y hy0.le, g_nonneg_eq 0 (le_refl 0)]
        exact p_anti (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) hy0.le hy0
      have hgx : g 0 ≤ g x := by simp [g, hx]
      exact lt_of_lt_of_le hgy hgx
    · have hx0 : 0 < x := lt_of_not_ge hx
      rw [g_nonneg_eq x hx0.le, g_nonneg_eq y hy0.le]
      exact p_anti hx0.le hy0.le hxy

lemma f_deriv (t : ℝ) : HasDerivAt f (g t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (g_cont.intervalIntegrable 0 t)
    g_cont.aestronglyMeasurable.stronglyMeasurableAtFilter g_cont.continuousAt
  exact h.const_add (4 : ℝ)

lemma f_diff : Differentiable ℝ f := fun t => (f_deriv t).differentiableAt
lemma f_concave : StrictConcaveOn ℝ univ f := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv f_diff.continuous
  intro x y hxy
  rw [(f_deriv x).deriv, (f_deriv y).deriv]
  exact g_anti hxy

lemma f_mono : StrictMono f := strictMono_of_hasDerivAt_pos f_deriv g_pos

lemma log_square_deriv (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => (Real.log (s+C))^2) (g t) t := by
  have hpos := add_pos_of_nonneg_of_pos ht Cpos
  have h := (((hasDerivAt_id t).add_const C).log hpos.ne').pow 2
  apply h.congr_deriv
  rw [g_nonneg_eq t ht]
  dsimp [p]
  field_simp
  <;> ring

lemma f_positive (t : ℝ) (ht : 0 ≤ t) : f t = (Real.log (t+C))^2 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => log_square_deriv s (by rw [uIcc_of_le ht] at hs; exact hs.1))
    (g_cont.intervalIntegrable 0 t)
  dsimp [f]
  rw [hi]
  norm_num [log_C]

lemma shift_tendsto : Tendsto (fun t : ℝ => t+C) atTop atTop :=
  tendsto_atTop_add_const_right atTop C tendsto_id

lemma p_zero : Tendsto p atTop (𝓝 0) := by
  have hraw := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp shift_tendsto).const_mul (2 : ℝ)
  have h : Tendsto (fun t : ℝ => 2*(Real.log (t+C)/(t+C))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using hraw
  apply h.congr'
  exact Eventually.of_forall (fun t => by dsimp [p]; ring)

lemma deriv_zero : Tendsto (deriv f) atTop (𝓝 0) := by
  apply p_zero.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(f_deriv t).deriv, g_nonneg_eq t ht]

lemma times_deriv_infty : Tendsto (fun t : ℝ => t * deriv f t) atTop atTop := by
  have hr0 : Tendsto (fun t : ℝ => 1-C/(t+C)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (shift_tendsto.const_div_atTop C))
  have hr : Tendsto (fun t : ℝ => t/(t+C)) atTop (𝓝 1) := by
    apply hr0.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    field_simp [(add_pos_of_nonneg_of_pos ht Cpos).ne']
    <;> ring
  have h := (hr.pos_mul_atTop (by norm_num : (0 : ℝ) < 1)
    (Real.tendsto_log_atTop.comp shift_tendsto)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(f_deriv t).deriv, g_nonneg_eq t ht]
  dsimp [p]
  ring

lemma f_infty : Tendsto f atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp shift_tendsto)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change Real.log (t+C) ≤ f t
  rw [f_positive t ht]
  have h := log_lower t ht
  nlinarith

noncomputable def F (t : ℝ) : ℝ := Real.exp (f t)
noncomputable def H (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, F s
lemma F_cont : Continuous F := Real.continuous_exp.comp f_diff.continuous
lemma F_pos (t : ℝ) : 0 < F t := Real.exp_pos _
lemma F_mono : StrictMono F := Real.exp_strictMono.comp f_mono
lemma F_infty : Tendsto F atTop atTop := Real.tendsto_exp_atTop.comp f_infty
lemma H_deriv (t : ℝ) : HasDerivAt H (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (F_cont.intervalIntegrable 0 t)
    F_cont.aestronglyMeasurable.stronglyMeasurableAtFilter F_cont.continuousAt
lemma H_cont : Continuous H := (show Differentiable ℝ H from fun t => (H_deriv t).differentiableAt).continuous
lemma H_mono : StrictMono H := strictMono_of_hasDerivAt_pos H_deriv F_pos

lemma H_ge (t : ℝ) (ht : 0 ≤ t) : t ≤ H t := by
  have h := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t)
    (F_cont.intervalIntegrable 0 t) (fun x hx => ?_)
  · simpa [H] using h
  · exact Real.one_le_exp_iff.mpr (by rw [f_positive x hx.1]; positivity)

lemma H_infty : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using H_ge t ht

lemma inv_eventually {φ : ℝ → ℝ} (hc : Continuous φ) (hi : Tendsto φ atTop atTop) :
    ∀ᶠ s in atTop, φ (Function.invFun φ s) = s := by
  filter_upwards [eventually_ge_atTop (φ 0)] with s hs
  obtain ⟨t, ht, he⟩ := intermediate_value_Ici (a := 0) hc.continuousOn hi hs
  exact Function.invFun_eq ⟨t, he⟩

lemma f_gap (t : ℝ) (ht : 0 < t) :
    f ((11/10 : ℝ)*t) - f ((9/10 : ℝ)*t) ≤ Real.log (t+C)/2 := by
  have ha : 0 ≤ (9/10 : ℝ)*t := by positivity
  have hd : 0 < (9/10 : ℝ)*t+C := add_pos_of_nonneg_of_pos ha Cpos
  have hab : (9/10 : ℝ)*t < (11/10 : ℝ)*t := by nlinarith
  have hs := f_concave.concaveOn.slope_le_of_hasDerivAt
    (mem_univ ((9/10 : ℝ)*t)) (mem_univ ((11/10 : ℝ)*t)) hab (f_deriv ((9/10 : ℝ)*t))
  rw [slope_def_field] at hs
  have hs' := (div_le_iff₀ (sub_pos.mpr hab)).mp hs
  have hlog0 : 0 ≤ Real.log ((9/10 : ℝ)*t+C) := le_trans (by norm_num) (log_lower _ ha)
  have hlogle : Real.log ((9/10 : ℝ)*t+C) ≤ Real.log (t+C) :=
    Real.log_le_log hd (by nlinarith)
  have hp : g ((9/10 : ℝ)*t) * ((11/10 : ℝ)*t-(9/10 : ℝ)*t) ≤
      (4/9 : ℝ)*Real.log ((9/10 : ℝ)*t+C) := by
    rw [g_nonneg_eq _ ha]
    dsimp [p]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg Cpos.le hlog0]
  have hlog := log_lower t ht.le
  nlinarith

lemma F_gap (t : ℝ) (ht : 0 < t) :
    F ((11/10 : ℝ)*t) ≤ Real.sqrt (t+C) * F ((9/10 : ℝ)*t) := by
  have hh := Real.exp_le_exp.mpr (f_gap t ht)
  have hpos := add_pos ht Cpos
  have he : Real.exp (Real.log (t+C)/2) = Real.sqrt (t+C) := by
    rw [← Real.log_sqrt hpos.le, Real.exp_log (Real.sqrt_pos.mpr hpos)]
  have hm := mul_le_mul_of_nonneg_right hh (F_pos ((9/10 : ℝ)*t)).le
  calc
    F ((11/10 : ℝ)*t) = Real.exp (f ((11/10 : ℝ)*t)-f ((9/10 : ℝ)*t)) * F ((9/10 : ℝ)*t) := by
      dsimp [F]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.sqrt (t+C) * F ((9/10 : ℝ)*t) := by rwa [he] at hm

lemma H_lower (t : ℝ) (ht : 0 ≤ t) :
    (t/10)*F ((9/10 : ℝ)*t) ≤ H t := by
  have ha : 0 ≤ (9/10 : ℝ)*t := by positivity
  have hat : (9/10 : ℝ)*t ≤ t := by nlinarith
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) ha (fun x => (F_pos x).le)
  have hr := intervalIntegral.integral_mono_on hat
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => F ((9/10 : ℝ)*t)) volume ((9/10 : ℝ)*t) t)
    (F_cont.intervalIntegrable ((9/10 : ℝ)*t) t)
    (fun x hx => F_mono.monotone hx.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hr
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (F_cont.intervalIntegrable (μ := volume) 0 ((9/10 : ℝ)*t)) (F_cont.intervalIntegrable ((9/10 : ℝ)*t) t)
  change (t/10)*F ((9/10 : ℝ)*t) ≤ ∫ s in (0 : ℝ)..t, F s
  nlinarith

lemma sqrt_small (t : ℝ) (ht : 1000 ≤ t) (hCt : C ≤ t) : Real.sqrt (t+C) < t/10 := by
  have ht0 : 0 < t := by linarith
  have hs := Real.sq_sqrt (add_pos ht0 Cpos).le
  have hp := mul_nonneg ht0.le (show 0 ≤ t-1000 by linarith)
  have hn := Real.sqrt_nonneg (t+C)
  nlinarith

lemma F_below_H (t : ℝ) (ht : max 1000 C ≤ t) : F ((11/10 : ℝ)*t) < H t := by
  have ht1000 : 1000 ≤ t := le_trans (le_max_left _ _) ht
  have hCt : C ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith
  calc
    F ((11/10 : ℝ)*t) ≤ Real.sqrt (t+C) * F ((9/10 : ℝ)*t) := F_gap t ht0
    _ < (t/10)*F ((9/10 : ℝ)*t) := mul_lt_mul_of_pos_right (sqrt_small t ht1000 hCt) (F_pos _)
    _ ≤ H t := H_lower t ht0.le

lemma inverse_ratio_bad :
    ∀ᶠ t in atTop, t / Function.invFun F (H t) < (10/11 : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1000 C),
    H_infty.eventually (inv_eventually F_cont F_infty)] with t ht he
  have hb := F_below_H t ht
  have hi : (11/10 : ℝ)*t < Function.invFun F (H t) := by
    apply F_mono.lt_iff_lt.mp
    rwa [he]
  have ht0 : 0 < t := by have h := le_trans (le_max_left 1000 C) ht; linarith
  have hpos : 0 < Function.invFun F (H t) := lt_trans (by positivity) hi
  apply (div_lt_iff₀ hpos).2
  nlinarith

lemma contradiction (hmain : ∀ f H : ℝ → ℝ,
    StrictConcaveOn ℝ univ f → Differentiable ℝ f → (∀ t, 0 < deriv f t) →
    Tendsto (deriv f) atTop (𝓝 0) → Tendsto (fun t => t * deriv f t) atTop atTop →
    (∀ t, HasDerivAt H (Real.exp (f t)) t) →
    ∀ Finv Hinv : ℝ → ℝ,
      (∀ᶠ s in atTop, Real.exp (f (Finv s)) = s) → (∀ᶠ s in atTop, H (Hinv s) = s) →
      Tendsto (fun s => Hinv s / Finv s) atTop (𝓝 1)) : False := by
  have hlim := hmain f H f_concave f_diff (fun t => by rw [(f_deriv t).deriv]; exact g_pos t)
    deriv_zero times_deriv_infty H_deriv (Function.invFun F) (Function.invFun H)
    (inv_eventually F_cont F_infty) (inv_eventually H_cont H_infty)
  have hleft : ∀ t, Function.invFun H (H t) = t := Function.leftInverse_invFun H_mono.injective
  have hl : Tendsto (fun t => t / Function.invFun F (H t)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hleft] using hlim.comp H_infty
  have hgood := hl.eventually (lt_mem_nhds (by norm_num : (10/11 : ℝ) < 1))
  obtain ⟨t, ht, hb⟩ := (hgood.and inverse_ratio_bad).exists
  linarith

end ODECounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313176.main) := ODECounter.contradiction
