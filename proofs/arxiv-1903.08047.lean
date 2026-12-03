import OMAStatements.S_arxiv_1903_08047

/-!
An explicit counterexample to the whole bounded-support median-regression claim.
Canonical statement: @marcusbuffett, PR #133951.
Source: Fernando Lopez-Blazquez, Nan-Cheng Su and Jacek Wesolowski,
Order statistics from overlapping samples: bivariate densities and regression
properties, Statistics 53(5) (2019), 1052-1081,
DOI 10.1080/02331888.2019.1599378 (refereed); arXiv:1903.08047v1, Section 4.

Parameter densities 3(1-u^2)/4 and 5(1-u^4)/8 are distinct. A common strictly
increasing coordinate is constructed using an exponential of an integral of
a regular rational function. Explicit weighted-moment primitives give equal
median regressions, but the CDFs at parameter 1/2 differ by 9/256.
Every derivative, positivity, normalization and integral identity is proved below.
The construction and all proof code are newly derived. No numerical approximation
or external proof of this target is used. This concerns this exact median case,
not a classification of all identifiability questions in the source paper.
-/
namespace MedianOwn
open Set MeasureTheory Polynomial
open scoped Interval

noncomputable def d1 (z : ℝ) : ℝ := z - 3
noncomputable def d2 (z : ℝ) : ℝ := z ^ 2 - 5
noncomputable def d3 (z : ℝ) : ℝ := z ^ 3 - 5*z^2 - 8*z + 22
noncomputable def den (z : ℝ) : ℝ := d1 z * d2 z * d3 z
noncomputable def pa (z : ℝ) : ℝ := z^6-8*z^5+2*z^4+80*z^3-119*z^2-136*z+340
noncomputable def pb (z : ℝ) : ℝ := 3*z^6+60*z^5-230*z^4+380*z^3-1785*z^2+5032*z+3740
noncomputable def ph (z : ℝ) : ℝ := -z^5+8*z^4-2*z^3-116*z^2+11*z+500
noncomputable def qt (z : ℝ) : ℝ := 16+7*z-2*z^2-z^3
noncomputable def g (z : ℝ) : ℝ := ph z / (2 * den z)
noncomputable def ee (x : ℝ) : ℝ := Real.exp (∫ z in (1 : ℝ)..x^2, g z)
noncomputable def cc (x : ℝ) : ℝ := x * pa (x^2) / (2 * den (x^2)) * ee x
noncomputable def jj (x : ℝ) : ℝ := x * ee x
noncomputable def up (x : ℝ) : ℝ := -(1-x^2)^2*(4-x^2)*ee x / (4*(3-x^2))
noncomputable def uq (x : ℝ) : ℝ := -(1-x^2)^2*qt (x^2)*ee x / (8*(5-x^4))
noncomputable def pw (x : ℝ) : ℝ := 3/2*(1-x^2)
noncomputable def qw (x : ℝ) : ℝ := 5/4*(1-x^4)
noncomputable def pf (x : ℝ) : ℝ := 1/2+(3/4)*x-x^3/4
noncomputable def qf (x : ℝ) : ℝ := 1/2+(5/8)*x-x^5/8

lemma d_signs (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    d1 z < 0 ∧ d2 z < 0 ∧ 9 ≤ d3 z := by
  have h2 : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have h3 : 0 ≤ z^3 := pow_nonneg hz.1 _
  dsimp [d1, d2, d3]
  exact ⟨by linarith [hz.2], by linarith, by nlinarith [hz.2]⟩

lemma den_pos (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 < den z := by
  have h := d_signs z hz
  exact mul_pos (mul_pos_of_neg_of_neg h.1 h.2.1) (by linarith [h.2.2])

lemma pa_pos (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 < pa z := by
  have h2 := pow_le_one₀ hz.1 hz.2 (n := 2)
  have h5 := pow_le_one₀ hz.1 hz.2 (n := 5)
  have h3 := pow_nonneg hz.1 3
  have h4 := pow_nonneg hz.1 4
  have h6 := pow_nonneg hz.1 6
  dsimp [pa]
  nlinarith [hz.2]

lemma pb_pos (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 < pb z := by
  have h2 := pow_le_one₀ hz.1 hz.2 (n := 2)
  have h4 := pow_le_one₀ hz.1 hz.2 (n := 4)
  have h3 := pow_nonneg hz.1 3
  have h5 := pow_nonneg hz.1 5
  have h6 := pow_nonneg hz.1 6
  dsimp [pb]
  nlinarith [hz.1]

lemma square_mem (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : x^2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg x, ?_⟩
  have hm := mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ x+1 by linarith [hx.1])
  nlinarith

lemma g_measurable : Measurable g := by
  unfold g ph den d1 d2 d3
  fun_prop

lemma g_continuousAt (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ContinuousAt g z := by
  unfold g
  have hp : ContinuousAt ph z := by unfold ph; fun_prop
  have hd : ContinuousAt (fun z => 2 * den z) z := by unfold den d1 d2 d3; fun_prop
  exact hp.div hd (mul_ne_zero (by norm_num) (den_pos z hz).ne')

lemma ee_pos (x : ℝ) : 0 < ee x := Real.exp_pos _

lemma ee_deriv (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt ee (x * ph (x^2) / den (x^2) * ee x) x := by
  have hz := square_mem x hx
  have hint : IntervalIntegrable g volume 1 (x^2) := by
    apply ContinuousOn.intervalIntegrable
    intro z hzi
    rw [uIcc_of_ge hz.2] at hzi
    exact (g_continuousAt z ⟨le_trans hz.1 hzi.1, hzi.2⟩).continuousWithinAt
  have hi := intervalIntegral.integral_hasDerivAt_right hint
    g_measurable.stronglyMeasurable.stronglyMeasurableAtFilter (g_continuousAt _ hz)
  have he := (hi.comp x (h := fun u : ℝ => u^2) ((hasDerivAt_id x).pow 2)).exp
  convert! he using 1 <;> dsimp [ee, g]
  <;> field_simp [(den_pos _ hz).ne']
  <;> ring

lemma d1_deriv (z : ℝ) : HasDerivAt d1 1 z := by
  convert! (hasDerivAt_id z).sub_const 3 using 1
lemma d2_deriv (z : ℝ) : HasDerivAt d2 (2*z) z := by
  convert! ((hasDerivAt_id z).pow 2).sub_const 5 using 1 <;> simp <;> ring
lemma d3_deriv (z : ℝ) : HasDerivAt d3 (3*z^2-10*z-8) z := by
  convert! ((((hasDerivAt_id z).pow 3).sub (((hasDerivAt_id z).pow 2).const_mul 5)).sub
    ((hasDerivAt_id z).const_mul 8)).add_const 22 using 1 <;> simp [d3] <;> ring
lemma pa_deriv (z : ℝ) : HasDerivAt pa (6*z^5-40*z^4+8*z^3+240*z^2-238*z-136) z := by
  convert! (((((((hasDerivAt_id z).pow 6).sub (((hasDerivAt_id z).pow 5).const_mul 8)).add
    (((hasDerivAt_id z).pow 4).const_mul 2)).add (((hasDerivAt_id z).pow 3).const_mul 80)).sub
    (((hasDerivAt_id z).pow 2).const_mul 119)).sub ((hasDerivAt_id z).const_mul 136)).add_const 340
    using 1 <;> simp [pa] <;> ring
lemma qt_deriv (z : ℝ) : HasDerivAt qt (7-4*z-3*z^2) z := by
  convert! (((hasDerivAt_const (x := z) (c := (16 : ℝ))).add ((hasDerivAt_id z).const_mul 7)).sub
    (((hasDerivAt_id z).pow 2).const_mul 2)).sub ((hasDerivAt_id z).pow 3) using 1
    <;> simp [qt] <;> ring

end MedianOwn
namespace MedianOwn
open Set MeasureTheory
open scoped Interval

lemma cc_deriv (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt cc (ee x * pb (x^2) / (d1 (x^2) * d2 (x^2) * d3 (x^2)^2)) x := by
  have hz := square_mem x hx
  have hd := d_signs (x^2) hz
  have he := ee_deriv x hx
  have h2 := (hasDerivAt_id x).pow 2
  have ha := (pa_deriv (x^2)).comp x (h := fun u : ℝ => u^2) h2
  have hD := (((d1_deriv (x^2)).comp x (h := fun u : ℝ => u^2) h2).mul
    ((d2_deriv (x^2)).comp x (h := fun u : ℝ => u^2) h2)).mul ((d3_deriv (x^2)).comp x (h := fun u : ℝ => u^2) h2)
  have hN := (hasDerivAt_id x).mul ha
  have hh := (hN.div (hD.const_mul 2) (mul_ne_zero (by norm_num) (den_pos _ hz).ne')).mul he
  convert! hh using 1 <;> try rfl
  all_goals
    dsimp [den] at *
    field_simp [hd.1.ne, hd.2.1.ne, show d3 (x^2) ≠ 0 by linarith [hd.2.2] ]
    simp only [pa, pb, ph, d1, d2, d3]
    ring

lemma cc_slope_pos (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 < ee x * pb (x^2) / (d1 (x^2) * d2 (x^2) * d3 (x^2)^2) := by
  have hz := square_mem x hx
  have hd := d_signs (x^2) hz
  exact div_pos (mul_pos (ee_pos x) (pb_pos _ hz))
    (mul_pos (mul_pos_of_neg_of_neg hd.1 hd.2.1) (pow_pos (by linarith [hd.2.2]) 2))

lemma cc_continuousOn : ContinuousOn cc (Icc (-1 : ℝ) 1) := by
  intro x hx
  exact (cc_deriv x hx).continuousAt.continuousWithinAt

lemma cc_strictMono : StrictMonoOn cc (Icc (-1 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cc_continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hxc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  rw [(cc_deriv x hxc).deriv]
  exact cc_slope_pos x hxc

lemma cc_left : cc (-1) = -1 := by norm_num [cc, ee, pa, den, d1, d2, d3]
lemma cc_right : cc 1 = 1 := by norm_num [cc, ee, pa, den, d1, d2, d3]

lemma up_deriv (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : HasDerivAt up (cc x * pw x) x := by
  have hz := square_mem x hx
  have hd := d_signs (x^2) hz
  have h2 := (hasDerivAt_id x).pow 2
  have hn := (((((hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h2).pow 2).neg.mul
    ((hasDerivAt_const (x := x) (c := (4 : ℝ))).sub h2)).mul (ee_deriv x hx))
  have hD := ((hasDerivAt_const (x := x) (c := (3 : ℝ))).sub h2).const_mul 4
  have hne : 4 * (3 - x^2) ≠ 0 := by nlinarith [hz.2]
  convert! hn.div hD hne using 1 <;> try rfl
  all_goals
    dsimp [cc, pw, den]
    field_simp [show 3-x^2 ≠ 0 by linarith [hz.2], hd.1.ne, hd.2.1.ne,
      show d3 (x^2) ≠ 0 by linarith [hd.2.2] ]
    simp only [pa, ph, d1, d2, d3]
    ring

lemma uq_deriv (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : HasDerivAt uq (cc x * qw x) x := by
  have hz := square_mem x hx
  have hd := d_signs (x^2) hz
  have h2 := (hasDerivAt_id x).pow 2
  have h4 : x^4 ≤ 1 := by
    convert! pow_le_one₀ hz.1 hz.2 (n := 2) using 1 <;> ring
  have hn := (((((hasDerivAt_const (x := x) (c := (1 : ℝ))).sub h2).pow 2).neg.mul
    ((qt_deriv (x^2)).comp x (h := fun u : ℝ => u^2) h2)).mul (ee_deriv x hx))
  have hD := ((hasDerivAt_const (x := x) (c := (5 : ℝ))).sub ((hasDerivAt_id x).pow 4)).const_mul 8
  have hne : 8 * (5 - x^4) ≠ 0 := by nlinarith
  convert! hn.div hD hne using 1 <;> try rfl
  all_goals
    dsimp [cc, qw, den]
    field_simp [show 5-x^4 ≠ 0 by linarith, hd.1.ne, hd.2.1.ne,
      show d3 (x^2) ≠ 0 by linarith [hd.2.2] ]
    simp only [pa, ph, qt, d1, d2, d3]
    ring

lemma pf_deriv (x : ℝ) : HasDerivAt pf (pw x / 2) x := by
  convert! ((hasDerivAt_const (x := x) (c := (1/2 : ℝ))).add
    ((hasDerivAt_id x).const_mul (3/4))).sub (((hasDerivAt_id x).pow 3).div_const 4)
    using 1 <;> simp [pf, pw] <;> ring

lemma qf_deriv (x : ℝ) : HasDerivAt qf (qw x / 2) x := by
  convert! ((hasDerivAt_const (x := x) (c := (1/2 : ℝ))).add
    ((hasDerivAt_id x).const_mul (5/8))).sub (((hasDerivAt_id x).pow 5).div_const 8)
    using 1 <;> simp [qf, qw] <;> ring

end MedianOwn
namespace MedianOwn
open Set MeasureTheory OMA.S_arxiv_1903_08047
open scoped Interval

lemma pw_cont : Continuous pw := by unfold pw; fun_prop
lemma qw_cont : Continuous qw := by unfold qw; fun_prop

lemma one_sub_sq_pos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1-x^2 := by
  have h := mul_pos (sub_pos.mpr hx.2) (show 0 < x+1 by linarith [hx.1])
  nlinarith
lemma pw_pos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < pw x := by
  unfold pw
  exact mul_pos (by norm_num) (one_sub_sq_pos x hx)
lemma qw_pos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < qw x := by
  have hh := mul_pos (one_sub_sq_pos x hx) (show 0 < 1+x^2 by positivity)
  unfold qw
  nlinarith

@[simp] lemma pf_left : pf (-1) = 0 := by norm_num [pf]
@[simp] lemma pf_right : pf 1 = 1 := by norm_num [pf]
@[simp] lemma qf_left : qf (-1) = 0 := by norm_num [qf]
@[simp] lemma qf_right : qf 1 = 1 := by norm_num [qf]
@[simp] lemma up_left : up (-1) = 0 := by norm_num [up]
@[simp] lemma up_right : up 1 = 0 := by norm_num [up]
@[simp] lemma uq_left : uq (-1) = 0 := by norm_num [uq]
@[simp] lemma uq_right : uq 1 = 0 := by norm_num [uq]

lemma pw_integral (a b : ℝ) : (∫ x in a..b, pw x) = 2*pf b - 2*pf a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => 2*pf x) (f' := pw)
  · intro x hx
    convert! (pf_deriv x).const_mul 2 using 1 <;> ring
  · exact pw_cont.intervalIntegrable _ _

lemma qw_integral (a b : ℝ) : (∫ x in a..b, qw x) = 2*qf b - 2*qf a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => 2*qf x) (f' := qw)
  · intro x hx
    convert! (qf_deriv x).const_mul 2 using 1 <;> ring
  · exact qw_cont.intervalIntegrable _ _

lemma interval_subset {a b x : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) (hx : x ∈ uIcc a b) : x ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_trans (le_min ha.1 hb.1) hx.1, le_trans hx.2 (max_le ha.2 hb.2)⟩

lemma weighted_p_integral (a b : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    (∫ x in a..b, cc x * pw x) = up b - up a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact up_deriv x (interval_subset ha hb hx)
  · apply ContinuousOn.intervalIntegrable
    exact (cc_continuousOn.mono (fun x hx => interval_subset ha hb hx)).mul pw_cont.continuousOn

lemma weighted_q_integral (a b : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    (∫ x in a..b, cc x * qw x) = uq b - uq a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact uq_deriv x (interval_subset ha hb hx)
  · apply ContinuousOn.intervalIntegrable
    exact (cc_continuousOn.mono (fun x hx => interval_subset ha hb hx)).mul qw_cont.continuousOn

lemma pf_bounds (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < pf x ∧ pf x < 1 := by
  have hm : StrictMonoOn pf (Icc (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold pf; fun_prop)
    intro u hu
    rw [interior_Icc] at hu
    rw [(pf_deriv u).deriv]
    exact div_pos (pw_pos u hu) (by norm_num)
  have hl := hm (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) ⟨hx.1.le,hx.2.le⟩ hx.1
  have hr := hm ⟨hx.1.le,hx.2.le⟩ (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) hx.2
  simpa using And.intro hl hr

lemma qf_bounds (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < qf x ∧ qf x < 1 := by
  have hm : StrictMonoOn qf (Icc (-1 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold qf; fun_prop)
    intro u hu
    rw [interior_Icc] at hu
    rw [(qf_deriv u).deriv]
    exact div_pos (qw_pos u hu) (by norm_num)
  have hl := hm (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1) ⟨hx.1.le,hx.2.le⟩ hx.1
  have hr := hm ⟨hx.1.le,hx.2.le⟩ (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1) hx.2
  simpa using And.intro hl hr

noncomputable def coord : Coordinate where
  value := cc
  continuous := cc_continuousOn
  monotone := cc_strictMono
  left := cc_left
  right := cc_right
  derivative_pos := by
    intro x hx
    rw [(cc_deriv x ⟨hx.1.le,hx.2.le⟩).deriv]
    exact cc_slope_pos x ⟨hx.1.le,hx.2.le⟩

noncomputable def parentP : ParentDensity where
  weight := pw
  continuous := pw_cont.continuousOn
  positive := pw_pos
  mass := by rw [pw_integral]; norm_num

noncomputable def parentQ : ParentDensity where
  weight := qw
  continuous := qw_cont.continuousOn
  positive := qw_pos
  mass := by rw [qw_integral]; norm_num

lemma fraction_from_moment (f u j : ℝ) (hf : 0 < f ∧ f < 1)
    (h : u * (1-2*f) = 2*f*(1-f)*j) :
    u / (2*f) + (-u) / (2-2*f) = j := by
  have h1 : 1-f ≠ 0 := (sub_pos.mpr hf.2).ne'
  have h2 : f-1 ≠ 0 := (sub_neg.mpr hf.2).ne
  have h3 : 2-2*f ≠ 0 := (show 0 < 2-2*f by linarith [hf.2]).ne'
  field_simp [hf.1.ne', h1, h2, h3]
  nlinarith [h]

lemma regression_p (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    medianRegression coord parentP x = (cc x + jj x) / 3 := by
  have hxc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hf := pf_bounds x hx
  have hz := square_mem x hxc
  have hr0 : up x * (1-2*pf x) = 2*pf x*(1-pf x)*jj x := by
    unfold up pf jj
    field_simp [(show 0 < 3-x^2 by linarith [hz.2]).ne']
    ring
  have hr := fraction_from_moment (pf x) (up x) (jj x) hf hr0
  change (cc x + (∫ u in (-1 : ℝ)..x, cc u * pw u) / (∫ u in (-1 : ℝ)..x, pw u) +
    (∫ u in x..(1 : ℝ), cc u * pw u) / (∫ u in x..(1 : ℝ), pw u)) / 3 = _
  rw [weighted_p_integral _ _ (by norm_num) hxc,
    weighted_p_integral _ _ hxc (by norm_num), pw_integral, pw_integral]
  simp only [up_left, up_right, pf_left, pf_right, mul_zero, mul_one, sub_zero, zero_sub]
  rw [← hr]
  ring

lemma regression_q (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    medianRegression coord parentQ x = (cc x + jj x) / 3 := by
  have hxc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hf := qf_bounds x hx
  have hz := square_mem x hxc
  have h4 : x^4 ≤ 1 := by convert! pow_le_one₀ hz.1 hz.2 (n := 2) using 1 <;> ring
  have hr0 : uq x * (1-2*qf x) = 2*qf x*(1-qf x)*jj x := by
    unfold uq qf jj qt
    field_simp [(show 0 < 5-x^4 by linarith).ne']
    ring
  have hr := fraction_from_moment (qf x) (uq x) (jj x) hf hr0
  change (cc x + (∫ u in (-1 : ℝ)..x, cc u * qw u) / (∫ u in (-1 : ℝ)..x, qw u) +
    (∫ u in x..(1 : ℝ), cc u * qw u) / (∫ u in x..(1 : ℝ), qw u)) / 3 = _
  rw [weighted_q_integral _ _ (by norm_num) hxc,
    weighted_q_integral _ _ hxc (by norm_num), qw_integral, qw_integral]
  simp only [uq_left, uq_right, qf_left, qf_right, mul_zero, mul_one, sub_zero, zero_sub]
  rw [← hr]
  ring

lemma full_disproof : ¬ MedianRegressionIdentifiesParent := by
  intro h
  have hh := h coord parentP parentQ
    (fun u hu => (regression_p u hu).trans (regression_q u hu).symm)
    (1/2) (by norm_num [parameterDomain])
  change (∫ u in (-1 : ℝ)..(1/2), pw u) / 2 =
    (∫ u in (-1 : ℝ)..(1/2), qw u) / 2 at hh
  rw [pw_integral, qw_integral] at hh
  norm_num [pf, qf] at hh

end MedianOwn

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_08047.main) := MedianOwn.full_disproof
