import OMAStatements.S_arxiv_2205_12582

/-!
Counterexample to the exact universal ambient-extension formulation.
Canonical statement: @marcusbuffett, PR #136012.
Source: Jingshi Cui and Peibiao Zhao, Locally constrained flows and
Michael-Simon type inequalities in hyperbolic space H^(n+1),
Advances in Nonlinear Analysis 15(1) (2026), 20250184,
DOI 10.1515/anona-2025-0184 (refereed); arXiv:2205.12582v5, Conjecture 1.8.

On a horizontal disk y=1, the globally smooth functions 1+t(y-1) all
restrict to the constant 1. The formal normal derivative still depends on t.
The left side is affine in t with strictly negative slope. The code proves
positive finite disk area via an isometry, without area/perimeter formulas.
This refutes the stated unrestricted ambient-extension formulation; it does
not claim to refute an intrinsic version fixing the normal extension.
All proof code and the obstruction below are newly written.
-/
namespace HyperbolicOwn
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open OMA.S_arxiv_2205_12582
abbrev E := Ambient 2
abbrev D := EuclideanSpace ℝ (Fin 2)

noncomputable def e (i : Fin 3) : E := EuclideanSpace.single i 1
noncomputable def coord (i : Fin 3) : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (e i)

@[simp] lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, EuclideanSpace.single_apply, eq_comm]
@[simp] lemma inner_e (i : Fin 3) (x : E) : ⟪e i, x⟫ = x i := by
  simp [e, EuclideanSpace.inner_single_left]
@[simp] lemma coord_apply (i : Fin 3) (x : E) : coord i x = x i := by
  simp [coord, InnerProductSpace.toDual_apply_apply]
@[simp] lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

noncomputable def lev (x : E) : ℝ := x 2 - 1
noncomputable def cutoff (x : E) : ℝ := 1 - (x 0)^2 - (x 1)^2

def disk : Set E := {x | x 2 = 1 ∧ (x 0)^2 + (x 1)^2 ≤ 1}
noncomputable def embed (u : D) : E := WithLp.toLp 2 ![u 0, u 1, 1]

@[simp] lemma embed_zero (u : D) : embed u 0 = u 0 := rfl
@[simp] lemma embed_one (u : D) : embed u 1 = u 1 := rfl
@[simp] lemma embed_two (u : D) : embed u 2 = 1 := rfl

lemma embed_isometry : Isometry embed := by
  apply Isometry.of_dist_eq
  intro u v
  simp only [EuclideanSpace.dist_eq]
  simp [embed, Fin.sum_univ_succ]

lemma disk_eq_image : disk = embed '' Metric.closedBall (0 : D) 1 := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    let u : D := WithLp.toLp 2 ![x 0, x 1]
    have hn : ‖u‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [u, Fin.sum_univ_succ]
    refine ⟨u, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg u]
    · apply PiLp.ext
      intro i
      fin_cases i <;> simp [embed, u, hx]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨rfl, ?_⟩
    have hn := EuclideanSpace.real_norm_sq_eq u
    simp [Fin.sum_univ_succ] at hn
    simp only [Metric.mem_closedBall, dist_zero_right] at hu
    simp only [embed_zero, embed_one]
    nlinarith [norm_nonneg u]

lemma disk_compact : IsCompact disk := by
  rw [disk_eq_image]
  exact (isCompact_closedBall (0 : D) 1).image embed_isometry.continuous

lemma lev_smooth : ContDiff ℝ ⊤ lev := by
  unfold lev
  simpa only [coord_apply] using (coord 2).contDiff.sub contDiff_const
lemma cutoff_smooth : ContDiff ℝ ⊤ cutoff := by
  unfold cutoff
  simpa only [coord_apply] using
    (contDiff_const.sub ((coord 0).contDiff.pow 2)).sub ((coord 1).contDiff.pow 2)

lemma lev_deriv (x : E) : HasGradientAt lev (e 2) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! ((coord 2).hasFDerivAt (x := x)).sub_const 1 using 1
  funext y
  simp [lev]

lemma lev_grad (x : E) : gradient lev x = e 2 := by
  have h : HasGradientAt lev (e 2) x := lev_deriv x
  exact h.gradient

lemma cutoff_deriv (x : E) :
    HasGradientAt cutoff ((-2 * x 0) • e 0 + (-2 * x 1) • e 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [map_add, map_smul]
  have h := ((hasFDerivAt_const (1 : ℝ) x).sub
    (((coord 0).hasFDerivAt (x := x)).pow 2)).sub
      (((coord 1).hasFDerivAt (x := x)).pow 2)
  convert! h using 1
  · funext y
    simp [cutoff]
  · ext y
    simp [coord, InnerProductSpace.toDual_apply_apply, inner_smul_left]
    ring

lemma cutoff_grad (x : E) :
    gradient cutoff x = (-2 * x 0) • e 0 + (-2 * x 1) • e 1 := by
  exact (cutoff_deriv x).gradient

noncomputable def surface : Surface 2 where
  neighborhood := {x | 0 < x 2}
  open_neighborhood := by
    have hc : Continuous (fun x : E => x 2) := by
      rw [show (fun x : E => x 2) = (coord 2) by funext x; simp]
      exact (coord 2).continuous
    exact isOpen_lt continuous_const hc
  positive_height := by intro x hx; exact hx
  level := lev
  cut := cutoff
  smooth_level := lev_smooth.contDiffOn
  smooth_cut := cutoff_smooth.contDiffOn
  regular_level := by
    intro x hx hlev
    rw [lev_grad]
    intro he
    have h := congrArg (fun y : E => y 2) he
    simp at h
  regular_boundary := by
    intro x hx hlev hcut a b hab
    rw [lev_grad, cutoff_grad] at hab
    have ha := congrArg (fun y : E => y 2) hab
    have hb0 := congrArg (fun y : E => y 0) hab
    have hb1 := congrArg (fun y : E => y 1) hab
    simp at ha hb0 hb1
    dsimp [cutoff] at hcut
    refine ⟨ha, ?_⟩
    by_contra hb
    have hx0 : x 0 = 0 := hb0.resolve_left hb
    have hx1 : x 1 = 0 := hb1.resolve_left hb
    nlinarith
  compact_surface := by
    convert disk_compact using 1
    ext x
    simp only [mem_setOf_eq, lev, cutoff, disk]
    constructor
    · rintro ⟨hp, he, hc⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨he, hc⟩
      exact ⟨by linarith, by linarith, by linarith⟩

lemma carrier_surface : carrier surface = disk := by
  ext x
  simp only [carrier, surface, mem_setOf_eq, lev, cutoff, disk]
  constructor
  · rintro ⟨hp, he, hc⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨he, hc⟩
    exact ⟨by linarith, by linarith, by linarith⟩

lemma normal_surface (x : E) : normal surface x = e 2 := by
  simp [normal, surface, lev_grad]

lemma mean_surface (x : E) : mean surface x = -1 := by
  have hn : normal surface = fun _ : E => e 2 := funext normal_surface
  simp [mean, hn, height, e]

end HyperbolicOwn
namespace HyperbolicOwn
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open OMA.S_arxiv_2205_12582

lemma disk_measure : (μHE[2] : Measure E) disk =
    (volume : Measure D) (Metric.closedBall 0 1) := by
  rw [disk_eq_image, embed_isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

lemma disk_measure_pos : 0 < (μHE[2] : Measure E) disk := by
  rw [disk_measure]
  exact Metric.measure_closedBall_pos volume 0 zero_lt_one

lemma disk_measure_lt_top : (μHE[2] : Measure E) disk < ⊤ := by
  rw [disk_measure]
  exact (isCompact_closedBall (0 : D) 1).measure_lt_top

lemma area_surface : area surface = (μHE[2] : Measure E).restrict disk := by
  rw [area, carrier_surface, restrict_withDensity disk_compact.measurableSet]
  have he : density (n := 2) 2 =ᵐ[(μHE[2] : Measure E).restrict disk] fun _ => 1 := by
    filter_upwards [ae_restrict_mem disk_compact.measurableSet] with x hx
    simp [density, height, hx.1]
  rw [withDensity_congr_ae he]
  exact withDensity_one

instance area_surface_finite : IsFiniteMeasure (area surface) where
  measure_univ_lt_top := by
    rw [area_surface]
    simpa using disk_measure_lt_top

lemma ae_carrier : ∀ᵐ x ∂area surface, x ∈ carrier surface := by
  rw [carrier_surface, area_surface]
  exact ae_restrict_mem disk_compact.measurableSet

lemma area_mass_pos : 0 < (area surface) Set.univ := by
  rw [area_surface]
  simpa using disk_measure_pos

noncomputable def q (x : E) : ℝ := (‖x‖^2 + 1) / 2

lemma q_integrable : Integrable q (area surface) := by
  rw [area_surface]
  have hc : Continuous q := by unfold q; fun_prop
  exact hc.continuousOn.integrableOn_of_subset_isCompact disk_compact
    disk_compact.measurableSet Subset.rfl disk_measure_lt_top.ne

lemma q_integral_pos : 0 < ∫ x, q x ∂area surface := by
  have hm : 0 < (area surface).real Set.univ := by
    exact ENNReal.toReal_pos area_mass_pos.ne' (measure_ne_top _ _)
  have hq : ∀ᵐ x ∂area surface, (1 / 2 : ℝ) ≤ q x := by
    filter_upwards with x
    unfold q
    nlinarith [sq_nonneg ‖x‖]
  have hi := integral_mono_ae (integrable_const (1 / 2 : ℝ)) q_integrable hq
  simp only [integral_const, smul_eq_mul] at hi
  nlinarith

lemma boundary_surface : boundary surface = {x : E | x 2 = 1 ∧ (x 0)^2 + (x 1)^2 = 1} := by
  ext x
  simp only [boundary, surface, mem_setOf_eq, lev, cutoff]
  constructor
  · rintro ⟨hp, he, hc⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨he, hc⟩
    exact ⟨by linarith, by linarith, by linarith⟩

lemma boundary_measurable : MeasurableSet (boundary surface) := by
  rw [boundary_surface]
  have hc (i : Fin 3) : Continuous (fun x : E => x i) := by
    rw [show (fun x : E => x i) = (coord i) by funext x; simp]
    exact (coord i).continuous
  exact (isClosed_eq (hc 2) continuous_const).inter
    (isClosed_eq (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const)
      |>.measurableSet

lemma ae_boundary : ∀ᵐ x ∂boundaryArea surface, x ∈ boundary surface := by
  unfold boundaryArea
  exact ae_restrict_mem boundary_measurable

end HyperbolicOwn
namespace HyperbolicOwn
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open OMA.S_arxiv_2205_12582

noncomputable def ft (t : ℝ) (x : E) : ℝ := 1 + t * lev x

lemma ft_smooth (t : ℝ) : ContDiff ℝ ⊤ (ft t) := by
  exact contDiff_const.add (contDiff_const.mul lev_smooth)

lemma ft_deriv (t : ℝ) (x : E) : HasGradientAt (ft t) (t • e 2) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [map_smul]
  have h := (hasFDerivAt_const (1 : ℝ) x).add
    ((lev_deriv x).hasFDerivAt.const_mul t)
  convert! h using 1 <;> first | rfl | simp

lemma ft_grad (t : ℝ) (x : E) : gradient (ft t) x = t • e 2 :=
  (ft_deriv t x).gradient

lemma ft_on_carrier (t : ℝ) (x : E) (hx : x ∈ carrier surface) : ft t x = 1 := by
  rw [carrier_surface] at hx
  simp [ft, lev, hx.1]

lemma ft_on_boundary (t : ℝ) (x : E) (hx : x ∈ boundary surface) : ft t x = 1 := by
  rw [boundary_surface] at hx
  simp [ft, lev, hx.1]

lemma ft_tangent (t : ℝ) (x : E) : tangentGradSize surface (ft t) x = 0 := by
  simp [tangentGradSize, ft_grad, normal_surface, inner_smul_left]

lemma integrand_ft (t : ℝ) (x : E) (hx : x ∈ carrier surface) :
    radial (n := 2) x * Real.sqrt ((ft t x)^2 * (mean surface x)^2 +
      (tangentGradSize surface (ft t) x)^2) - normalDerivative surface (ft t) x =
        (2 - t) * q x - 1 := by
  have hx2 : x 2 = 1 := by rw [carrier_surface] at hx; exact hx.1
  have hy : height (n := 2) x = 1 := hx2
  have hi : ⟪x, e 2⟫ = 1 := by rw [real_inner_comm, inner_e]; exact hx2
  have he : radial (n := 2) x = q x := by simp [radial, hy, q]
  rw [mean_surface, ft_tangent, ft_on_carrier t x hx]
  norm_num
  rw [normalDerivative, normal_surface, (ft_deriv t x).hasFDerivAt.fderiv]
  simp [hy, hi, he, ft_on_carrier t x hx, map_smul,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, height, Fin.last, hx2]
  <;> ring

lemma lhs_ft (t : ℝ) : lhs surface (ft t) =
    (2 - t) * (∫ x, q x ∂area surface) - (∫ _ : E, (1 : ℝ) ∂area surface) +
      (∫ _ : E, (1 : ℝ) ∂boundaryArea surface) := by
  unfold lhs
  have he : (fun x => radial (n := 2) x * Real.sqrt ((ft t x)^2 * (mean surface x)^2 +
      (tangentGradSize surface (ft t) x)^2) - normalDerivative surface (ft t) x) =ᵐ[area surface]
        fun x => (2 - t) * q x - 1 := by
    filter_upwards [ae_carrier] with x hx
    exact integrand_ft t x hx
  have hb : (ft t) =ᵐ[boundaryArea surface] fun _ => 1 := by
    filter_upwards [ae_boundary] with x hx
    exact ft_on_boundary t x hx
  rw [integral_congr_ae he, integral_congr_ae hb,
    integral_sub (q_integrable.const_mul _) (integrable_const _), integral_const_mul]

lemma full_disproof : ¬ Conjecture := by
  intro h
  obtain ⟨C, hC, hineq⟩ := h 2 (by omega)
  have hall (t : ℝ) : 0 ≤ lhs surface (ft t) := by
    have hi := hineq surface (ft t) (ft_smooth t).contDiffOn
      (fun x hx => by rw [ft_on_carrier t x hx]; norm_num)
    apply le_trans _ hi
    apply mul_nonneg hC.le
    apply Real.rpow_nonneg
    apply integral_nonneg_of_ae
    filter_upwards [ae_carrier] with x hx
    rw [ft_on_carrier t x hx]
    simp
  have hb : ∀ t : ℝ, 0 ≤ (0 : ℝ) * (t * t) +
      (-(∫ x, q x ∂area surface)) * t +
      (2 * (∫ x, q x ∂area surface) - (∫ _ : E, (1 : ℝ) ∂area surface) +
        (∫ _ : E, (1 : ℝ) ∂boundaryArea surface)) := by
    intro t
    have ht := hall t
    rw [lhs_ft] at ht
    nlinarith
  have hd := discrim_le_zero hb
  simp only [discrim, zero_mul, sub_zero, neg_sq] at hd
  have hp := q_integral_pos
  nlinarith

end HyperbolicOwn

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := HyperbolicOwn.full_disproof
