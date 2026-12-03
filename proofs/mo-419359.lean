import OMAStatements.S_mo_419359

open MeasureTheory Set Filter Metric
open scoped BigOperators Topology

namespace D7Radial

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def F (x : ℝ) : ℝ := (Real.sqrt (1 + x ^ 2))⁻¹

lemma F_pos (x : ℝ) : 0 < F x := by unfold F; positivity

@[simp] lemma F_zero : F 0 = 1 := by norm_num [F]

lemma F_sq (x : ℝ) : F x ^ 2 = (1 + x ^ 2)⁻¹ := by
  rw [F, inv_pow, Real.sq_sqrt (by positivity)]

lemma F_contDiff : ContDiff ℝ (⊤ : ℕ∞) F := by
  unfold F
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 1 + x ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact (hs.sqrt (fun x => by positivity)).inv (fun x => by positivity)

lemma F_hasDeriv (x : ℝ) :
    HasDerivAt F (-(x / (1 + x ^ 2)) * F x) x := by
  have hs : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x :=
    (((hasDerivAt_id x).pow 2).const_add 1).congr_deriv (by simp)
  have hr := (hs.sqrt (by positivity)).inv (by positivity)
  exact hr.congr_deriv (by
    unfold F
    rw [Real.sq_sqrt (by positivity)]
    field_simp <;> ring)

lemma F_deriv_bound (x : ℝ) : |-(x / (1 + x ^ 2)) * F x| ≤ F x := by
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hx : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have hd : |x| / (1 + x ^ 2) ≤ 1 := (div_le_one hs).mpr hx
  rw [abs_mul, abs_neg, abs_div, abs_of_pos hs, abs_of_pos (F_pos x)]
  exact mul_le_of_le_one_left (F_pos x).le hd

noncomputable def proj (i : Fin 3) : E →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (β := fun _ : Fin 3 => ℝ) i

@[simp] lemma proj_apply (i : Fin 3) (x : E) : proj i x = x i := rfl

noncomputable def u (x : E) : ℝ := ∏ i : Fin 3, F (x i)

lemma u_pos (x : E) : 0 < u x := Finset.prod_pos fun _ _ => F_pos _

lemma u_contDiff : ContDiff ℝ (⊤ : ℕ∞) u := by
  apply contDiff_prod
  intro i _
  exact F_contDiff.comp (proj i).contDiff

lemma u_sq (x : E) : u x ^ 2 = ∏ i : Fin 3, (1 + (x i) ^ 2)⁻¹ := by
  simp only [u, ← Finset.prod_pow, F_sq]

lemma u_sq_integrable : Integrable (fun x : E => u x ^ 2) := by
  have hp : Integrable (fun x : Fin 3 → ℝ => ∏ i, (1 + (x i) ^ 2)⁻¹) := by
    exact Integrable.fintype_prod (fun _ : Fin 3 => integrable_inv_one_add_sq)
  have he := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable hp
  exact he.congr (Eventually.of_forall fun x => (u_sq x).symm)


lemma norm_proj_le (i : Fin 3) : ‖proj i‖ ≤ 1 := by
  apply (proj i).opNorm_le_bound zero_le_one
  intro x
  simpa only [proj_apply, one_mul] using PiLp.norm_apply_le x i

noncomputable def du (x : E) : E →L[ℝ] ℝ :=
  ∑ i : Fin 3, (∏ j ∈ Finset.univ.erase i, F (x j)) •
    ((-(x i / (1 + (x i) ^ 2)) * F (x i)) • proj i)

lemma u_hasFDeriv (x : E) : HasFDerivAt u (du x) x := by
  have hc (i : Fin 3) : HasFDerivAt (fun y : E => F (y i))
      ((-(x i / (1 + (x i) ^ 2)) * F (x i)) • proj i) x :=
    (F_hasDeriv (x i)).comp_hasFDerivAt (f := (proj i : E → ℝ)) x (proj i).hasFDerivAt
  convert! HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hc i) using 1 <;> rfl

lemma partial_bound (x : E) (i : Fin 3) :
    ‖(∏ j ∈ Finset.univ.erase i, F (x j)) •
      ((-(x i / (1 + (x i) ^ 2)) * F (x i)) • proj i)‖ ≤ u x := by
  have ha : 0 ≤ ∏ j ∈ Finset.univ.erase i, F (x j) :=
    Finset.prod_nonneg fun j _ => (F_pos (x j)).le
  have hd : |-(x i / (1 + (x i) ^ 2)) * F (x i)| * ‖proj i‖ ≤ F (x i) := by
    calc
      _ ≤ F (x i) * 1 := mul_le_mul (F_deriv_bound (x i)) (norm_proj_le i)
        (norm_nonneg _) (F_pos (x i)).le
      _ = _ := mul_one _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    _ ≤ (∏ j ∈ Finset.univ.erase i, F (x j)) * F (x i) :=
      mul_le_mul_of_nonneg_left hd ha
    _ = u x := by
      simpa only [u] using Finset.prod_erase_mul Finset.univ (fun j : Fin 3 => F (x j))
        (Finset.mem_univ i)

lemma norm_fderiv_le (x : E) : ‖fderiv ℝ u x‖ ≤ 3 * u x := by
  rw [(u_hasFDeriv x).fderiv]
  unfold du
  calc
    _ ≤ ∑ i : Fin 3, ‖(∏ j ∈ Finset.univ.erase i, F (x j)) •
        ((-(x i / (1 + (x i) ^ 2)) * F (x i)) • proj i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, u x := Finset.sum_le_sum fun i _ => partial_bound x i
    _ = 3 * u x := by simp

lemma grad_sq_integrable : Integrable (fun x : E => ‖fderiv ℝ u x‖ ^ 2) := by
  have hm : AEStronglyMeasurable (fun x : E => ‖fderiv ℝ u x‖ ^ 2) :=
    ((u_contDiff.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
  apply (u_sq_integrable.const_mul 9).mono' hm
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hs : ‖fderiv ℝ u x‖ ^ 2 ≤ (3 * u x) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (u_pos x).le)).mpr (norm_fderiv_le x)
  nlinarith


lemma u_axis (r : ℝ) : u (PiLp.single 2 (0 : Fin 3) r) = F r := by
  simp [u, Fin.prod_univ_succ, PiLp.single_apply]

lemma majorant_lower {v : E → ℝ}
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → v x = v y)
    (hmaj : ∀ x, |u x| ≤ |v x|) (x : E) :
    1 ≤ (1 + ‖x‖ ^ 2) * v x ^ 2 := by
  let y : E := PiLp.single 2 (0 : Fin 3) ‖x‖
  have hn : ‖y‖ = ‖x‖ := by simp [y]
  have heq : v y = v x := hrad y x hn
  have hu : u y = F ‖x‖ := u_axis _
  have h := hmaj y
  rw [hu, heq, abs_of_pos (F_pos _)] at h
  have hs : F ‖x‖ ^ 2 ≤ v x ^ 2 := by
    have hs' := (sq_le_sq₀ (F_pos _).le (abs_nonneg _)).mpr h
    simpa only [sq_abs] using hs'
  rw [F_sq] at hs
  have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd : 1 / (1 + ‖x‖ ^ 2) ≤ v x ^ 2 := by simpa only [one_div] using hs
  have hm := (div_le_iff₀ hden).mp hd
  nlinarith


lemma no_integrable_lower (v : E → ℝ) (hv : Integrable (fun x => v x ^ 2))
    (hlow : ∀ x, 1 ≤ (1 + ‖x‖ ^ 2) * v x ^ 2) : False := by
  let C := ∫ x, v x ^ 2
  let c : ℝ := Real.pi * 4 / 3
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg (v x)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR⟩ := exists_gt (max 1 (2 * C / c))
  have hR1 : 1 < R := (le_max_left _ _).trans_lt hR
  have hRC : 2 * C / c < R := (le_max_right _ _).trans_lt hR
  have hR0 : 0 < R := lt_trans zero_lt_one hR1
  have hB : volume (ball (0 : E) R) < ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  have hK : IntegrableOn (fun _ : E => (1 / (1 + R ^ 2) : ℝ)) (ball 0 R) :=
    integrableOn_const hB.ne
  have hbound (x : E) (hx : x ∈ ball (0 : E) R) : 1 / (1 + R ^ 2) ≤ v x ^ 2 := by
    have hn : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hsq : 1 + ‖x‖ ^ 2 ≤ 1 + R ^ 2 := by nlinarith [norm_nonneg x]
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg (v x))
    have h := (hlow x).trans hm
    exact (div_le_iff₀ (by positivity : 0 < 1 + R ^ 2)).mpr (by nlinarith)
  have hcomp := setIntegral_mono_on hK hv.integrableOn measurableSet_ball hbound
  have hglobal := setIntegral_le_integral (s := ball (0 : E) R) hv
    (Eventually.of_forall fun x => sq_nonneg (v x))
  have hI : volume.real (ball (0 : E) R) / (1 + R ^ 2) ≤ C := by
    calc
      _ = ∫ _x in ball (0 : E) R, (1 / (1 + R ^ 2) : ℝ) := by
        simp only [setIntegral_const, smul_eq_mul, div_eq_mul_inv, mul_one, one_mul]
      _ ≤ ∫ x in ball (0 : E) R, v x ^ 2 := hcomp
      _ ≤ C := hglobal
  have hArea : volume.real (ball (0 : E) R) = R ^ 3 * c := by
    simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR0.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    rfl
  rw [hArea] at hI
  have hI' : R ^ 3 * c ≤ C * (1 + R ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < 1 + R ^ 2)).mp hI
  have hpoly : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have hprod := mul_le_mul_of_nonneg_left hpoly hC
  have hlast : c * R ≤ 2 * C := by
    by_contra hlast
    have hpositive : 0 < (c * R - 2 * C) * R ^ 2 :=
      mul_pos (sub_pos.mpr (lt_of_not_ge hlast)) (pow_pos hR0 2)
    nlinarith [hI', hprod]
  have hcontra := (div_lt_iff₀ hc).mp hRC
  nlinarith


theorem whole : ¬ ( ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
    MeasureTheory.Integrable (fun x => u x ^ 2) →
    MeasureTheory.Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) →
      ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
        MeasureTheory.MemLp v 2 ∧ ∀ x, |u x| ≤ |v x| ) := by
  intro h
  obtain ⟨v, hrad, hLp, hmaj⟩ := h u u_contDiff u_sq_integrable grad_sq_integrable
  exact no_integrable_lower v hLp.integrable_sq (majorant_lower hrad hmaj)

end D7Radial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419359.main) := D7Radial.whole
