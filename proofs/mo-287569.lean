import OMAStatements.S_mo_287569
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open scoped Topology
open Filter Set MeasureTheory Asymptotics

namespace D7Poisson287569

noncomputable def term (c x : ℝ) : ℝ := x * Real.exp (-c * x)
noncomputable def f (x : ℝ) : ℝ := term 1 x - 4 * term 2 x
noncomputable def G (x : ℝ) : ℝ := x * Real.exp (-x) / (1 + Real.exp (-x))^2

lemma term_rapid {c : ℝ} (hc : 0 < c) (m : ℕ) :
    term c =O[atTop] fun x : ℝ => x ^ (-(m : ℝ)) := by
  have h := (isBigO_refl (fun x : ℝ => x) atTop).mul
    (isLittleO_exp_neg_mul_rpow_atTop hc (-(m : ℝ)-1)).isBigO
  apply h.congr' (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  calc
    x * x ^ (-(m : ℝ)-1) = x ^ (1 + (-(m : ℝ)-1)) := by
      rw [Real.rpow_add hx, Real.rpow_one]
    _ = x ^ (-(m : ℝ)) := by congr 1; ring

lemma rapid (m : ℕ) : f =O[atTop] fun x : ℝ => x ^ (-(m : ℝ)) := by
  exact (term_rapid (by norm_num : (0 : ℝ) < 1) m).sub
    ((term_rapid (by norm_num : (0 : ℝ) < 2) m).const_mul_left 4)

lemma term_nonneg {c x : ℝ} (hx : 0 ≤ x) : 0 ≤ term c x := by
  unfold term
  positivity

lemma term_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) : term c x ≤ x := by
  have he : Real.exp (-c*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left he hx).trans_eq (mul_one x)

lemma near_zero : ∃ a : ℝ, 0 < a ∧ f =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ a := by
  refine ⟨1, by norm_num, IsBigO.of_bound 5 ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
  have h1 := term_nonneg (c := 1) hx.le
  have h2 := term_nonneg (c := 2) hx.le
  have h1u := term_le (by norm_num : (0 : ℝ) ≤ 1) hx.le
  have h2u := term_le (by norm_num : (0 : ℝ) ≤ 2) hx.le
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx0]
  calc
    ‖f x‖ = |term 1 x - 4 * term 2 x| := rfl
    _ ≤ |term 1 x| + |4 * term 2 x| := by simpa using (abs_sub_le (term 1 x) (0 : ℝ) (4 * term 2 x))
    _ = term 1 x + 4 * term 2 x := by rw [abs_of_nonneg h1, abs_of_nonneg (by positivity)]
    _ ≤ 5 * x := by linarith

lemma integrable_one : IntegrableOn (term 1) (Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
  change IntegrableOn (fun x : ℝ => x * Real.exp (-1*x)) (Ioi 0)
  simpa only [neg_one_mul, mul_neg_one, mul_comm] using h

lemma integrable_two : IntegrableOn (term 2) (Ioi (0 : ℝ)) := by
  apply integrable_one.mono'
  · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.le)]
    unfold term
    have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le

lemma integral_term_one : (∫ x in Ioi (0 : ℝ), term 1 x) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  norm_num [term, hg] at h ⊢
  exact h

lemma integral_term_two : (∫ x in Ioi (0 : ℝ), term 2 x) = 1 / 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2) (by norm_num) (by norm_num)
  have hg := Real.Gamma_nat_eq_factorial 1
  norm_num at hg
  norm_num [term, hg] at h ⊢
  exact h

lemma integrable_f : IntegrableOn f (Ioi (0 : ℝ)) := integrable_one.sub (integrable_two.const_mul 4)

lemma integral_f : (∫ x in Ioi (0 : ℝ), f x) = 0 := by
  change (∫ x in Ioi (0 : ℝ), term 1 x - 4 * term 2 x) = 0
  rw [integral_sub integrable_one (integrable_two.const_mul 4), integral_const_mul,
    integral_term_one, integral_term_two]
  norm_num

lemma weighted_series {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    HasSum (fun n : ℕ => term c (((n : ℝ)+1)*x))
      (x * (Real.exp (-c*x) / (1-Real.exp (-c*x))^2)) := by
  let q := Real.exp (-c*x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hc hx])
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  have hgeom : HasSum (fun n : ℕ => (n : ℝ) * q^n) (q/(1-q)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (r := q) hqnorm
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * q^n) 1).mpr hgeom
  have hs : HasSum (fun n : ℕ => ((n : ℝ)+1) * q^(n+1)) (q/(1-q)^2) := by
    simpa only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_mul, sub_zero] using h
  apply (hs.mul_left x).congr_fun
  intro n
  have he : Real.exp (-c * (((n : ℝ)+1)*x)) = q^(n+1) := by
    dsimp [q]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change term c (((n : ℝ)+1)*x) = x * (((n : ℝ)+1) * q^(n+1))
  unfold term
  rw [he]
  ring

lemma sum_formula {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, f (((n : ℝ)+1)*x)) = G x := by
  have h1 := weighted_series (by norm_num : (0 : ℝ) < 1) hx
  have h2 := weighted_series (by norm_num : (0 : ℝ) < 2) hx
  have hsum := h1.sub (h2.mul_left 4)
  have hq0 := Real.exp_pos (-x)
  have hq1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : Real.exp (-2*x) = Real.exp (-x)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have ha : 1 - Real.exp (-x) ≠ 0 := by linarith
  have hb : 1 - Real.exp (-x)^2 ≠ 0 := by nlinarith
  have hd : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hvalue : x * (Real.exp (-1*x) / (1-Real.exp (-1*x))^2) -
      4 * (x * (Real.exp (-2*x) / (1-Real.exp (-2*x))^2)) = G x := by
    simp only [neg_one_mul, he]
    unfold G
    field_simp [ha, hb, hd]
    ring
  have hs : HasSum (fun n : ℕ => f (((n : ℝ)+1)*x))
      (x * (Real.exp (-1*x)/(1-Real.exp (-1*x))^2) -
        4 * (x * (Real.exp (-2*x)/(1-Real.exp (-2*x))^2))) := hsum
  rw [hvalue] at hs
  exact hs.tsum_eq

lemma G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  unfold G
  positivity

lemma G_le {x : ℝ} (hx : 0 < x) : G x ≤ term 1 x := by
  have he := Real.exp_pos (-x)
  have hd : 1 ≤ (1 + Real.exp (-x))^2 := by nlinarith
  unfold G term
  simp only [neg_one_mul]
  exact div_le_self (by positivity) hd

lemma integrable_G : IntegrableOn G (Ioi (0 : ℝ)) := by
  have hc : Continuous G := by
    apply (continuous_id.mul (Real.continuous_exp.comp continuous_id.neg)).div
      ((continuous_const.add (Real.continuous_exp.comp continuous_id.neg)).pow 2)
    intro x
    change (1 + Real.exp (-x))^2 ≠ 0
    positivity
  exact integrable_one.mono' hc.aestronglyMeasurable
    (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (G_pos hx)]
        exact G_le hx)

lemma integral_G_pos : 0 < ∫ x in Ioi (0 : ℝ), G x := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] G := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    exact (G_pos hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg integrable_G).2
  have heq : Function.support G ∩ Ioi (0 : ℝ) = Ioi 0 := by
    apply inter_eq_right.mpr
    intro x hx
    exact (G_pos hx).ne'
  rw [heq, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end D7Poisson287569


namespace D7Poisson287569

theorem whole :
    ¬ (∀ h : ℝ → ℝ,
      (∀ m : ℕ, h =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ)))) →
      (∃ a : ℝ, 0 < a ∧ h =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ a)) →
      IntegrableOn h (Ioi 0) →
      (∫ x in Ioi 0, h x) = 0 →
      (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, h (((n : ℝ) + 1) * x)) =
        (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), h (((n : ℝ) + 1) * x)) ∧
      (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), h (((n : ℝ) + 1) * x)) = 0) := by
  intro h
  have hh := h f rapid near_zero integrable_f integral_f
  have hzero := hh.1.trans hh.2
  have hEq : (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, f (((n : ℝ)+1)*x)) =
      ∫ x in Ioi (0 : ℝ), G x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => sum_formula hx)
  rw [hEq] at hzero
  exact (ne_of_gt integral_G_pos) hzero

end D7Poisson287569


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287569.main) := D7Poisson287569.whole
