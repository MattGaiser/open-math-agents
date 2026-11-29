import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

open scoped Topology
open Filter Real

theorem m1_poly_exp_eventual (C c e : ℝ) (hc : 0 < c) (he : 0 < e) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, x ^ m * (C * exp (-c * x ^ e)) < 1 := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((m : ℝ) / e) c hc).comp (tendsto_rpow_atTop he)).mul_const C
  have hzero : Tendsto (fun x : ℝ => x ^ m * (C * exp (-c * x ^ e)))
      atTop (𝓝 0) := by
    have ht' : Tendsto (fun x : ℝ =>
        (x ^ e) ^ ((m : ℝ) / e) * exp (-c * x ^ e) * C) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using ht
    apply ht'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_mul hx,
      show e * ((m : ℝ) / e) = (m : ℝ) by field_simp [ne_of_gt he],
      Real.rpow_natCast]
    ring
  exact (tendsto_order.1 hzero).2 1 (by norm_num)

theorem m1_affine_power_budget (C M : ℕ) :
    ∀ᶠ n : ℕ in atTop, (4 * n + M + 4) ^ C ≤ 2 ^ n := by
  have hg := tendsto_natCast_atTop_atTop.eventually
    (m1_poly_exp_eventual (((M : ℝ) + 8) ^ C) (log 2) 1
      (log_pos (by norm_num)) (by norm_num) C)
  filter_upwards [hg, eventually_ge_atTop (1 : ℕ)] with n hbound hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : ((4 * n + M + 4 : ℕ) : ℝ) ≤ ((M : ℝ) + 8) * n := by
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) (sub_nonneg.mpr hnr)]
  have hpower : (((4 * n + M + 4 : ℕ) : ℝ)) ^ C ≤ (((M : ℝ) + 8) * n) ^ C := by
    gcongr
  have hexp : exp (-log 2 * (n : ℝ)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [show -log 2 * (n : ℝ) = -(log ((2 : ℝ) ^ n)) by rw [log_pow]; ring,
      exp_neg, exp_log (by positivity)]
  simp only [Real.rpow_one, hexp] at hbound
  have hratio : (((M : ℝ) + 8) * n) ^ C / (2 : ℝ) ^ n < 1 := by
    have heq : (((M : ℝ) + 8) * n) ^ C / (2 : ℝ) ^ n =
        (n : ℝ) ^ C * (((M : ℝ) + 8) ^ C * ((2 : ℝ) ^ n)⁻¹) := by
      rw [mul_pow, div_eq_mul_inv]
      ring
    rw [heq]
    exact hbound
  have hlt : (((M : ℝ) + 8) * n) ^ C < (2 : ℝ) ^ n :=
    (div_lt_one (by positivity)).mp hratio
  have hle := hpower.trans hlt.le
  exact_mod_cast hle

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2 := by
  intro C M
  obtain ⟨K, hK⟩ := eventually_atTop.1 (m1_affine_power_budget C M)
  filter_upwards [eventually_ge_atTop (2 ^ K), eventually_ge_atTop (1 : ℕ)] with j hj hjpos
  let n := Nat.log 2 j
  have hn : K ≤ n := Nat.le_log_of_pow_le (by norm_num) hj
  refine ⟨4 * n + M + 4, by omega, ?_, (hK n hn).trans ?_⟩
  · have hjlt : j < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    have hcube : j ^ 3 < (2 ^ (n + 1)) ^ 3 := by gcongr
    calc
      j ^ 3 + 1 ≤ (2 ^ (n + 1)) ^ 3 := by omega
      _ = 2 ^ ((n + 1) * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * n + M + 4) := by gcongr <;> omega
  · exact Nat.pow_log_le_self 2 (by omega)
