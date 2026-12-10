import OMAStatements.S_mo_370509
import Mathlib

open OMA.S_mo_370509

noncomputable def phases (n : ℕ) : ℝ :=
  ((n : ℝ) + (if 2 ≤ n then 1 else 0) + (if 4 ≤ n then 1 else 0)) * Real.pi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370509.main) := by
  intro h
  have hinc : ∀ m n : ℕ, 1 ≤ m → m < n → phases m < phases n := by
    intro m n hm hmn
    have hc : (m : ℝ) < n := by exact_mod_cast hmn
    unfold phases
    have hp := Real.pi_pos
    split_ifs <;> nlinarith
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < phases n := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold phases
    have hp := Real.pi_pos
    split_ifs <;> positivity
  have hv := h 4 0 phases (by norm_num) hinc hpos
  have hc3 : Real.cos (3 * Real.pi) = -1 := by convert Real.cos_nat_mul_pi 3 using 1 <;> norm_num
  have hc4 : Real.cos (4 * Real.pi) = 1 := by convert Real.cos_nat_mul_pi 4 using 1 <;> norm_num
  have hc6 : Real.cos (6 * Real.pi) = 1 := by convert Real.cos_nat_mul_pi 6 using 1 <;> norm_num
  have hs3 : Real.sin (3 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 3
  have hs4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  have hs6 : Real.sin (6 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 6
  have hc3' : Real.cos (Real.pi * 3) = -1 := by simpa only [mul_comm] using hc3
  have hc4' : Real.cos (Real.pi * 4) = 1 := by simpa only [mul_comm] using hc4
  have hc6' : Real.cos (Real.pi * 6) = 1 := by simpa only [mul_comm] using hc6
  have hs3' : Real.sin (Real.pi * 3) = 0 := by simpa only [mul_comm] using hs3
  have hs4' : Real.sin (Real.pi * 4) = 0 := by simpa only [mul_comm] using hs4
  have hs6' : Real.sin (Real.pi * 6) = 0 := by simpa only [mul_comm] using hs6
  have h1 : C1 4 0 phases = 0 := by
    norm_num [C1, phases, Finset.sum_Icc_succ_top, hc3, hc4, hc6, hc3', hc4', hc6']
  have h2 : S1 4 0 phases = 0 := by
    norm_num [S1, phases, Finset.sum_Icc_succ_top, hs3, hs4, hs6, hs3', hs4', hs6']
  have h3 : C2 4 0 phases = 0 := by
    norm_num [C2, phases, Finset.sum_Icc_succ_top, hc3, hc4, hc6, hc3', hc4', hc6']
    <;> ring
  have h4 : S2 4 0 phases = 0 := by
    norm_num [S2, phases, Finset.sum_Icc_succ_top, hs3, hs4, hs6, hs3', hs4', hs6']
  exact hv h1 h2 ⟨h3, h4⟩

