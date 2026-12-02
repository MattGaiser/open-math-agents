import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H1 := by
  intro N s K A hK hA hs hsN hcond
  let L := log (3 / ((s : ℝ) / (N : ℝ)))
  change K * L ^ A + 1 ≤ log (N : ℝ) at hcond
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsN)
  have hδpos : 0 < (s : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hs) hNpos
  have hδle : (s : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hNpos).mpr (by exact_mod_cast hsN)
  have harg : (3 : ℝ) ≤ 3 / ((s : ℝ) / (N : ℝ)) :=
    (le_div_iff₀ hδpos).mpr (by nlinarith)
  have hL3 : log 3 ≤ L := log_le_log (by norm_num) harg
  have h31 : 1 ≤ log (3 : ℝ) := by linarith [log_three_gt_d9]
  have hL1 : 1 ≤ L := h31.trans hL3
  have hLR : L ≤ L ^ A := self_le_rpow_of_one_le hL1 hA
  have hPow1 : 1 ≤ L ^ A := hL1.trans hLR
  have hKR3 : (3 : ℝ) ≤ K * L ^ A := by
    simpa using (mul_le_mul hK hPow1 (by norm_num) (by linarith))
  have hlog32 : log (32 : ℝ) < 4 := by
    have heq : log (32 : ℝ) = 5 * log 2 := by
      have h := log_pow (2 : ℝ) 5
      norm_num at h
      exact h
    rw [heq]
    linarith [log_two_lt_d9]
  have hN32 : 32 ≤ N := by
    by_contra hn
    have hle : (N : ℝ) ≤ 32 := by exact_mod_cast (show N ≤ 32 by omega)
    have hlogle := log_le_log hNpos hle
    linarith
  have hK3 : 3 * log 3 ≤ K * L ^ A :=
    mul_le_mul hK (hL3.trans hLR) (by linarith) (by linarith)
  have hlog27 : 3 * log (3 : ℝ) = log 27 := by
    have h := log_pow (3 : ℝ) 3
    norm_num at h
    exact h.symm
  have hExp : exp (-K * L ^ A) ≤ (1 : ℝ) / 27 := by
    calc
      exp (-K * L ^ A) ≤ exp (-(3 * log 3)) := exp_le_exp.mpr (by nlinarith)
      _ = 1 / 27 := by rw [hlog27, exp_neg, exp_log (by norm_num)]; norm_num
  have hnat : N ≤ (N - 1) / 2 * 27 := by omega
  have hFrac : (N : ℝ) / 27 ≤ (((N - 1) / 2 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (show (0 : ℝ) < 27 by norm_num)).mpr
    exact_mod_cast hnat
  refine ⟨hN32, ?_⟩
  change (N : ℝ) * exp (-K * L ^ A) ≤ (((N - 1) / 2 : ℕ) : ℝ)
  calc
    (N : ℝ) * exp (-K * L ^ A) ≤ (N : ℝ) * (1 / 27) :=
      mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg N)
    _ = (N : ℝ) / 27 := by ring
    _ ≤ _ := hFrac

