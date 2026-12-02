import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
import Mathlib.Tactic.Ring

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1.H1 := by
  intro C
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 hlog) (max C 1)] with p hp
  have hC : C ≤ Real.log (p : ℝ) := (le_max_left C 1).trans hp
  have hpos : 0 < Real.log (p : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((le_max_right C 1).trans hp)
  apply (div_le_div_iff₀ (pow_pos hpos 6) (pow_pos hpos 5)).2
  calc
    C * (p : ℝ) * Real.log (p : ℝ) ^ 5 ≤
        Real.log (p : ℝ) * (p : ℝ) * Real.log (p : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg p))
        (pow_nonneg hpos.le 5)
    _ = (p : ℝ) * Real.log (p : ℝ) ^ 6 := by ring

