import OMAStatements.S_mo_428554

namespace OMA.S_mo_428554

open MeasureTheory

theorem whole : ∀ n : ℕ,
    ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
  intro n
  have hp (k : ℕ) : (∫ x in (0 : ℝ)..1, x ^ k) = (1 : ℝ) / (k + 1 : ℕ) := by
    norm_num [integral_pow]
  calc
    (∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x)) =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, x ^ k := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      apply (div_eq_iff (show (1 : ℝ) - x ≠ 0 by linarith [hx.2])).2
      exact (geom_sum_mul_neg x n).symm
    _ = ∑ k ∈ Finset.range n, ∫ x in (0 : ℝ)..1, x ^ k :=
      intervalIntegral.integral_finsetSum (fun k _ => (continuous_id.pow k).intervalIntegrable 0 1)
    _ = ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1 : ℕ) := by simp_rw [hp]
    _ = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      apply Finset.sum_bij (fun k _ => k + 1)
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Icc] at *
        omega
      · intro k hk l hl he
        omega
      · intro k hk
        refine ⟨k - 1, ?_, ?_⟩
        · simp only [Finset.mem_range, Finset.mem_Icc] at *
          omega
        · simp only [Finset.mem_Icc] at hk
          omega
      · intro k hk
        rfl

end OMA.S_mo_428554

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := OMA.S_mo_428554.whole
