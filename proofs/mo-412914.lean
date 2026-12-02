import OMAStatements.S_mo_412914

namespace OMA.S_mo_412914

theorem whole : ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (c : ℝ),
    (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n =
    -((∑ k, (x k - (∑ j, x j) / n)^2) / n) ∧
    (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n ≤ 0 := by
  intro n hn x c
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hs : (∑ j, (c - x j)) = (n : ℝ) * c - ∑ j, x j := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  have hc (k : Fin n) : (c - x k) - (∑ j, (c - x j)) / n =
      -(x k - (∑ j, x j) / n) := by
    rw [hs]
    field_simp
    <;> ring
  have he : (∑ k, (x k - (∑ j, x j) / n) *
      ((c - x k) - (∑ j, (c - x j)) / n)) / n =
      -((∑ k, (x k - (∑ j, x j) / n)^2) / n) := by
    simp_rw [hc, mul_neg, ← pow_two]
    rw [Finset.sum_neg_distrib, neg_div]
  refine ⟨he, ?_⟩
  rw [he]
  exact neg_nonpos.mpr (div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg n))

end OMA.S_mo_412914

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := OMA.S_mo_412914.whole
