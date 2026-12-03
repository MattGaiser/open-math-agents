import OMAStatements.S_mo_201517
import Mathlib.Tactic

theorem D7Determinant.whole :
    ∀ (K : Type) [Field K] [CharZero K] (f : ℕ → K) (t : K) (s : ℕ → K), s 0 = 1 →
      (∀ n, 0 < n → s n = (1 / n) * ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) * f k * s (n - k)) →
        s 4 = Matrix.det !![f 1 / 4, f 2 / 4, f 3 / 4, f 4 / 4;
          -t, f 1 / 3, f 2 / 3, f 3 / 3;
          0, -t, f 1 / 2, f 2 / 2;
          0, 0, -t, f 1]  := by
  intro K _ _ f t s h0 hs
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  have h4 := hs 4 (by decide)
  have e1 : Finset.Icc 1 (1 : ℕ) = {1} := by decide
  have e2 : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have e3 : Finset.Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  have e4 : Finset.Icc 1 (4 : ℕ) = {1, 2, 3, 4} := by decide
  norm_num [e1, e2, e3, e4, h0] at h1 h2 h3 h4
  simp only [h4, h3, h2, h1, h0]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mo_201517.main := D7Determinant.whole
