import OMAStatements.S_mo_386935
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
namespace D8Hadamard
open Matrix
lemma whole : ∀ (n : Type) [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℝ) (a b : ℝ),0 ≤ a → 0 ≤ b →
      (P-a • (1 : Matrix n n ℝ)).PosSemidef →
      (Q-b • (1 : Matrix n n ℝ)).PosSemidef →
      (Matrix.hadamard P Q-(a*b) • (1 : Matrix n n ℝ)).PosSemidef := by
  intro n _ _ P Q a b ha hb hP hQ
  have hA : (a • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul ha
  have hB : (b • (1 : Matrix n n ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hb
  have hh := ((hP.hadamard hQ).add (hP.hadamard hB)).add (hA.hadamard hQ)
  have he : Matrix.hadamard P Q-(a*b) • (1 : Matrix n n ℝ) =
      (Matrix.hadamard (P-a • 1) (Q-b • 1) + Matrix.hadamard (P-a • 1) (b • 1)) +
        Matrix.hadamard (a • 1) (Q-b • 1) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.hadamard_apply,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply_eq,mul_one]
      ring
    · simp [Matrix.sub_apply,Matrix.add_apply,Matrix.hadamard_apply,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply,hij]
  rw [he]
  exact hh
end D8Hadamard

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := D8Hadamard.whole
