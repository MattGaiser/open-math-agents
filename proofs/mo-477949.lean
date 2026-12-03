import OMAStatements.S_mo_477949
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace D8Clustering
open OMA.S_mo_477949

lemma whole (g B p : ℕ) (hB : 0 < B)
    (x : Fin (g*B) → Fin p → ℝ) (w : Fin p → ℝ)
    (e : Fin g × Fin B ≃ Fin (g*B)) :
    cost x w e = ∑ i : Fin (g*B), ∑ j : Fin p, w j*x i j := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  calc
    cost x w e = ∑ s : Fin g, ∑ j : Fin p, w j * (∑ k : Fin B, x (e (s,k)) j) := by
      unfold cost
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
      <;> ring
    _ = ∑ s : Fin g, ∑ k : Fin B, ∑ j : Fin p, w j*x (e (s,k)) j := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i : Fin (g*B), ∑ j : Fin p, w j*x i j := by
      calc
        _ = ∑ z : Fin g × Fin B, ∑ j : Fin p, w j*x (e z) j :=
          (Fintype.sum_prod_type _).symm
        _ = _ := e.sum_comp (fun i => ∑ j : Fin p, w j*x i j)
end D8Clustering

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  exact D8Clustering.whole
