import OMAStatements.S_mo_137321

open Matrix
open OMA.S_mo_137321

namespace D7Lattice

lemma real_of_integer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℤ) (hx : feasible A b x) :
    (fun i => (x i : ℝ)) ∈ realPoints A b := by
  intro i
  have hi : ((A *ᵥ x) i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hx i
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi

lemma search_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (B : ℕ) (hB : bounds (realPoints A b) B) :
    search A b B = true ↔ ∃ x : Fin n → ℤ, feasible A b x := by
  classical
  simp only [search, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨latticePoint B w, hw⟩
  · rintro ⟨x, hx⟩
    have hb : ∀ i, |x i| ≤ (B : ℤ) := by
      intro i
      have hi := hB _ (real_of_integer A b x hx) i
      exact_mod_cast hi
    let w : Fin n → Fin (2 * B + 1) := fun i =>
      ⟨(x i + (B : ℤ)).toNat, by
        have hi := abs_le.mp (hb i)
        omega⟩
    refine ⟨w, ?_⟩
    have hw : latticePoint B w = x := by
      funext i
      change ((x i + (B : ℤ)).toNat : ℤ) - (B : ℤ) = x i
      have hi := abs_le.mp (hb i)
      omega
    simpa only [hw] using hx

lemma bounded_box {n : ℕ} (S : Set (Fin n → ℝ)) (hS : Bornology.IsBounded S) :
    ∃ B : ℕ, bounds S B := by
  obtain ⟨R, hRpos, hR⟩ := hS.exists_pos_norm_le
  obtain ⟨B, hB⟩ := exists_nat_gt R
  refine ⟨B, ?_⟩
  intro x hx i
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  exact hi.trans ((hR x hx).trans hB.le)

lemma dual_box {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (B : ℕ) (U V : Matrix (Fin n) (Fin m) ℝ)
    (hUV : ∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j)
    (hUA : U * A.map (Int.cast : ℤ → ℝ) = 1)
    (hVA : V * A.map (Int.cast : ℤ → ℝ) = -1)
    (hUb : ∀ i, (U *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ) ∧
      (V *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ)) :
    bounds (realPoints A b) B := by
  intro x hx i
  have hU : (U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i ≤
      (U *ᵥ (fun j => (b j : ℝ))) i := by
    change (∑ j, U i j * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) j) ≤
      ∑ j, U i j * (b j : ℝ)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hUV i j).1
  have hV : (V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i ≤
      (V *ᵥ (fun j => (b j : ℝ))) i := by
    change (∑ j, V i j * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) j) ≤
      ∑ j, V i j * (b j : ℝ)
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hUV i j).2
  rw [Matrix.mulVec_mulVec, hUA, Matrix.one_mulVec] at hU
  rw [Matrix.mulVec_mulVec, hVA] at hV
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hV
  apply abs_le.mpr
  constructor
  · have hi := hV.trans (hUb i).2
    linarith
  · exact hU.trans (hUb i).1

theorem whole : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  exact ⟨search_correct A b, bounded_box _, dual_box A b⟩

end D7Lattice

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := D7Lattice.whole
