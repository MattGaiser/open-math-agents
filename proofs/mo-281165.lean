import OMAStatements.S_mo_281165
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

open scoped Matrix BigOperators RealInnerProductSpace

namespace D8Block

variable {N : Type*} [Fintype N] [DecidableEq N]

noncomputable def form (S : Matrix N N ℝ) (x : N → ℝ) : ℝ := x ⬝ᵥ (S *ᵥ x)

lemma orthodiag {S : Matrix N N ℝ} (hS : S.IsHermitian) :
    ∃ U : Matrix N N ℝ, U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      S = U * Matrix.diagonal hS.eigenvalues * U.transpose := by
  let Q := hS.eigenvectorUnitary
  refine ⟨Q, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self Q
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self Q
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, Q] using hS.spectral_theorem

lemma orth_norm (U : Matrix N N ℝ) (hU : U * U.transpose = 1) (x : N → ℝ) :
    (U.transpose *ᵥ x) ⬝ᵥ (U.transpose *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma spectral_bounds {S : Matrix N N ℝ} (hS : S.IsHermitian) (m M : ℝ)
    (hm : ∀ i, m ≤ hS.eigenvalues i) (hM : ∀ i, hS.eigenvalues i ≤ M) (x : N → ℝ) :
    m * (x ⬝ᵥ x) ≤ form S x ∧ form S x ≤ M * (x ⬝ᵥ x) := by
  obtain ⟨U, hUU, _, hdiag⟩ := orthodiag hS
  let w := U.transpose *ᵥ x
  have hn : w ⬝ᵥ w = x ⬝ᵥ x := orth_norm U hUU x
  have hform : form S x = ∑ i, hS.eigenvalues i * (w i) ^ 2 := by
    unfold form
    conv_lhs => rw [hdiag]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [w, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_assoc, mul_left_comm, mul_comm]
  rw [hform, ← hn]
  simp only [dotProduct, ← Finset.mul_sum]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i), mul_nonneg (sub_nonneg.mpr (hm i)) (sq_nonneg (w i))]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i), mul_nonneg (sub_nonneg.mpr (hM i)) (sq_nonneg (w i))]


def block {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  A.submatrix (fun a => (i, a)) (fun b => (j, b))

noncomputable def leastGain {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {r | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖}

noncomputable def condensed {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then leastGain (block A i i)
    else ‖(block A i j).toEuclideanLin.toContinuousLinearMap‖

lemma gain_eigen {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) (i : Fin d) :
    leastGain B ≤ hB.isHermitian.eigenvalues i := by
  have hbdd : BddBelow {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 ∧ r = ‖B.toEuclideanLin x‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact norm_nonneg _
  apply csInf_le hbdd
  let v := hB.isHermitian.eigenvectorBasis i
  have heig : B.toEuclideanLin v = hB.isHermitian.eigenvalues i • v := by
    ext j
    simpa [Matrix.toEuclideanLin_apply] using congrFun (hB.isHermitian.mulVec_eigenvectorBasis i) j
  refine ⟨v, hB.isHermitian.eigenvectorBasis.norm_eq_one i, ?_⟩
  rw [heig, norm_smul, hB.isHermitian.eigenvectorBasis.norm_eq_one i, mul_one]
  exact (Real.norm_of_nonneg (hB.eigenvalues_nonneg i)).symm

lemma inner_matrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (B.toEuclideanLin y) = (x : Fin d → ℝ) ⬝ᵥ (B *ᵥ (y : Fin d → ℝ)) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanLin_apply, dotProduct_comm]

lemma norm_sq_dot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = (x : Fin d → ℝ) ⬝ᵥ (x : Fin d → ℝ) := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using (real_inner_self_eq_norm_sq x).symm

lemma diagonal_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) : leastGain B * ‖x‖ ^ 2 ≤ inner ℝ x (B.toEuclideanLin x) := by
  let M := sSup (Set.range hB.isHermitian.eigenvalues)
  have hM : ∀ i, hB.isHermitian.eigenvalues i ≤ M := by
    intro i
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have h := (spectral_bounds hB.isHermitian (leastGain B) M (gain_eigen hB) hM (x : Fin d → ℝ)).1
  simpa only [norm_sq_dot, inner_matrix, form] using h

lemma cross_bound {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    -‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖y‖ ≤ inner ℝ x (B.toEuclideanLin y) := by
  have hinner := abs_real_inner_le_norm x (B.toEuclideanLin y)
  have hop := B.toEuclideanLin.toContinuousLinearMap.le_opNorm y
  have hnorm : ‖x‖ * ‖B.toEuclideanLin y‖ ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ * ‖y‖ := by
    have h := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    simpa only [LinearMap.coe_toContinuousLinearMap', mul_assoc, mul_left_comm, mul_comm] using h
  have h := hinner.trans hnorm
  simpa only [neg_mul] using (neg_le_of_abs_le h)




noncomputable def chunk {n d : ℕ} (x : Fin n × Fin d → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun a => x (i, a))

lemma block_form {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) :
    form A x = ∑ i, ∑ j, inner ℝ (chunk x i) ((block A i j).toEuclideanLin (chunk x j)) := by
  simp only [inner_matrix, form, chunk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.mul_sum, block, Matrix.submatrix_apply]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

noncomputable def sign {n : ℕ} (side : Fin n → Bool) (i : Fin n) : ℝ :=
  if side i then 1 else -1

lemma comparison_entry {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
    (side : Fin n → Bool)
    (hs : ∀ i j, i ≠ j → side i = side j → block A i j = 0) (i j : Fin n) :
    ((Matrix.diagonal (sign side)).transpose * condensed A * Matrix.diagonal (sign side)) i j =
      if i = j then leastGain (block A i i)
      else -‖(block A i j).toEuclideanLin.toContinuousLinearMap‖ := by
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst j
    simp only [condensed, if_pos rfl, sign]
    cases h : side i <;> simp
  · by_cases hside : side i = side j
    · have hb := hs i j hij hside
      simp [condensed, hij, hb]
    · simp only [condensed, if_neg hij, sign]
      cases hi : side i <;> cases hj : side j <;> simp_all

lemma whole : ∀ (n d : ℕ) (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (side : Fin n → Bool),
      A.IsHermitian →
      (∀ i, (block A i i).PosSemidef) →
      (∀ i j, i ≠ j → side i = side j → block A i j = 0) →
      (condensed A).PosSemidef → A.PosSemidef := by
  intro n d A side hA hdiag hs hcond
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro x
  change 0 ≤ form A x
  let r : Fin n → ℝ := fun i => ‖chunk x i‖
  let D := Matrix.diagonal (sign side)
  have hc : (D.transpose * condensed A * D).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hcond.conjTranspose_mul_mul_same D
  have hn : 0 ≤ form (D.transpose * condensed A * D) r := by
    simpa only [star_trivial, form] using hc.dotProduct_mulVec_nonneg r
  have hb : form (D.transpose * condensed A * D) r ≤ form A x := by
    rw [block_form]
    simp only [form, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    change r i * ((D.transpose * condensed A * D) i j * r j) ≤ _
    rw [comparison_entry A side hs i j]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      have h := diagonal_bound (hdiag i) (chunk x i)
      dsimp [r]
      nlinarith
    · rw [if_neg hij]
      have h := cross_bound (block A i j) (chunk x i) (chunk x j)
      dsimp [r]
      nlinarith
  exact hn.trans hb

end D8Block


theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  exact D8Block.whole
