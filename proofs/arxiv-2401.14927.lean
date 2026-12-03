import OMAStatements.S_arxiv_2401_14927

/-!
Paired arcs give a binomial determinant polynomial with nonnegative scalar.
Source: Elena S.Hafner,Karola Meszaros,Alexander Vidinas,
On the Alexander polynomial of special alternating links,
https://arxiv.org/abs/2401.14927, https://doi.org/10.48550/arXiv.2401.14927,
v3 Section5Lemma5.1/Proposition5.2. Cited as a preprint; author CV lists it
to appear in Electronic Journal of Combinatorics, final journal metadata unverified.
The source supplies the symmetry/factorization idea. The PSD/coefficient argument
and all Lean code are authored here; no external target code or merged proof is used.
This is the paired-arc special case, not general Eulerian or Fox log-concavity.
-/

namespace OwnGraphPoly
open OMA.S_arxiv_2401_14927 Polynomial

lemma lap_psd {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    (OMA.S_arxiv_2401_14927.reducedLaplacian a).PosSemidef := by
  have hd : (Matrix.diagonal (fun e => (a e : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun e => Nat.cast_nonneg (a e))
  simpa only [OMA.S_arxiv_2401_14927.reducedLaplacian, Matrix.conjTranspose_eq_transpose_of_trivial]
    using hd.mul_mul_conjTranspose_same (OMA.S_arxiv_2401_14927.incidence n)

lemma lap_transpose {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    (OMA.S_arxiv_2401_14927.reducedLaplacian a).transpose = OMA.S_arxiv_2401_14927.reducedLaplacian a := by
  simp only [OMA.S_arxiv_2401_14927.reducedLaplacian, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma polynomial_formula {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    OMA.S_arxiv_2401_14927.graphPolynomial a = C (OMA.S_arxiv_2401_14927.reducedLaplacian a).det * (1 + X)^n := by
  let L : Matrix (Fin n) (Fin n) ℝ[X] := (OMA.S_arxiv_2401_14927.reducedLaplacian a).map C
  have ht : L.transpose = L := by
    apply Matrix.ext
    intro i j
    exact congrArg C (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (lap_transpose a))
  change (L + X • L.transpose).det = _
  rw [ht]
  have he : L + (X : ℝ[X]) • L = (1 + X : ℝ[X]) • L := by rw [add_smul, one_smul]
  rw [he, Matrix.det_smul, Fintype.card_fin]
  dsimp [L]
  have hd : ((OMA.S_arxiv_2401_14927.reducedLaplacian a).map C).det = C (OMA.S_arxiv_2401_14927.reducedLaplacian a).det :=
    (C.map_det (OMA.S_arxiv_2401_14927.reducedLaplacian a)).symm
  rw [hd]
  ring

lemma coefficient_formula {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) (k : ℕ) :
    (OMA.S_arxiv_2401_14927.graphPolynomial a).coeff k = (OMA.S_arxiv_2401_14927.reducedLaplacian a).det * (n.choose k : ℝ) := by
  rw [polynomial_formula, coeff_C_mul, coeff_one_add_X_pow]

lemma normalized_formula {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) (k : ℕ) (hk : k ≤ n) :
    OMA.S_arxiv_2401_14927.normalizedCoeff (OMA.S_arxiv_2401_14927.graphPolynomial a) n k = (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
  unfold OMA.S_arxiv_2401_14927.normalizedCoeff
  rw [coefficient_formula]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.choose_pos hk).ne')

lemma own_root : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  constructor
  · intro k _
    rw [coefficient_formula]
    exact mul_nonneg (lap_psd a).det_nonneg (Nat.cast_nonneg _)
  · intro k hk hkn
    rw [normalized_formula a (k+1) (by omega),
      normalized_formula a (k-1) (by omega), normalized_formula a k hkn.le]
    exact le_of_eq (by ring)

end OwnGraphPoly

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := OwnGraphPoly.own_root
