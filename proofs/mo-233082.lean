import OMAStatements.S_mo_233082
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Real

open scoped Matrix BigOperators

namespace D8SPD

noncomputable def best (d : ℝ) : ℝ :=
  if 4 * d ≤ 1 then (1 + Real.sqrt (1 - 4 * d)) / 2 else Real.sqrt d

lemma best_pos (d : ℝ) (hd : 0 < d) : 0 < best d := by
  unfold best
  split_ifs with h
  · have := Real.sqrt_nonneg (1 - 4 * d)
    linarith
  · exact Real.sqrt_pos.mpr hd

lemma best_residual (d : ℝ) (hd : 0 < d) :
    best d + (best d)⁻¹ * d - 1 = max 0 (2 * Real.sqrt d - 1) := by
  have hs := Real.sq_sqrt hd.le
  have hs0 := Real.sqrt_nonneg d
  by_cases h : 4 * d ≤ 1
  · have hm : 2 * Real.sqrt d - 1 ≤ 0 := by nlinarith
    rw [max_eq_left hm]
    have hb := best_pos d hd
    have hq : (best d) ^ 2 + d - best d = 0 := by
      rw [best, if_pos h]
      nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 4 * d by linarith)]
    apply (mul_eq_zero.mp (show
      (best d + (best d)⁻¹ * d - 1) * best d = 0 from ?_)).resolve_right hb.ne'
    calc
      _ = (best d) ^ 2 + d - best d := by field_simp
      _ = 0 := hq
  · have hm : 0 ≤ 2 * Real.sqrt d - 1 := by nlinarith
    rw [best, if_neg h, max_eq_right hm]
    have hinv : (Real.sqrt d)⁻¹ * d = Real.sqrt d := by
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr hd).ne'
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_mul]
      nlinarith
    rw [hinv]
    ring

lemma scalar_lower (d y z : ℝ) (hd : 0 < d) (hy : 0 < y) (hz : 0 < z)
    (hp : 1 ≤ y * z) :
    (max 0 (2 * Real.sqrt d - 1)) ^ 2 ≤ (y + z * d - 1) ^ 2 := by
  have hs := Real.sq_sqrt hd.le
  have hroot := Real.sqrt_nonneg d
  have hprod : d ≤ y * (z * d) := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hp)]
  have hsq : (2 * Real.sqrt d) ^ 2 ≤ (y + z * d) ^ 2 := by
    nlinarith [sq_nonneg (y - z * d)]
  have hsum : 0 ≤ y + z * d := by positivity
  have hsumroot : 2 * Real.sqrt d ≤ y + z * d :=
    (sq_le_sq₀ (by positivity) hsum).mp hsq
  by_cases hl : 2 * Real.sqrt d - 1 ≤ 0
  · rw [max_eq_left hl]
    simpa using sq_nonneg (y + z * d - 1)
  · rw [max_eq_right (le_of_not_ge hl)]
    exact (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)




variable {N : Type*} [Fintype N] [DecidableEq N]

lemma orthodiag {A : Matrix N N ℝ} (hA : A.PosDef) :
    ∃ (U : Matrix N N ℝ) (d : N → ℝ), IsUnit U ∧
      U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      A = U * Matrix.diagonal d * U.transpose ∧
      U.transpose * A * U = Matrix.diagonal d ∧ ∀ i, 0 < d i := by
  let Q := hA.isHermitian.eigenvectorUnitary
  refine ⟨Q, hA.isHermitian.eigenvalues, Unitary.isUnit_coe, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self Q
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self Q
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, Q] using hA.isHermitian.spectral_theorem
  · simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def, Q] using
      hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  · exact hA.eigenvalues_pos

lemma square_factor {A : Matrix N N ℝ} (hA : A.PosDef) :
    ∃ R : Matrix N N ℝ, IsUnit R ∧ A = R * R.transpose := by
  obtain ⟨U, d, hU, _, _, hAeq, _, hd⟩ := orthodiag hA
  let S : Matrix N N ℝ := Matrix.diagonal (fun i => Real.sqrt (d i))
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i => Real.sqrt_pos.mpr (hd i))
  refine ⟨U * S, hU.mul hS.isUnit, ?_⟩
  rw [hAeq, Matrix.transpose_mul]
  have hSS : S * S.transpose = Matrix.diagonal d := by
    simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hd i).le
  calc
    U * Matrix.diagonal d * U.transpose = U * (S * S.transpose) * U.transpose := by rw [hSS]
    _ = U * S * (S.transpose * U.transpose) := by noncomm_ring

lemma simultaneous {A C : Matrix N N ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    ∃ (T : Matrix N N ℝ) (d : N → ℝ), IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ ∀ i, 0 < d i := by
  obtain ⟨R, hR, hReq⟩ := square_factor hA
  have hRC : (R.transpose * C * R).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.IsUnit.posDef_star_left_conjugate_iff hR).mpr hC
  obtain ⟨U, d, hU, hUU, _, _, hdiag, hd⟩ := orthodiag hRC
  refine ⟨R * U, d, hR.mul hU, ?_, ?_, hd⟩
  · rw [hReq, Matrix.transpose_mul]
    calc
      R * R.transpose = R * (U * U.transpose) * R.transpose := by rw [hUU]; simp
      _ = R * U * (U.transpose * R.transpose) := by noncomm_ring
  · rw [Matrix.transpose_mul]
    calc
      U.transpose * R.transpose * C * (R * U) = U.transpose * (R.transpose * C * R) * U := by noncomm_ring
      _ = Matrix.diagonal d := hdiag

lemma inverse_diag {Y : Matrix N N ℝ} (hY : Y.PosDef) (i : N) :
    1 ≤ Y i i * Y⁻¹ i i := by
  letI := hY.isUnit.invertible
  let e : N → ℝ := Pi.single i 1
  let q := Y⁻¹ *ᵥ e
  let t := Y⁻¹ i i
  have ht : 0 < t := hY.inv.diag_pos
  have hq : q i = t := by simp [q, e, t, Matrix.mulVec_single, Matrix.col]
  have hYq : Y *ᵥ q = e := by
    dsimp [q]
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have heYe : e ⬝ᵥ (Y *ᵥ e) = Y i i := by simp [e, Matrix.mulVec_single, Matrix.col]
  have heq : e ⬝ᵥ q = t := by simp [e, hq]
  have hqe : q ⬝ᵥ e = t := by rw [dotProduct_comm]; exact heq
  have hsym : Y.transpose = Y := by simpa using hY.isHermitian.eq
  have hqYe : q ⬝ᵥ (Y *ᵥ e) = 1 := by
    rw [← hsym, Matrix.dotProduct_transpose_mulVec, hYq, hee]
  have hnonneg := hY.posSemidef.dotProduct_mulVec_nonneg (t • e - q)
  have hvalue : (t • e - q) ⬝ᵥ (Y *ᵥ (t • e - q)) = t * (t * Y i i - 1) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hYq, heYe, hee, hqYe, hqe]
    ring
  have hn : 0 ≤ t * (t * Y i i - 1) := by simpa only [star_trivial, hvalue] using hnonneg
  have : 0 ≤ t * Y i i - 1 := nonneg_of_mul_nonneg_right hn ht
  dsimp [t] at this
  nlinarith




lemma diagonal_inverse (b : N → ℝ) (hb : ∀ i, b i ≠ 0) :
    (Matrix.diagonal b)⁻¹ = Matrix.diagonal (fun i => (b i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [hb i]
  · simp [Matrix.diagonal_apply, hij, Matrix.one_apply]

lemma normalized_lower (d : N → ℝ) (hd : ∀ i, 0 < d i)
    {Y : Matrix N N ℝ} (hY : Y.PosDef) :
    (∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2) ≤
      ∑ i, ∑ j, ((Y + Y⁻¹ * Matrix.diagonal d - 1) i j) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  have hdiag := scalar_lower (d i) (Y i i) (Y⁻¹ i i) (hd i)
    hY.diag_pos hY.inv.diag_pos (inverse_diag hY i)
  have hentry : (Y + Y⁻¹ * Matrix.diagonal d - 1) i i = Y i i + Y⁻¹ i i * d i - 1 := by
    simp [Matrix.mul_diagonal]
  calc
    _ ≤ ((Y + Y⁻¹ * Matrix.diagonal d - 1) i i) ^ 2 := by simpa only [hentry] using hdiag
    _ ≤ ∑ j, ((Y + Y⁻¹ * Matrix.diagonal d - 1) i j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma normalized_best (d : N → ℝ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal (best ∘ d)).PosDef ∧
      (Matrix.diagonal (best ∘ d) + (Matrix.diagonal (best ∘ d))⁻¹ * Matrix.diagonal d - 1) =
        Matrix.diagonal (fun i => max 0 (2 * Real.sqrt (d i) - 1)) := by
  refine ⟨Matrix.posDef_diagonal_iff.mpr (fun i => best_pos (d i) (hd i)), ?_⟩
  rw [diagonal_inverse (best ∘ d) (fun i => (best_pos (d i) (hd i)).ne'), Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa using best_residual (d i) (hd i)
  · simp [Matrix.diagonal_apply, h, Matrix.one_apply]

lemma diagonal_sum_squares (r : N → ℝ) :
    (∑ i, ∑ j, ((Matrix.diagonal r) i j) ^ 2) = ∑ i, (r i) ^ 2 := by
  simp [Matrix.diagonal_apply]




lemma residual_transport {A C T : Matrix N N ℝ} (d : N → ℝ)
    (hT : IsUnit T) (hA : A = T * T.transpose)
    (hC : T.transpose * C * T = Matrix.diagonal d) (X : Matrix N N ℝ) :
    T⁻¹ * (A * X + X⁻¹ * C - 1) * T =
      (T.transpose * X * T) + (T.transpose * X * T)⁻¹ * Matrix.diagonal d - 1 := by
  letI := hT.invertible
  letI := ((Matrix.isUnit_transpose T).mpr hT).invertible
  have hfirst : T⁻¹ * (A * X) * T = T.transpose * X * T := by
    rw [hA]
    simp only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hsecond : T⁻¹ * (X⁻¹ * C) * T =
      (T.transpose * X * T)⁻¹ * Matrix.diagonal d := by
    rw [← hC]
    symm
    calc
      _ = ((T⁻¹ * X⁻¹) * (T.transpose⁻¹ * T.transpose)) * C * T := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
        noncomm_ring
      _ = T⁻¹ * (X⁻¹ * C) * T := by
        rw [Matrix.inv_mul_of_invertible]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hfirst, hsecond]
  simp only [Matrix.mul_one, Matrix.inv_mul_of_invertible]

lemma congruence_inverse (T : Matrix N N ℝ) (hT : IsUnit T) (D : Matrix N N ℝ) :
    T.transpose * (T.transpose⁻¹ * D * T⁻¹) * T = D := by
  letI := hT.invertible
  letI := ((Matrix.isUnit_transpose T).mpr hT).invertible
  calc
    _ = (T.transpose * T.transpose⁻¹) * D * (T⁻¹ * T) := by noncomm_ring
    _ = D := by rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible]; simp

noncomputable def loss (A B C T : Matrix N N ℝ) : ℝ :=
  let E := T⁻¹ * (A * B + B⁻¹ * C - 1) * T
  ∑ i, ∑ j, (E i j) ^ 2

lemma whole : ∀ (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → C.PosDef →
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) ∧
      let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
      B.PosDef ∧ loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → loss A B C T ≤ loss A X C T := by
  intro n A C hA hC
  obtain ⟨T, d, hT, hTA, hTC, hd⟩ := simultaneous hA hC
  refine ⟨T, d, hT, hTA, hTC, hd, ?_⟩
  let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
  change B.PosDef ∧ loss A B C T = _ ∧ _
  have hb := normalized_best d hd
  have hB : B.PosDef := by
    have hU := Matrix.isUnit_nonsing_inv_iff.mpr hT
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mpr hb.1
  have hYB : T.transpose * B * T = Matrix.diagonal (best ∘ d) := congruence_inverse T hT _
  have hval : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    unfold loss
    rw [residual_transport d hT hTA hTC B, hYB, hb.2, diagonal_sum_squares]
  refine ⟨hB, hval, ?_⟩
  intro X hX
  rw [hval]
  have hY : (T.transpose * X * T).PosDef := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hT).mpr hX
  unfold loss
  rw [residual_transport d hT hTA hTC X]
  exact normalized_lower d hd hY

end D8SPD


-- Independent proof of the exact supplied optimizer and global minimum.
theorem OMA.solution : type_of% @OMA.S_mo_233082.main := by
  exact D8SPD.whole
