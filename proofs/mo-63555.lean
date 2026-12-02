import OMAStatements.S_mo_63555
import Mathlib
open OMA.S_mo_63555
namespace D8Cholesky
open Matrix Finset
open scoped BigOperators

lemma det_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : lower M) (hp : ∀ i,0<M i i) : IsUnit M.det := by
  apply isUnit_iff_ne_zero.mpr
  rw [Matrix.det_of_isLowerTriangular M hM]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>(hp i).ne')
lemma inv_lower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) [Invertible M]
    (hM : lower M) : lower M⁻¹ := Matrix.blockTriangular_inv_of_blockTriangular hM
lemma diag_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : lower A) (hB : lower B) (i : Fin n) : (A*B) i i=A i i*B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hk|hk
    · rw [hB hk,mul_zero]
    · rw [hA hk,zero_mul]
  · simp
lemma row_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d z c : Fin n → ℝ)
    (hA : lower A) (hdiag : ∀ i,A i i=d i)
    (hbelow : ∀ i j,j < i → A i j=z i*c j) :
    ∀ i j,A i j=(if j=i then d i else 0)+(if j < i then z i*c j else 0) := by
  intro i j
  by_cases hji : j=i
  · subst j; simp [hdiag]
  · rcases lt_or_gt_of_ne hji with hlt|hlt
    · simp [hji,hlt,hbelow i j hlt]
    · simp [hji,not_lt.mpr hlt.le,hA hlt]
lemma row_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d z c w : Fin n → ℝ)
    (he : ∀ i j,A i j=(if j=i then d i else 0)+(if j < i then z i*c j else 0)) (i : Fin n) :
    (A*ᵥw) i=d i*w i+z i*∑ k ∈ Iio i,c k*w k := by
  simp only [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  rw [Finset.mul_sum]
  simp only [← Finset.sum_filter]
  have hs : (Finset.univ.filter (fun k : Fin n=>k < i))=Finset.Iio i := by
    ext k
    simp
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  ring
lemma update_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d z c : Fin n → ℝ)
    (he : ∀ i j,A i j=(if j=i then d i else 0)+(if j < i then z i*c j else 0))
    (M : Matrix (Fin n) (Fin n) ℝ) : applyUpdate d z c M=A*M := by
  ext i j
  exact (row_mul A d z c (fun k=>M k j) he i).symm

lemma factor {n : ℕ} (L J : Matrix (Fin n) (Fin n) ℝ) [Invertible L] [Invertible J]
    (v : Fin n → ℝ) (h : L*Lᵀ=J*Jᵀ+vecMulVec v v) :
    J⁻¹*L=(L⁻¹*J)ᵀ+vecMulVec (J⁻¹*ᵥv) (L⁻¹*ᵥv) := by
  have hh:=congrArg (fun M : Matrix (Fin n) (Fin n) ℝ=>J⁻¹*M*(L⁻¹)ᵀ) h
  have hL : Lᵀ*(L⁻¹)ᵀ=1 := by rw [← Matrix.transpose_mul,Matrix.inv_mul_of_invertible,transpose_one]
  have hJ : J⁻¹*J=1 := Matrix.inv_mul_of_invertible J
  calc
    J⁻¹*L=J⁻¹*(L*Lᵀ)*(L⁻¹)ᵀ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hL,Matrix.mul_one]
    _=J⁻¹*(J*Jᵀ+vecMulVec v v)*(L⁻¹)ᵀ := hh
    _=(L⁻¹*J)ᵀ+vecMulVec (J⁻¹*ᵥv) (L⁻¹*ᵥv) := by
      simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,hJ,Matrix.one_mul,
        Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose,Matrix.transpose_mul]

end D8Cholesky

namespace D8Cholesky
open Matrix Finset
open scoped BigOperators
lemma whole : ∀ (n : ℕ) (L J D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
    lower L → lower J → (∀ i,0<L i i) → (∀ i,0<J i i) →
    L*Lᵀ=J*Jᵀ+vecMulVec v v →
    let z := J⁻¹*ᵥv
    let d := fun i=>L i i/J i i
    let S := L⁻¹*D*(L⁻¹)ᵀ
    ∃ c : Fin n → ℝ,
      (∀ i,c i=z i*(1-∑ k ∈ Iio i,c k^2)/d i) ∧
      J⁻¹*D*(J⁻¹)ᵀ=(applyUpdate d z c (applyUpdate d z c S)ᵀ)ᵀ := by
  intro n L J D v hL hJ hLp hJp hfact
  letI : Invertible L := Matrix.invertibleOfIsUnitDet L (det_unit L hL hLp)
  letI : Invertible J := Matrix.invertibleOfIsUnitDet J (det_unit J hJ hJp)
  let z := J⁻¹*ᵥv
  let d : Fin n → ℝ := fun i=>L i i/J i i
  let A := J⁻¹*L
  let c := L⁻¹*ᵥv
  have hLi : lower L⁻¹ := inv_lower L hL
  have hJi : lower J⁻¹ := inv_lower J hJ
  have hA : lower A := hJi.mul hL
  have hB : lower (L⁻¹*J) := hLi.mul hJ
  have hAL : A*L⁻¹=J⁻¹ := by
    dsimp [A]
    rw [Matrix.mul_assoc,Matrix.mul_inv_of_invertible,Matrix.mul_one]
  have hAc : A*ᵥc=z := by
    calc
      _=(A*L⁻¹)*ᵥv := Matrix.mulVec_mulVec v A L⁻¹
      _=z := by rw [hAL]
  have hjdiag : ∀ i,(J⁻¹) i i=1/J i i := by
    intro i
    apply (eq_div_iff (hJp i).ne').mpr
    have hh:=congrArg (fun M : Matrix (Fin n) (Fin n) ℝ=>M i i) (Matrix.inv_mul_of_invertible J)
    rw [diag_mul hJi hJ] at hh
    simpa using hh
  have hdiag : ∀ i,A i i=d i := by
    intro i
    dsimp [A,d]
    rw [diag_mul hJi hL,hjdiag]
    ring
  have hbelow : ∀ i j,j < i → A i j=z i*c j := by
    intro i j hij
    have hh:=congrArg (fun M : Matrix (Fin n) (Fin n) ℝ=>M i j) (factor L J v hfact)
    change A i j=(L⁻¹*J) j i+z i*c j at hh
    rw [hB hij,zero_add] at hh
    exact hh
  have he:=row_decomp A d z c hA hdiag hbelow
  refine ⟨c,?_,?_⟩
  · intro i
    have hr:=row_mul A d z c c he i
    rw [hAc] at hr
    simp only [← pow_two] at hr
    have hd : d i≠0 := ne_of_gt (div_pos (hLp i) (hJp i))
    apply (eq_div_iff hd).mpr
    nlinarith only [hr]
  · rw [update_eq A d z c he,update_eq A d z c he]
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      J⁻¹*D*(J⁻¹)ᵀ=(A*L⁻¹)*D*(A*L⁻¹)ᵀ := by rw [hAL]
      _=A*(L⁻¹*D*(L⁻¹)ᵀ)*Aᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
end D8Cholesky

theorem OMA.solution : type_of% @OMA.S_mo_63555.main := D8Cholesky.whole
