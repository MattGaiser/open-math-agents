import OMAStatements.S_mo_332026

namespace D8TriangleContraction
open OMA.S_mo_332026

noncomputable def lin : E →ₗ[ℝ] E where
  toFun x := !₂[(5/16:ℝ)*x 0,x 1]
  map_add' x y := by ext i;fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i;fin_cases i <;> simp [mul_assoc,mul_comm,mul_left_comm]

lemma lipschitz : LipschitzWith 1 lin := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,← map_sub]
  have hs : ‖lin (x-y)‖^2 ≤ ‖x-y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two,lin,LinearMap.coe_mk,AddHom.coe_mk]
    simp
    nlinarith [sq_nonneg ((x-y) 0)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

lemma vertices : lin A=A' ∧ lin B=B' ∧ lin C=C' := by
  constructor
  · ext i;fin_cases i <;> norm_num [lin,A,A']
  constructor
  · ext i;fin_cases i <;> norm_num [lin,B,B']
  · ext i;fin_cases i <;> norm_num [lin,C,C']

lemma lengths : l=![20,20,32] ∧ l'=![13,13,10] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [l,l',A,B,C,A',B',C',EuclideanSpace.dist_eq,Fin.sum_univ_two,
      Matrix.cons_val_two,Real.dist_eq]

lemma whole :
    (∃ f : E → E,LipschitzWith 1 f ∧ f A=A' ∧ f B=B' ∧ f C=C' ∧
      f '' segment ℝ A B=segment ℝ A' B' ∧
      f '' segment ℝ B C=segment ℝ B' C' ∧
      f '' segment ℝ C A=segment ℝ C' A') ∧
    ∀ σ : Equiv.Perm (Fin 3),∃ i j k : Fin 3,i≠j ∧ j≠k ∧ i≠k ∧
      l i+l j-l k < l' (σ i)+l' (σ j)-l' (σ k) := by
  constructor
  · refine ⟨lin,lipschitz,vertices.1,vertices.2.1,vertices.2.2,?_,?_,?_⟩
    · rw [← vertices.1,← vertices.2.1]
      exact image_segment ℝ lin.toAffineMap A B
    · rw [← vertices.2.1,← vertices.2.2]
      exact image_segment ℝ lin.toAffineMap B C
    · rw [← vertices.2.2,← vertices.1]
      exact image_segment ℝ lin.toAffineMap C A
  · intro σ
    refine ⟨0,1,2,by decide,by decide,by decide,?_⟩
    have hs : ∑ i : Fin 3,l' (σ i)=36 := by
      rw [Equiv.sum_comp σ l',lengths.2]
      norm_num [Fin.sum_univ_three,Matrix.cons_val_two]
    rw [Fin.sum_univ_three] at hs
    have hb (i : Fin 3) : l' i ≤ 13 := by
      rw [lengths.2]
      fin_cases i <;> norm_num [Matrix.cons_val_two]
    rw [lengths.1]
    norm_num [Matrix.cons_val_two]
    linarith [hb (σ 2)]

end D8TriangleContraction

theorem OMA.solution : type_of% @OMA.S_mo_332026.main := D8TriangleContraction.whole
