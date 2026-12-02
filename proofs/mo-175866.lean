import OMAStatements.S_mo_175866
namespace D8GramOne
open OMA.S_mo_175866 Matrix
lemma factor_iff {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    (∃ l : Fin d → ℝ,∀ i j,covariance P i j=l i*l j) ↔
      ∃ (a : Fin d → ℝ) (u : Fin n → ℝ),∀ i k,P i k=a i*u k := by
  classical
  constructor
  · rintro ⟨l,hl⟩
    by_cases hz : ∀ i,l i=0
    · refine ⟨0,0,?_⟩
      intro i k
      have hr : P i=0 := dotProduct_self_eq_zero.mp (by
        change covariance P i i=0
        rw [hl,hz i,mul_zero])
      simpa using congrFun hr k
    · push_neg at hz
      obtain ⟨j,hj⟩ := hz
      refine ⟨l,fun k => P j k/l j,?_⟩
      intro i k
      have hr : P i-(l i/l j) • P j=0 := by
        apply dotProduct_self_eq_zero.mp
        simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
        change covariance P i i-(l i/l j)*covariance P j i -
          (l i/l j)*(covariance P i j-(l i/l j)*covariance P j j)=0
        rw [hl,hl,hl,hl]
        field_simp [hj]
        <;> ring
      have hv := congrFun hr k
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hv
      calc
        P i k=(l i/l j)*P j k := sub_eq_zero.mp hv
        _=l i*(P j k/l j) := by ring
  · rintro ⟨a,u,hu⟩
    have hrow (i : Fin d) : P i=a i • u := funext (hu i)
    have hsq : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    refine ⟨fun i => a i*Real.sqrt (u ⬝ᵥ u),?_⟩
    intro i j
    unfold covariance
    rw [hrow,hrow,smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]
    calc
      a i*(a j*(u ⬝ᵥ u))=(a i*a j)*(u ⬝ᵥ u) := by ring
      _=(a i*a j)*(Real.sqrt (u ⬝ᵥ u))^2 := by rw [Real.sq_sqrt hsq]
      _=(a i*Real.sqrt (u ⬝ᵥ u))*(a j*Real.sqrt (u ⬝ᵥ u)) := by ring
lemma reconstruct {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin d) (hj : 0 < covariance P j j)
    (hl : ∃ l : Fin d → ℝ,∀ i k,covariance P i k=l i*l k) :
    ∀ i k,covariance P i k=(covariance P i j/Real.sqrt (covariance P j j))*
      (covariance P k j/Real.sqrt (covariance P j j)) := by
  obtain ⟨l,hl⟩ := hl
  intro i k
  have hminor : covariance P i j*covariance P k j=covariance P i k*covariance P j j := by
    rw [hl,hl,hl,hl]
    ring
  calc
    covariance P i k=(covariance P i k*covariance P j j)/covariance P j j :=
      (mul_div_cancel_right₀ _ (ne_of_gt hj)).symm
    _=(covariance P i j*covariance P k j)/
        (Real.sqrt (covariance P j j)*Real.sqrt (covariance P j j)) := by
      rw [Real.mul_self_sqrt (le_of_lt hj),hminor]
    _=(covariance P i j/Real.sqrt (covariance P j j))*
        (covariance P k j/Real.sqrt (covariance P j j)) := by ring
lemma whole :
    ∀ (d n : ℕ) (P : Matrix (Fin d) (Fin n) ℝ),
      ((∃ l : Fin d → ℝ,∀ i j,covariance P i j=l i*l j) ↔
        ∃ (a : Fin d → ℝ) (u : Fin n → ℝ),∀ i k,P i k=a i*u k) ∧
      (∀ j,0 < covariance P j j →
        (∃ l : Fin d → ℝ,∀ i k,covariance P i k=l i*l k) →
        ∀ i k,covariance P i k=(covariance P i j/Real.sqrt (covariance P j j))*
          (covariance P k j/Real.sqrt (covariance P j j))) := by
  intro d n P
  exact ⟨factor_iff P,reconstruct P⟩
end D8GramOne

theorem OMA.solution : type_of% @OMA.S_mo_175866.main := D8GramOne.whole
