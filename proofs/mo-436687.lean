import OMAStatements.S_mo_436687
namespace D8Width
open MvPolynomial
abbrev P := MvPolynomial (Fin 1) ℚ
noncomputable def c : Matrix (Fin 3) (Fin 1) P := fun i _ => if i=0 then 1 else if i=1 then X 0 ^ 2 else 0
lemma bound : ∀ i : Fin 3, ∀ j : Fin 1, degreeOf j (c i 0) < 3 := by
  intro i j
  apply lt_of_le_of_lt (degreeOf_le_totalDegree _ _)
  fin_cases i <;> simp [c, totalDegree_X_pow]
lemma impossible (r : ℕ) (hr : r ≤ 1) (a : Matrix (Fin 3) (Fin r) P)
    (b : Matrix (Fin r) (Fin 1) P) (he : a*b=c) (ha : ∀ i j, (a i j).totalDegree ≤ 1) : False := by
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 1) P => M 0 0) he
  have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 1) P => M 1 0) he
  interval_cases r
  · simpa [Matrix.mul_apply,c] using h00
  · have hp : a 0 0 * b 0 0 = 1 := by simpa [Matrix.mul_apply,c] using h00
    have hq : a 1 0 * b 0 0 = (X (0 : Fin 1) : P)^2 := by
      simpa [Matrix.mul_apply,c] using h10
    have hb : b 0 0 ≠ 0 := by intro hz; simp [hz] at hp
    have hpa : a 0 0 ≠ 0 := by intro hz; simp [hz] at hp
    have hqa : a 1 0 ≠ 0 := by
      intro hz
      have hbad : (X (0 : Fin 1) : P)^2 = 0 := by simpa [hz] using hq.symm
      exact (pow_ne_zero 2 (MvPolynomial.X_ne_zero _)) hbad
    have hd0 := congrArg MvPolynomial.totalDegree hp
    rw [totalDegree_mul_of_isDomain hpa hb, totalDegree_one] at hd0
    have hd1 := congrArg MvPolynomial.totalDegree hq
    rw [totalDegree_mul_of_isDomain hqa hb, totalDegree_X_pow] at hd1
    have hh := ha 1 0
    omega
end D8Width

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := by
  intro h
  obtain ⟨r,hr,a,b,he,ha⟩ := h ℚ 3 1 (by decide) D8Width.c D8Width.bound
  exact D8Width.impossible r hr a b he ha
