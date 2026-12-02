import OMAStatements.S_mo_422539

namespace D8Triangular
open OMA.S_mo_422539 MvPolynomial
lemma substitution (a : ℕ → ℂ) (n : ℕ) : bind₁ (triangular a) (triangular a n)=X n := by
  cases n with
  | zero => simp [triangular]
  | succ n =>
      simp only [triangular,map_sub,map_mul,map_pow,bind₁_C_right,bind₁_X_right]
      abel
lemma degree (a : ℕ → ℂ) (n : ℕ) : (triangular a n).totalDegree ≤ n+1 := by
  cases n with
  | zero => simp [triangular]
  | succ n =>
      change (C (a n) * (X (0 : ℕ))^(n+2) - X (n+1)).totalDegree ≤ n+2
      have hc : (C (a n) * (X (0 : ℕ) : MvPolynomial ℕ ℂ)^(n+2)).totalDegree ≤ n+2 := by
        simpa only [totalDegree_C,totalDegree_X_pow,zero_add] using
          totalDegree_mul (C (a n)) ((X (0 : ℕ) : MvPolynomial ℕ ℂ)^(n+2))
      have hx : (X (n+1) : MvPolynomial ℕ ℂ).totalDegree ≤ n+2 := by simp
      exact (totalDegree_sub _ _).trans (max_le hc hx)
lemma variables_bound (a : ℕ → ℂ) (n : ℕ) : ∀ j ∈ (triangular a n).vars,j ≤ n := by
  classical
  cases n with
  | zero => simp [triangular]
  | succ n =>
      intro j hj
      change j ∈ (C (a n)*(X (0 : ℕ))^(n+2)-X (n+1)).vars at hj
      have hh := (vars_sub_subset (p := C (a n)*(X (0 : ℕ))^(n+2)) (q := X (n+1))) hj
      rcases Finset.mem_union.mp hh with hh | hh
      · rcases Finset.mem_union.mp (vars_mul _ _ hh) with hh | hh
        · simp at hh
        · have hx := vars_pow (X (0 : ℕ) : MvPolynomial ℕ ℂ) (n+2) hh
          simp only [vars_X,Finset.mem_singleton] at hx
          omega
      · simp only [vars_X,Finset.mem_singleton] at hh
        omega
lemma homogeneous (a : ℕ → ℂ) (n : ℕ) :
    IsWeightedHomogeneous (fun j : ℕ => j+1) (triangular a n) (n+1) := by
  cases n with
  | zero => exact isWeightedHomogeneous_X ℂ (fun j : ℕ => j+1) 0
  | succ n =>
      have hp : IsWeightedHomogeneous (fun j : ℕ => j+1)
          ((X (0 : ℕ) : MvPolynomial ℕ ℂ)^(n+2)) (n+2) := by
        simpa using (isWeightedHomogeneous_X ℂ (fun j : ℕ => j+1) 0).pow (n+2)
      exact (hp.C_mul (a n)).sub (isWeightedHomogeneous_X ℂ (fun j : ℕ => j+1) (n+1))
lemma nonidentity (a : ℕ → ℂ) (n : ℕ) : triangular a (n+1) ≠ X (n+1) := by
  intro he
  have hh := congrArg (eval (fun j : ℕ => if j=n+1 then (1 : ℂ) else 0)) he
  have hzero : (0 : ℕ) ≠ n+1 := by omega
  have hpow : n+2 ≠ 0 := by omega
  norm_num [triangular,hzero,hpow] at hh
lemma involutive (a : ℕ → ℂ) : Function.Involutive (bind₁ (triangular a)) := by
  intro p
  have hv : (fun i => bind₁ (triangular a) (triangular a i))=X := funext (substitution a)
  rw [bind₁_bind₁,hv,bind₁_X_left]
  rfl
lemma whole : ∀ a : ℕ → ℂ,
      (∀ n,bind₁ (triangular a) (triangular a n)=X n) ∧
      (∀ n,(triangular a n).totalDegree ≤ n+1 ∧
        (∀ j ∈ (triangular a n).vars,j ≤ n) ∧
        IsWeightedHomogeneous (fun j => j+1) (triangular a n) (n+1)) ∧
      (∀ n,triangular a (n+1) ≠ X (n+1)) ∧ Function.Involutive (bind₁ (triangular a)) := by
  intro a
  exact ⟨substitution a,fun n => ⟨degree a n,variables_bound a n,homogeneous a n⟩,
    nonidentity a,involutive a⟩
end D8Triangular

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := D8Triangular.whole
