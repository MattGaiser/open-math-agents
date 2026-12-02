import OMAStatements.S_arxiv_2609_19540

namespace D8Kraft
open OMA.S_arxiv_2609_19540
lemma whole : ∀ (A : Type) [Fintype A],∀ (ρ : List A → A → ℚ)
    (payoff : List A → ℚ) (C : ℚ),0 ≤ C → (∀ path i,0 ≤ ρ path i) →
    (∀ path,(∑ i : A,ρ path i) ≤ 1) → (∀ path,0 ≤ payoff path ∧ payoff path ≤ C) →
    ∀ n path,0 ≤ pathTotal ρ payoff n path ∧ pathTotal ρ payoff n path ≤ C := by
  intro A _ ρ payoff C hC hρ hsum hpay n
  classical
  induction n with
  | zero => exact hpay
  | succ n ih =>
      intro path
      change 0 ≤ (∑ i : A,ρ path i*pathTotal ρ payoff n (path++[i])) ∧
        (∑ i : A,ρ path i*pathTotal ρ payoff n (path++[i])) ≤ C
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hρ path i) (ih (path++[i])).1
      · calc
          (∑ i : A,ρ path i*pathTotal ρ payoff n (path++[i])) ≤ ∑ i : A,ρ path i*C :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (path++[i])).2 (hρ path i)
          _=(∑ i : A,ρ path i)*C := by rw [Finset.sum_mul]
          _ ≤ 1*C := mul_le_mul_of_nonneg_right (hsum path) hC
          _=C := one_mul C
end D8Kraft

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := D8Kraft.whole
