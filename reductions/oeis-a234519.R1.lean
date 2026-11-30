import OMAStatements.S_oeis_a234519

/-!
Bound the radical of the larger divisor sum in an ordered collision, then split
according to whether its prime support contains a prime above 1500 other than
65537.
-/
namespace OMA.R_oeis_a234519_R1
open Finset OMA.S_oeis_a234519

def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072

def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      p ≤ 1500 ∨ p = 65537) → False

def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      1500 < p ∧ p ≠ 65537) → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a234519.main := by
  intro h1 h2 h3
  have no_ordered : ∀ m n : ℕ, 0 < m → m < n → k m = k n → False := by
    intro m n hm hmn heq
    have hb := h1 m n hm hmn heq
    by_cases hlarge : ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
        1500 < p ∧ p ≠ 65537
    · exact h3 m n hm hmn heq hb hlarge
    · have hsmall : ∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
          p ≤ 1500 ∨ p = 65537 := by
        intro p hp
        by_cases hle : p ≤ 1500
        · exact Or.inl hle
        · by_cases heq : p = 65537
          · exact Or.inr heq
          · exact False.elim (hlarge ⟨p, hp, by omega, heq⟩)
      exact h2 m n hm hmn heq hb hsmall
  intro m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (no_ordered m n hm h heq)
  · exact h
  · exact False.elim (no_ordered n m hn h heq.symm)

end OMA.R_oeis_a234519_R1
