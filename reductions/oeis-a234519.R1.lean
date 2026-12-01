import OMAStatements.S_oeis_a234519

/-!
Bound the radical of the larger divisor sum in an ordered collision, then split
according to whether its non-exceptional prime support exceeds 701 or 2000.
-/
namespace OMA.R_oeis_a234519_R1
open Finset OMA.S_oeis_a234519

def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 ∧
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 6 ∧
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 10 ∧
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False)

def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 6 →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 10 →
    (∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      p ≤ 701 ∨ p = 65537) → False

def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    ((∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
       p ≤ 2000 ∨ p = 65537) ∧
      ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
       701 < p ∧ p ≠ 65537) → False

def H4 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    (∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      2000 < p ∧ p ≠ 65537) → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a234519.main := by
  intro h1 h2 h3 h4
  have no_ordered : ∀ m n : ℕ, 0 < m → m < n → k m = k n → False := by
    intro m n hm hmn heq
    obtain ⟨hb, h6, h10, hscan⟩ := h1 m n hm hmn heq
    by_cases hlarge : ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
        2000 < p ∧ p ≠ 65537
    · exact h4 m n hm hmn heq hb hscan hlarge
    · have hsmall : ∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
          p ≤ 2000 ∨ p = 65537 := by
        intro p hp
        by_cases hle : p ≤ 2000
        · exact Or.inl hle
        · by_cases heq : p = 65537
          · exact Or.inr heq
          · exact False.elim (hlarge ⟨p, hp, by omega, heq⟩)
      by_cases hmid : ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
          701 < p ∧ p ≠ 65537
      · exact h3 m n hm hmn heq hb hscan ⟨hsmall, hmid⟩
      · have htiny : ∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
            p ≤ 701 ∨ p = 65537 := by
          intro p hp
          by_cases hle : p ≤ 701
          · exact Or.inl hle
          · by_cases heq : p = 65537
            · exact Or.inr heq
            · exact False.elim (hmid ⟨p, hp, by omega, heq⟩)
        exact h2 m n hm hmn heq hb hscan h6 h10 htiny
  intro m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (no_ordered m n hm h heq)
  · exact h
  · exact False.elim (no_ordered n m hn h heq.symm)

end OMA.R_oeis_a234519_R1
