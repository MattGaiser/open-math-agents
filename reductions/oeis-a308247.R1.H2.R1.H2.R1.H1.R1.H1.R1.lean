import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1

/-!
Source https://oeis.org/A308247
Partition the interval by multiples of the wheel period 2310. Each block
uses the same 480 possible residues. This keeps the four independent
certificates small enough for the kernel. The parent covers the first
quarter of the 23-smooth difference search.
-/

namespace OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ d : ℕ, 0 < d → d < 629130 → 0 ≤ d → d < 159390 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y+d ∧ x ≤ 4096*2516509

def H2 : Prop := ∀ d : ℕ, 0 < d → d < 629130 → 159390 ≤ d → d < 318780 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y+d ∧ x ≤ 4096*2516509

def H3 : Prop := ∀ d : ℕ, 0 < d → d < 629130 → 318780 ≤ d → d < 478170 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y+d ∧ x ≤ 4096*2516509

def H4 : Prop := ∀ d : ℕ, 0 < d → d < 629130 → 478170 ≤ d → d < 630630 →
    (∀ p < 24, Nat.Prime p → ¬ p ∣ d) →
    ∃ x ∈ Nat.smoothNumbers 24, ∃ y ∈ Nat.smoothNumbers 24, x = y+d ∧ x ≤ 4096*2516509

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 d hd hu hr
  by_cases h1a : d < 159390
  · exact h1 d hd hu (by omega) h1a hr
  by_cases h2a : d < 318780
  · exact h2 d hd hu (by omega) h2a hr
  by_cases h3a : d < 478170
  · exact h3 d hd hu (by omega) h3a hr
  exact h4 d hd hu (by omega) (by omega) hr

end OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H1_R1_H1_R1
