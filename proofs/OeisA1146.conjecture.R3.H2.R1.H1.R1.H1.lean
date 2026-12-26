import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1

private theorem smallDivisors : ∀ k : Fin 301, 1 < k.val →
    k.val ^ 4 - 1 ∣ 2 ^ k.val - 1 → k.val = 16 ∨ k.val = 256 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro k q bound lower dvd _ _ notCoprime
  have h := smallDivisors ⟨k, Nat.lt_succ_of_le bound⟩ lower dvd
  have oddPart : ordCompl[2] k = 1 := by
    rcases h with rfl | rfl
    · exact Nat.ordCompl_self_pow (k := 4) Nat.prime_two
    · exact Nat.ordCompl_self_pow (k := 8) Nat.prime_two
  exact (notCoprime (by rw [oddPart]; exact Nat.coprime_one_left _)).elim
