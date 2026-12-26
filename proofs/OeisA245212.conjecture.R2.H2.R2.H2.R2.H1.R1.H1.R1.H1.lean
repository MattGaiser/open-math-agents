import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  rintro m hm _ _ _ _ ⟨k, rfl⟩ hcard
  have hk : k < 5 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 4
    norm_num at hpow
    omega
  rw [Nat.primeFactors_pow k (by decide : 4 ≠ 0)] at hcard
  have hsmall : k.primeFactors.card < 2 := by
    interval_cases k
    · simp
    · simp
    · simp [Nat.prime_two]
    · simp [Nat.prime_three]
    · rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
      simp
  exact (hsmall.not_ge hcard).elim
