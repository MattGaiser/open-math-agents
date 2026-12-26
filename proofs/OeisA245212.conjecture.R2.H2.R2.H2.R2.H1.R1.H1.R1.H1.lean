import OMAReductions.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  rintro m hm ho hm' _ _ ⟨k, rfl⟩ hcard
  have hk : k < 5 := by
    by_contra! h
    exact (Nat.not_le_of_lt (show 300 < 5 ^ 4 by decide)) ((Nat.pow_le_pow_left h 4).trans hm)
  have hk' : 1 < k := by
    by_contra! h
    exact hm'.not_ge ((Nat.pow_le_pow_left h 4).trans (by decide))
  obtain ⟨t, ht⟩ := (Nat.odd_pow_iff (by decide : 4 ≠ 0)).mp ho
  have he : k = 3 := by omega
  rw [he] at hcard
  rw [Nat.primeFactors_prime_pow (by decide) Nat.prime_three, Finset.card_singleton] at hcard
  exact (Nat.not_succ_le_self 1 hcard).elim
