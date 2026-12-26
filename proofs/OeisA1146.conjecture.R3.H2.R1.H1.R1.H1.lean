import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1

private theorem smallDivisors :
    (List.range 301).all (fun n =>
      (2 ^ n - 1) % (n ^ 4 - 1) != 0 || n == 0 || n == 1 || n == 16 || n == 256) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro k q bound lower dvd _ _ notCoprime
  have h := List.all_eq_true.mp smallDivisors k (List.mem_range.mpr (Nat.lt_succ_of_le bound))
  have hk : k = 16 ∨ k = 256 := by
    simpa [Nat.mod_eq_zero_of_dvd dvd, show k ≠ 0 by omega, show k ≠ 1 by omega] using h
  have oddPart : ordCompl[2] k = 1 := by
    rcases hk with rfl | rfl
    · exact Nat.ordCompl_self_pow (k := 4) Nat.prime_two
    · exact Nat.ordCompl_self_pow (k := 8) Nat.prime_two
  exact (notCoprime (by rw [oddPart]; exact Nat.coprime_one_left _)).elim
