import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1

private theorem smallTotient :
    ∀ i : Fin 50, (6 * i.val + 5).Prime →
      6 * i.val + 5 - 1 < (6 * i.val + 5 - 2).totient * 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p c hp hprime hc _ hd _ he
  have htwo := hprime.two_le
  have hodd := hprime.mod_two_eq_one_iff_ne_two.mpr (by
    rintro rfl
    exact (by decide : 2 - 1 ≠ 0) (he.trans ((congrArg (· * c) Nat.totient_zero).trans (zero_mul c))))
  obtain ⟨t, ht⟩ := hd
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < 50 ∧ p = 6 * j + 5 :=
    ⟨p / 6, Nat.div_lt_of_lt_mul (by omega), by omega⟩
  exact (smallTotient ⟨j, hj⟩ hprime).not_ge (he.trans_ge (Nat.mul_le_mul_left _ hc))
