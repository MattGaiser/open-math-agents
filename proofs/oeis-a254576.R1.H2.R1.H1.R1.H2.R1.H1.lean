import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1

private theorem smallTotient :
    ∀ i : Fin 50, (6 * i.val + 5).Prime →
      6 * i.val + 4 < (6 * i.val + 3).totient * 4 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p c hp hprime hc _ hd _ he
  have htwo := hprime.two_le
  have hodd := hprime.mod_two_eq_one_iff_ne_two.mpr (by
    intro h
    subst p
    rw [show 2 - 2 = 0 by decide] at he
    rw [Nat.totient_zero, zero_mul] at he
    exact (by decide : 2 - 1 ≠ 0) he)
  obtain ⟨t, ht⟩ := hd
  have hform : p = 6 * (p / 6) + 5 := by omega
  let i : Fin 50 := ⟨p / 6, by omega⟩
  have hpi : p = 6 * i.val + 5 := hform
  have hlt := smallTotient i (hpi ▸ hprime)
  rw [hpi, show 6 * i.val + 5 - 2 = 6 * i.val + 3 by omega,
    show 6 * i.val + 5 - 1 = 6 * i.val + 4 by omega] at he
  exact hlt.not_ge (he.trans_ge (Nat.mul_le_mul_left _ hc))
