import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1.H1 :=
  fun _ hu hl => (Nat.not_le_of_gt (by decide : 300 < 10 ^ 98) (hl.trans hu)).elim
