import OMAReductions.R_oeis_a092938_R1_H2_R2_H1_R1

private theorem boundedWitness :
    ∀ i : Fin 50, let q := 6 * i.val + 5
      q.Prime → ¬ (2 * q - 3).Prime →
      ∃ p : Fin 24, p.val < q ∧ p.val.Prime ∧ q < (2 * q - p.val).minFac ^ 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R2_H1_R1.H1 := by
  intro q hq hp hm hn
  let i : Fin 50 := ⟨q / 6, by omega⟩
  have h : q = 6 * i.val + 5 := by
    change q = 6 * (q / 6) + 5
    omega
  rw [h] at hp hn ⊢
  obtain ⟨p, hlt, hprime, hmin⟩ := boundedWitness i hp hn
  exact ⟨p.val, hlt, hprime, hmin⟩
