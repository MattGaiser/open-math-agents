import OMAStatements.S_oeis_a178527

namespace OMA.S_oeis_a178527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma four_counts : count ordinaryPair 589 = 27 ∧ count inSequence 593 = 28 ∧
    count sequencePair 589 = 7 ∧ count Nat.Prime 593 = 108 := by
  decide +kernel

theorem whole : ¬ (∀ x : ℕ, 107 ≤ x →
    count ordinaryPair (x-4) * count inSequence x <
      count sequencePair (x-4) * count Nat.Prime x) := by
  intro h
  have hh := h 593 (by decide)
  have hc := four_counts
  simp only [show (593:ℕ)-4=589 by decide, hc.1,hc.2.1,hc.2.2.1,hc.2.2.2] at hh
  omega
end OMA.S_oeis_a178527

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178527.main) := OMA.S_oeis_a178527.whole
