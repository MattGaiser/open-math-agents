import OMAStatements.S_mo_462857

/- Credit: @MattGaiser. Independent finite-Fubini first-moment proof.
Statement: @jaredwilder #108545. The CRP discovery marginals are assumed
as in the registered law; no distribution construction/asymptotics claimed. -/

/-!
# Sum of arrival times of Chinese Restaurant Process (CRP)

Source: https://mathoverflow.net/questions/462857
Credit: @jaredwilder

READING CHOICES:
- Index 0 in Fin n represents draw 1, so its arrival time is i.val + 1.
- A new species at draw i means its label differs from every earlier draw label.
- We work with the finite law of the discovery indicators, the sufficient statistic
  for the expectation asked in the question. The CRP's new-species probability is
  alpha / (alpha + i) at zero-based index i. Its first draw is new with probability 1.
- The sum over newly discovered draws is exactly the sum of their arrival times
  T_1 + ... + T_(K_n), without having to choose an ordering on the species labels.
- A finite probability mass on possible finite equality patterns represents the
  induced law of the first n CRP draws; labels use natural-number species IDs.
- This is an exact formula, not the asymptotic approximation also discussed in an answer.
-/

namespace OMA.S_mo_462857

/-- Exact expected sum of all first-occurrence arrival times for a CRP. -/
lemma whole :
    ∀ (n : ℕ) (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
      (alpha : ℝ) (weights : Ω → ℝ) (labels : Ω → Fin n → ℕ),
      IsCRPDiscoveryLaw Ω alpha weights labels →
        expectedArrivalTimeSum Ω weights labels =
          ∑ i : Fin n, (((i.val : ℝ) + 1) * (alpha / (alpha + (i.val : ℝ)))) := by
  intro n Ω _ _ alpha weights labels h
  classical
  have hnew := h.2.2.2
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hnew i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : IsNewSpecies (labels ω) i
  · simp [hc, mul_comm]
  · simp [hc]

end OMA.S_mo_462857

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := OMA.S_mo_462857.whole
