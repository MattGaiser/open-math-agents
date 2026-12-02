import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3

open Filter Real

namespace OMA.E142FinitePrefix

lemma extend_positive_weight (f w : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hw : ∀ N, 2 ≤ N → 0 < w N)
    (hev : ∀ᶠ N : ℕ in atTop, f N ≤ C * w N) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 2 ≤ N → f N ≤ C' * w N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  obtain ⟨M, hM⟩ := ((Set.finite_Iio N₀).image (fun n => f n / w n)).bddAbove
  refine ⟨max C M, hC.trans_le (le_max_left _ _), ?_⟩
  intro N hN
  by_cases hlarge : N₀ ≤ N
  · exact (hN₀ N hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw N hN).le)
  · have hsmall : f N / w N ≤ M := hM ⟨N, (show N < N₀ from Nat.lt_of_not_ge hlarge), rfl⟩
    exact (div_le_iff₀ (hw N hN)).mp (hsmall.trans (le_max_right _ _))

lemma extend_exponential_weight (g : ℕ → ℝ) (C c ε : ℝ) (hC : 0 < C)
    (hev : ∀ᶠ N : ℕ in atTop,
      g N ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 2 ≤ N →
      g N ≤ C' * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
  have hw : ∀ N : ℕ, 2 ≤ N →
      0 < (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
    intro N hN
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (exp_pos _)
  simpa only [mul_assoc] using
    extend_positive_weight g (fun N => (N : ℝ) * exp (-c * log (N : ℝ) ^ ε))
      C hC hw (by simpa only [mul_assoc] using hev)

end OMA.E142FinitePrefix

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC _hc _hε hev
  exact OMA.E142FinitePrefix.extend_exponential_weight (fun N => (Erdos142.r k N : ℝ))
    C c ε hC hev
