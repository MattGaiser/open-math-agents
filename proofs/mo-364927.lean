import OMAStatements.S_mo_364927

open scoped NumberField
namespace D7Ideal

theorem whole : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨Ideal.span ({a} : Set (𝓞 K)), h, ?_, ?_, ?_⟩
      · exact Ideal.span_singleton_eq_bot.not.mpr ha
      · exact Ideal.subset_span (Set.mem_singleton a)
      · exact (Ideal.absNorm_span_singleton a).symm
  · rintro (rfl | ⟨P, hP, hP0, haP, hn⟩)
    · simpa using (Ideal.isPrime_bot : (⊥ : Ideal (𝓞 K)).IsPrime)
    · have hi : Ideal.span ({a} : Set (𝓞 K)) ≤ P :=
        (Ideal.span_singleton_le_iff_mem P).mpr haP
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hi
      have hnorm : Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))) = Ideal.absNorm P :=
        (Ideal.absNorm_span_singleton a).trans hn
      rw [hJ, map_mul] at hnorm
      have hpos : 0 < Ideal.absNorm P :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP0)
      have hunit : Ideal.absNorm J = 1 :=
        Nat.eq_of_mul_eq_mul_left hpos (by simpa only [mul_one] using hnorm)
      have htop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hunit
      have heq : Ideal.span ({a} : Set (𝓞 K)) = P := by simpa [htop] using hJ
      rw [heq]
      exact hP

end D7Ideal

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := D7Ideal.whole
