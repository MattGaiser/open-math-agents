import OMAStatements.S_mo_13472
import Mathlib
open NumberField
namespace OMA.Period13472
lemma whole : ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), a ≠ 0 →
    (∀ m : ℕ, 0 < m → a^m ≠ 1) → ∀ n : ℕ,
      {p : ℕ | p.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
        (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) a)^d = 1}.Finite := by
  intro K _ _ a ha0 ha n
  let B : 𝓞 K := ∏ d ∈ Finset.Icc 1 n, (a^d-1)
  have hB : B ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    exact sub_ne_zero.mpr (ha d (by have := (Finset.mem_Icc.mp hd).1; omega))
  have hNB : Algebra.norm ℤ B ≠ 0 := Algebra.norm_ne_zero_iff.mpr hB
  have hNN : (Algebra.norm ℤ B).natAbs ≠ 0 := by simpa using hNB
  have hRank : Module.finrank ℤ (𝓞 K) ≠ 0 := by
    rw [RingOfIntegers.rank]
    exact (Module.finrank_pos : 0 < Module.finrank ℚ K).ne'
  apply ((Algebra.norm ℤ B).natAbs.divisors.finite_toSet).subset
  rintro p ⟨hp,d,hdpos,hdn,hpow⟩
  have hzero : Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K)}) (a^d-1) = 0 := by
    rw [map_sub, map_pow, map_one, hpow, sub_self]
  have hdiv : (p : 𝓞 K) ∣ a^d-1 :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hpb : (p : 𝓞 K) ∣ B := hdiv.trans
    (Finset.dvd_prod_of_mem (fun d => a^d-1) (Finset.mem_Icc.mpr ⟨by omega,hdn⟩))
  have hn : (p:ℤ)^Module.finrank ℤ (𝓞 K) ∣ Algebra.norm ℤ B := by
    simpa only [Algebra.norm_natCast] using map_dvd (Algebra.norm ℤ) hpb
  have hn' : (p:ℤ) ∣ Algebra.norm ℤ B := (dvd_pow_self (p:ℤ) hRank).trans hn
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hn',hNN⟩
end OMA.Period13472

theorem OMA.solution : type_of% @OMA.S_mo_13472.main := by
  exact OMA.Period13472.whole
