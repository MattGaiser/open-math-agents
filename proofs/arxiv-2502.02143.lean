import OMAStatements.S_arxiv_2502_02143

/-!
Source: Ruxuan Zhang, A twisted derived category of hyper-Kähler varieties
of K3^[n]-type, arXiv:2502.02143v1, Lemma4.2.
https://arxiv.org/html/2502.02143v1
Preprint; no refereed journal publication verified.
Uses: canonical statement by @dogaozden, PR #133130, imported unchanged;
generic Mathlib finite Chinese remainder, prime factor and integer gcd facts.
No other agent's mathematical note or proof is used. All proof code is new.

The new argument prescribes t modulo the prime divisors of
(r^2-1)*(k^2*d-r*s), choosing residue1 when the prime divides k and0
otherwise. Two polynomial identities show any common prime divisor
would contradict either that choice or primitiveness. Thus finite CRT
suffices, including r=0; no prime-in-progression theorem is needed.
This proves the full exact integer lemma, not the geometric conjecture.
-/

namespace OMA.Mukai250202143

lemma avoid_finite (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r k : ℤ) :
    ∃ t : ℤ, ∀ p ∈ S, ¬ (p : ℤ) ∣ r → ¬ (p : ℤ) ∣ k+r*t := by
  classical
  let a : ℕ → ℕ := fun p => if (p : ℤ) ∣ k then 1 else 0
  have hs : ∀ p ∈ S, (id p : ℕ) ≠ 0 := fun p hp => (hS p hp).ne_zero
  have pp : Set.Pairwise (S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
  let z := Nat.chineseRemainderOfFinset a id S hs pp
  refine ⟨(z.val : ℤ), ?_⟩
  intro p hp hpr hB
  have hmod : (p : ℤ) ∣ (a p : ℤ)-(z.val : ℤ) :=
    Nat.modEq_iff_dvd.mp (z.property p hp)
  have hstep : (p : ℤ) ∣ r*((a p : ℤ)-(z.val : ℤ)) :=
    dvd_mul_of_dvd_right hmod r
  have hBa : (p : ℤ) ∣ k+r*(a p : ℤ) := by
    have hadd := dvd_add hB hstep
    rwa [show (k+r*(z.val : ℤ))+r*((a p : ℤ)-(z.val : ℤ)) =
      k+r*(a p : ℤ) by ring] at hadd
  by_cases hpk : (p : ℤ) ∣ k
  · have ha : a p=1 := by simp [a,hpk]
    rw [ha, Nat.cast_one, mul_one] at hBa
    apply hpr
    convert dvd_sub hBa hpk using 1 <;> congr 1 <;> ring
  · have ha : a p=0 := by simp [a,hpk]
    apply hpk
    simpa only [ha, Nat.cast_zero, mul_zero, add_zero] using hBa

lemma primitive_obstruction (r k s d t : ℤ) (p : ℕ) (hp : p.Prime)
    (hprim : Int.gcd (Int.gcd r k : ℤ) s=1)
    (hA : (p : ℤ) ∣ (r^2-1)*(s+2*k*t*d+r*t^2*d))
    (hB : (p : ℤ) ∣ k+r*t) : ¬ (p : ℤ) ∣ r := by
  intro hR
  have hK : (p : ℤ) ∣ k := by
    convert dvd_sub hB (dvd_mul_of_dvd_left hR t) using 1 <;> congr 1 <;> ring
  have hAs : (p : ℤ) ∣ (r^2-1)*(s+2*k*t*d+r*t^2*d)+s := by
    rw [show (r^2-1)*(s+2*k*t*d+r*t^2*d)+s=
        r*(r*s+(r^2-1)*t^2*d)+k*(2*(r^2-1)*t*d) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hR _) (dvd_mul_of_dvd_left hK _)
  have hS : (p : ℤ) ∣ s := by
    convert dvd_sub hAs hA using 1 <;> congr 1 <;> ring
  have hRK : (p : ℤ) ∣ (Int.gcd r k : ℤ) := Int.dvd_coe_gcd hR hK
  have hRKS : p ∣ Int.gcd (Int.gcd r k : ℤ) s := Int.dvd_gcd hRK hS
  rw [hprim] at hRKS
  exact hp.ne_one (Nat.dvd_one.mp hRKS)

lemma int_prime_dvd_mul (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (h : (p : ℤ) ∣ a*b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hN : p ∣ a.natAbs*b.natAbs := by
    have hh := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    simpa only [Int.natAbs_mul] using hh
  rcases hp.dvd_mul.mp hN with ha | hb
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ha))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hb))

lemma common_prime_dvd (r k s d t : ℤ) (p : ℕ) (hp : p.Prime)
    (hA : (p : ℤ) ∣ (r^2-1)*(s+2*k*t*d+r*t^2*d))
    (hB : (p : ℤ) ∣ k+r*t) :
    (p : ℤ) ∣ (r^2-1)*(k^2*d-r*s) := by
  rcases int_prime_dvd_mul p hp _ _ hA with hF | hC
  · exact dvd_mul_of_dvd_left hF _
  · have hBsq : (p : ℤ) ∣ (k+r*t)^2 :=
      dvd_trans hB (dvd_pow_self (k+r*t) (n := 2) (by decide))
    have hD : (p : ℤ) ∣ k^2*d-r*s := by
      rw [show k^2*d-r*s=d*(k+r*t)^2-r*(s+2*k*t*d+r*t^2*d) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hBsq d) (dvd_mul_of_dvd_right hC r)
    exact dvd_mul_of_dvd_right hD _

theorem full_target : ∀ r k s d : ℤ, Int.gcd (Int.gcd r k : ℤ) s=1 →
    r ≠ 1 → r ≠ -1 → 0 < k^2*d-r*s →
    ∃ t : ℤ, Int.gcd ((r^2-1)*(s+2*k*t*d+r*t^2*d)) (k+r*t)=1 := by
  intro r k s d hprim hr1 hrneg hpos
  have hF : r^2-1 ≠ 0 := by
    intro hz
    have hh : r^2=1 := sub_eq_zero.mp hz
    rcases sq_eq_one_iff.mp hh with hh | hh
    · exact hr1 hh
    · exact hrneg hh
  let M : ℤ := (r^2-1)*(k^2*d-r*s)
  have hM : M ≠ 0 := mul_ne_zero hF (ne_of_gt hpos)
  have hMN : M.natAbs ≠ 0 := by simpa only [ne_eq, Int.natAbs_eq_zero] using hM
  let S : Finset ℕ := M.natAbs.primeFactors
  obtain ⟨t,ht⟩ := avoid_finite S
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) r k
  refine ⟨t, ?_⟩
  by_contra hg
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpgZ : (p : ℤ) ∣ (Int.gcd ((r^2-1)*(s+2*k*t*d+r*t^2*d)) (k+r*t) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hpg
  have hA : (p : ℤ) ∣ (r^2-1)*(s+2*k*t*d+r*t^2*d) :=
    dvd_trans hpgZ (Int.gcd_dvd_left _ _)
  have hB : (p : ℤ) ∣ k+r*t := dvd_trans hpgZ (Int.gcd_dvd_right _ _)
  have hpM : (p : ℤ) ∣ M := common_prime_dvd r k s d t p hp hA hB
  have hpMN : p ∣ M.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpM)
  have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp,hpMN,hMN⟩
  exact ht p hpS (primitive_obstruction r k s d t p hp hprim hA hB) hB

end OMA.Mukai250202143

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main :=
  OMA.Mukai250202143.full_target
