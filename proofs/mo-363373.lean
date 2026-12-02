import OMAStatements.S_mo_363373
import Mathlib

namespace D8A5
open Polynomial
lemma fifth_order_trivial (A : Matrix (Fin 3) (Fin 3) ℚ) (hA : A^5=1) : A=1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdeg : (minpoly ℚ A).natDegree≤3 := by
    simpa using natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A) (Matrix.charpoly_monic A).ne_zero
  have hmin : minpoly ℚ A≠0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by decide)
  have hnot : ¬ cyclotomic 5 ℚ ∣ minpoly ℚ A := by
    intro h
    have hh := natDegree_le_of_dvd h hmin
    rw [natDegree_cyclotomic] at hh
    have hphi : Nat.totient 5=4 := by decide
    rw [hphi] at hh
    omega
  have hcop : IsCoprime (minpoly ℚ A) (cyclotomic 5 ℚ) :=
    (hirr.coprime_iff_not_dvd.mpr hnot).symm
  have heval : aeval A (X^5-1 : ℚ[X])=0 := by simp [hA]
  have hdiv : minpoly ℚ A ∣ cyclotomic 5 ℚ * (X-1) := by
    rw [cyclotomic_prime_mul_X_sub_one]
    exact minpoly.dvd ℚ A heval
  obtain ⟨q,hq⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hz : aeval A (X-1 : ℚ[X])=0 := by rw [hq,map_mul,minpoly.aeval,zero_mul]
  have hz' : A-1=0 := by simpa using hz
  exact sub_eq_zero.mp hz'

abbrev cycleFive : alternatingGroup (Fin 5) :=
  ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n:=2)⟩
lemma cycleFive_pow : cycleFive^5=1 := by decide
lemma cycleFive_ne : cycleFive≠1 := by decide

lemma whole : ¬ ∃ f : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 3) ℤ,
    Function.Injective f := by
  rintro ⟨f,hf⟩
  let g := f cycleFive
  have hg : g^5=1 := by dsimp [g]; rw [← map_pow,cycleFive_pow,map_one]
  let φ : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hv : g.val^5=1 := by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hg
  have hQ : (φ g.val)^5=1 := by simpa only [map_pow,map_one] using congrArg φ hv
  have hQeq : φ g.val=1 := fifth_order_trivial _ hQ
  have hQeq' : φ g.val=φ 1 := by simpa using hQeq
  have hval : g.val=1 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M i j) hQeq'
    change (g.val i j : ℚ)=((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℚ) at hh
    exact_mod_cast hh
  have hg1 : g=1 := Units.ext hval
  exact cycleFive_ne (hf (by simpa [g] using hg1))
end D8A5

theorem OMA.solution : type_of% @OMA.S_mo_363373.main := D8A5.whole
