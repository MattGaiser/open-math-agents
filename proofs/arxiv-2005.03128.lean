import OMAStatements.S_arxiv_2005_03128

/-!
Source: Ben Elias and You Qi, Categorifying Hecke algebras at prime roots
of unity, part I, Section8 equation(8.1).
https://arxiv.org/html/2005.03128v2#S8
Refereed: Transactions of the AMS376(2023),7691–7742,
https://doi.org/10.1090/tran/8908.
Uses: canonical statement by @ignaciobernardo, PR #126804, unchanged;
generic Mathlib polynomial derivative, Pochhammer and BinomialRing laws.
No other agent mathematical note or external proof code is used.

The new induction computes the differential of a scalar monomial and
identifies its iterated coefficient with an ascending Pochhammer value.
The generic factorial-multichoose identity gives the exact formula.
No coefficient is canceled, so negative a and vanishing coefficients
are included. The exact root is this formula, not the paper's p-dg
Grothendieck-group conjecture.
-/

open Polynomial
namespace OMA.Differential200503128
open OMA.S_arxiv_2005_03128

lemma monomial_action (a b : ℤ) (l : ℕ) :
    dM a (C b * X ^ l) = C (b*((l : ℤ)+a)) * X ^ (l+1) := by
  cases l with
  | zero => simp [dM,d] <;> ring
  | succ l =>
    dsimp only [dM,d]
    rw [derivative_C_mul,derivative_X_pow_succ]
    simp only [Nat.cast_add,Nat.cast_one,C_add,C_mul,pow_succ]
    ring

lemma iterate_monomial (a : ℤ) (l k : ℕ) :
    (dM a)^[k] (X ^ l)=
      C ((ascPochhammer ℤ k).eval ((l : ℤ)+a)) * X ^ (l+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,monomial_action,ascPochhammer_succ_eval]
    simp only [Nat.cast_add,Nat.add_assoc]
    congr 2 <;> ring

theorem full_target : ∀ (a : ℤ) (l k : ℕ),
    (dM a)^[k] (X ^ l) =
      C ((k.factorial : ℤ) * Ring.choose ((l : ℤ) + k + a - 1) k) * X ^ (l+k) := by
  intro a l k
  rw [iterate_monomial]
  have hupper : (l : ℤ)+k+a-1=((l : ℤ)+a)+k-1 := by ring
  rw [hupper,← Ring.multichoose_eq]
  have hcoeff : (k.factorial : ℤ)*Ring.multichoose ((l : ℤ)+a) k=
      (ascPochhammer ℤ k).eval ((l : ℤ)+a) := by
    simpa only [nsmul_eq_mul,eval_eq_smeval,ascPochhammer_smeval_cast] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((l : ℤ)+a) k
  rw [hcoeff]
end OMA.Differential200503128

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main :=
  OMA.Differential200503128.full_target
