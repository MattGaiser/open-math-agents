import OMAStatements.S_arxiv_2604_15189

/-!
Source: Gal Binyamini, Noriko Hirata-Kohno, Makoto Kawashima and Yuval
Salant, Counting Theorems for Algebraic Relations, arXiv:2604.15189v1,
Lemma7.1(1). Preprint; no refereed journal publication verified.
Uses: the canonical statement statements/arxiv-2604.15189.lean, imported
unchanged (source commit e8f5e6f2f9), and generic Mathlib degree/cardinality/multinomial/log lemmas.
No other agent's proof or mathematical note is used.

All proof code is newly written. Embed supported exponent vectors into
the finite degree box, bound each reciprocal multinomial weight by1,
and compare the norm with exp(tau)*delta^n. Square-root/log monotonicity
then proves the whole root. The zero-dimensional and log0 cases are
handled explicitly; the argument also works for the zero polynomial.
This is the exact height estimate, not the abstract's counting conjecture.
-/

namespace OMA.Height260415189

open OMA.S_arxiv_2604_15189
open scoped BigOperators

lemma support_card (n : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    Q.support.card ≤ (Q.totalDegree+1)^n := by
  classical
  let f : {m : Fin n →₀ ℕ // m ∈ Q.support} → (Fin n → Fin (Q.totalDegree+1)) :=
    fun m i => ⟨m.1 i, Nat.lt_succ_of_le
      ((MvPolynomial.le_degreeOf_of_mem_support i m.2).trans
        (MvPolynomial.degreeOf_le_totalDegree Q i))⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

lemma norm_sq_upper (n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (τ : ℝ)
    (hc : ∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ) :
    projectiveNormSq Q ≤ (Q.support.card : ℝ)*(Real.exp τ)^2 := by
  classical
  unfold projectiveNormSq
  calc
    _ ≤ ∑ _m ∈ Q.support, (Real.exp τ)^2 := by
      apply Finset.sum_le_sum
      intro m hm
      have hwNat : 1 ≤ Nat.multinomial Finset.univ
          (Fin.cons (Q.totalDegree-m.sum (fun _ k => k)) (fun i => m i)) :=
        Nat.succ_le_of_lt (Nat.multinomial_pos _ _)
      have hw : (1 : ℝ) ≤ (Nat.multinomial Finset.univ
          (Fin.cons (Q.totalDegree-m.sum (fun _ k => k)) (fun i => m i)) : ℝ) := by
        exact_mod_cast hwNat
      have hs : (((Q.coeff m : ℤ) : ℝ))^2 ≤ (Real.exp τ)^2 := by
        apply sq_le_sq.mpr
        simpa only [abs_of_pos (Real.exp_pos τ)] using hc m hm
      exact (div_le_self (sq_nonneg _) hw).trans hs
    _ = _ := by simp

theorem full_target : ∀ (n : ℕ) (Q : MvPolynomial (Fin n) ℤ) (δ τ : ℝ),
    Q ≠ 0 → 2 ≤ δ → 2 ≤ τ → (Q.totalDegree : ℝ) ≤ δ →
    (∀ m ∈ Q.support, |((Q.coeff m : ℤ) : ℝ)| ≤ Real.exp τ) →
    Real.log (Real.sqrt (projectiveNormSq Q)) ≤ τ+n*Real.log δ := by
  intro n Q δ τ _ hδ hτ hD hc
  have hδ0 : 0 < δ := by linarith
  have hbase : ((Q.totalDegree+1 : ℕ) : ℝ) ≤ δ^2 := by
    push_cast
    nlinarith [sq_nonneg (δ-1)]
  have hpow : (((Q.totalDegree+1 : ℕ) : ℝ))^n ≤ (δ^n)^2 := by
    calc
      _ ≤ (δ^2)^n := pow_le_pow_left₀ (by positivity) hbase n
      _ = (δ^n)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hcard : (Q.support.card : ℝ) ≤ (δ^n)^2 := by
    have hgrid : (Q.support.card : ℝ) ≤ (((Q.totalDegree+1 : ℕ) : ℝ))^n := by
      exact_mod_cast support_card n Q
    exact hgrid.trans hpow
  have hN : projectiveNormSq Q ≤ (Real.exp τ*δ^n)^2 := by
    calc
      _ ≤ (Q.support.card : ℝ)*(Real.exp τ)^2 := norm_sq_upper n Q τ hc
      _ ≤ (δ^n)^2*(Real.exp τ)^2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by ring
  have hS : Real.sqrt (projectiveNormSq Q) ≤ Real.exp τ*δ^n := by
    calc
      _ ≤ Real.sqrt ((Real.exp τ*δ^n)^2) := Real.sqrt_le_sqrt hN
      _ = _ := Real.sqrt_sq (by positivity)
  by_cases hz : Real.sqrt (projectiveNormSq Q)=0
  · rw [hz, Real.log_zero]
    have hl : 0 ≤ Real.log δ := Real.log_nonneg (by linarith)
    have hm := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
    linarith
  · have hspos : 0 < Real.sqrt (projectiveNormSq Q) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    calc
      _ ≤ Real.log (Real.exp τ*δ^n) := Real.log_le_log hspos hS
      _ = _ := by
        rw [Real.log_mul (Real.exp_ne_zero τ) (pow_ne_zero n hδ0.ne'),
          Real.log_exp, Real.log_pow]

end OMA.Height260415189

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15189.main :=
  OMA.Height260415189.full_target
