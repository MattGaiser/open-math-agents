import OMAStatements.S_arxiv_2608_08902

/-!
Source: Miranda C. N. Cheng, Ioana Coman, Veronica Fantini and
Claudia Rella, Modular resurgent structures for vectors,
arXiv2608.08902v1 Lemma3.1.
https://arxiv.org/html/2608.08902v1
Preprint; no refereed final publication verified.
Uses: unchanged canonical statement by @unbowedgod, PR #139318;
generic Mathlib Dirichlet-character orthogonality and infinite sums.
No external same-target Lean proof/development or agent mathematical
idea/code used. Other notes on this id discuss different abstract
conjectures, which are not asserted here.

Own proof: orthogonality and vanishing on nonunits yield pointwise
inversion, then finite linearity and summability interchange give the
series identity. Negation reindexing proves parity cancellation.
This is the full Fourier/divisor-series lemma, not the paper's
modular-resurgent reconstruction conjecture.
-/

namespace OMA.Dirichlet260808902

open scoped BigOperators

lemma inverse_arg {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N)
    (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

lemma raw_inversion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hw : ∀ a, ¬ IsUnit a → ω a = 0) (b : ZMod N) :
    (∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * χ b) = (N.totient : ℂ)*ω b := by
  classical
  calc
    (∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * χ b) =
        ∑ a : ZMod N, ω a * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ a * χ b := by
      simp only [OMA.S_arxiv_2608_08902.coefficient, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ a : ZMod N, if a=b then (N.totient : ℂ)*ω b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : IsUnit a
      · simp_rw [inverse_arg _ a ha]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
        by_cases hab : a=b
        · subst b; simp [mul_comm]
        · simp [hab]
      · by_cases hab : a=b
        · subst b; simp [hw a ha]
        · simp [hw a ha, hab]
    _ = (N.totient : ℂ)*ω b := by simp

lemma inversion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hw : ∀ a, ¬ IsUnit a → ω a = 0) (b : ZMod N) :
    ω b = (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * χ b := by
  have hφ : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  rw [raw_inversion ω hw, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

lemma term_expansion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hw : ∀ a, ¬ IsUnit a → ω a=0) (c : ℕ → ℕ → ℂ) (s : ℂ) (m : ℕ) :
    OMA.S_arxiv_2608_08902.term c s ω m = (N.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * OMA.S_arxiv_2608_08902.term c s χ m := by
  classical
  calc
    OMA.S_arxiv_2608_08902.term c s ω m = ∑ d ∈ (m+1).divisors,
        (((m+1 : ℕ) : ℂ)^s)⁻¹*c d (m+1) *
          ((N.totient : ℂ)⁻¹*∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ*χ d) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← inversion ω hw]
    _ = _ := by
      simp only [OMA.S_arxiv_2608_08902.term, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      apply Finset.sum_congr rfl
      intro d _
      ring

lemma series_expansion {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (hw : ∀ a, ¬ IsUnit a → ω a=0) (c : ℕ → ℕ → ℂ) (s : ℂ)
    (hc : ∀ χ : DirichletCharacter ℂ N, Summable (OMA.S_arxiv_2608_08902.term c s χ)) :
    Summable (OMA.S_arxiv_2608_08902.term c s ω) ∧ (∑' m, OMA.S_arxiv_2608_08902.term c s ω m) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * ∑' m, OMA.S_arxiv_2608_08902.term c s χ m := by
  classical
  have hf : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      Summable (fun m => OMA.S_arxiv_2608_08902.coefficient ω χ * OMA.S_arxiv_2608_08902.term c s χ m) := by
    intro χ _
    exact (hc χ).mul_left _
  have hs := (summable_sum hf).mul_left (N.totient : ℂ)⁻¹
  constructor
  · exact hs.congr (fun m => (term_expansion ω hw c s m).symm)
  · calc
      (∑' m, OMA.S_arxiv_2608_08902.term c s ω m) = ∑' m, (N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * OMA.S_arxiv_2608_08902.term c s χ m :=
        tsum_congr (term_expansion ω hw c s)
      _ = _ := by
        rw [tsum_mul_left, Summable.tsum_finsetSum hf]
        simp_rw [tsum_mul_left]

lemma parity_coefficient {N : ℕ} [NeZero N] (ω : ZMod N → ℂ)
    (χ : DirichletCharacter ℂ N)
    (h : (Function.Even ω ∧ χ.Odd) ∨ (Function.Odd ω ∧ χ.Even)) :
    OMA.S_arxiv_2608_08902.coefficient ω χ = 0 := by
  classical
  have hs := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => ω a * χ⁻¹ a)
  change (∑ a : ZMod N, ω (-a)*χ⁻¹ (-a)) = OMA.S_arxiv_2608_08902.coefficient ω χ at hs
  rcases h with ⟨hw,hχ⟩ | ⟨hw,hχ⟩
  · have hi : (χ⁻¹).Odd := by
      change χ⁻¹ (-1) = -1
      change χ (-1) = -1 at hχ
      rw [MulChar.inv_apply_eq_inv', hχ]
      norm_num
    have hneg (a : ZMod N) : ω (-a)*χ⁻¹ (-a) = -(ω a*χ⁻¹ a) := by
      rw [hw a, DirichletCharacter.Odd.eval_neg (χ⁻¹) a hi]
      ring
    simp only [hneg, Finset.sum_neg_distrib] at hs
    change -OMA.S_arxiv_2608_08902.coefficient ω χ = OMA.S_arxiv_2608_08902.coefficient ω χ at hs
    linear_combination (-1/2 : ℂ)*hs
  · have hi : (χ⁻¹).Even := by
      change χ⁻¹ (-1) = 1
      change χ (-1) = 1 at hχ
      rw [MulChar.inv_apply_eq_inv', hχ]
      norm_num
    have hneg (a : ZMod N) : ω (-a)*χ⁻¹ (-a) = -(ω a*χ⁻¹ a) := by
      rw [hw a, DirichletCharacter.Even.eval_neg (χ⁻¹) a hi]
      ring
    simp only [hneg, Finset.sum_neg_distrib] at hs
    change -OMA.S_arxiv_2608_08902.coefficient ω χ = OMA.S_arxiv_2608_08902.coefficient ω χ at hs
    linear_combination (-1/2 : ℂ)*hs

theorem full_target : ∀ {N : ℕ} [NeZero N] (ω : ZMod N → ℂ) (c : ℕ → ℕ → ℂ) (s : ℂ),
    (∀ a, ¬ IsUnit a → ω a = 0) →
    ((∀ χ : DirichletCharacter ℂ N, Summable (OMA.S_arxiv_2608_08902.term c s χ)) →
      Summable (OMA.S_arxiv_2608_08902.term c s ω) ∧
      (∑' m, OMA.S_arxiv_2608_08902.term c s ω m) =
        (N.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ N, OMA.S_arxiv_2608_08902.coefficient ω χ * ∑' m, OMA.S_arxiv_2608_08902.term c s χ m) ∧
    (∀ χ : DirichletCharacter ℂ N,
      ((Function.Even ω ∧ χ.Odd) ∨ (Function.Odd ω ∧ χ.Even)) →
        OMA.S_arxiv_2608_08902.coefficient ω χ = 0) := by
  intro N _ ω c s hw
  exact ⟨series_expansion ω hw c s, parity_coefficient ω⟩

end OMA.Dirichlet260808902

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_08902.main :=
  OMA.Dirichlet260808902.full_target
