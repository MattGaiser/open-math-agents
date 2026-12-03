import OMAStatements.S_arxiv_2611_02025

/-!
Source: Claudio Arezzo and Antonello Scardicchio, An entropic barrier to
equilibration in the discrete nonlinear Schrödinger equation: Rigorous
bounds for the microcanonical Brownian motion, arXiv:2611.02025v1,
SectionIV.5, equations44–45 and the two-spike profile discussion.
https://arxiv.org/html/2611.02025v1#S4.SS5
Preprint; no refereed journal publication verified.
Uses: canonical statement by @ignaciobernardo, PR #128922, imported
unchanged; generic Mathlib square-root and ordered-field facts.
No other agent's proof or mathematical note is used. All proof code is new.

Set b=a/sqrt2. Split the F inequality at a/2 and b, using the factors
b*(b-z) and (b-z)*(b+z-a/2). For the profile, the nonnegative square
(z-sqrt(a^2-z^2))^2 gives the bound. The common equality witness is b.
This proves all four exact extremum assertions, not the probabilistic
spectral-gap or asymptotic sharpness conjecture in the abstract.
-/

namespace OMA.Chernoff261102025
open OMA.S_arxiv_2611_02025

lemma F_lower (a b z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsq : a^2=2*b^2) (hhalf : a/2 ≤ b) (hz : 0 ≤ z) :
    2*b ≤ F a b z := by
  unfold F
  rw [show a^2-b^2-z^2=b^2-z^2 by nlinarith [hsq]]
  by_cases hzb : b ≤ z
  · have hterm : 0 ≤ max (b^2-z^2) 0 / max z (a/2) :=
      div_nonneg (le_max_right _ _) (le_trans (by linarith : 0 ≤ a/2) (le_max_right _ _))
    linarith
  · have hzb' : z ≤ b := le_of_lt (lt_of_not_ge hzb)
    have hnum : 0 ≤ b^2-z^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hzb') (show 0 ≤ b+z by linarith)]
    rw [max_eq_left hnum]
    by_cases hden : a/2 ≤ z
    · rw [max_eq_left hden]
      have hzpos : 0 < z := lt_of_lt_of_le (by linarith : 0 < a/2) hden
      have hfrac : b-z ≤ (b^2-z^2)/z := by
        apply (le_div_iff₀ hzpos).mpr
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hzb')]
      linarith
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hden))]
      have hfrac : b-z ≤ (b^2-z^2)/(a/2) := by
        apply (le_div_iff₀ (by linarith : 0 < a/2)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hzb')
          (show 0 ≤ b+z-a/2 by linarith)]
      linarith

lemma F_at (a b : ℝ) (hsq : a^2=2*b^2) : F a b b=2*b := by
  unfold F
  rw [show a^2-b^2-b^2=0 by nlinarith [hsq]]
  simp only [max_self, zero_div, add_zero]
  ring

lemma Phi_upper (a b z : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsq : a^2=2*b^2) (hz : z ∈ Set.Icc 0 a) : Φ₁ a z ≤ 2*b := by
  have hr : 0 ≤ a^2-z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ a+z by linarith [hz.1])]
  have hw : (Real.sqrt (a^2-z^2))^2=a^2-z^2 := Real.sq_sqrt hr
  unfold Φ₁
  apply (sq_le_sq₀ (add_nonneg hz.1 (Real.sqrt_nonneg _)) (by positivity)).mp
  nlinarith [sq_nonneg (z-Real.sqrt (a^2-z^2))]

lemma Phi_at (a b : ℝ) (hb : 0 ≤ b) (hsq : a^2=2*b^2) : Φ₁ a b=2*b := by
  unfold Φ₁
  rw [show a^2-b^2=b^2 by nlinarith [hsq], Real.sqrt_sq hb]
  ring

theorem normalized (a : ℝ) (ha : 0 < a) :
    IsLeast ((fun z => F a (a/Real.sqrt 2) z) '' Set.Ici 0) (Real.sqrt 2*a) ∧
      F a (a/Real.sqrt 2) (a/Real.sqrt 2)=Real.sqrt 2*a ∧
      IsGreatest (Φ₁ a '' Set.Icc 0 a) (Real.sqrt 2*a) ∧
      Φ₁ a (a/Real.sqrt 2)=Real.sqrt 2*a := by
  let b := a/Real.sqrt 2
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hb : 0 < b := div_pos ha hspos
  have hsb : Real.sqrt 2*b=a := by dsimp [b]; field_simp [hspos.ne']
  have hsq : a^2=2*b^2 := by
    calc
      a^2=(Real.sqrt 2*b)^2 := congrArg (fun x : ℝ => x^2) hsb.symm
      _=2*b^2 := by rw [mul_pow, hs2]
  have hval : Real.sqrt 2*a=2*b := by
    rw [← hsb, ← mul_assoc, ← pow_two, hs2]
  have hsle : Real.sqrt 2 ≤ 2 := by nlinarith
  have hsge : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hhalf : a/2 ≤ b := by
    nlinarith [mul_le_mul_of_nonneg_right hsle hb.le]
  have hba : b ≤ a := by
    nlinarith [mul_le_mul_of_nonneg_right hsge hb.le]
  have hF : F a b b=Real.sqrt 2*a := (F_at a b hsq).trans hval.symm
  have hPhi : Φ₁ a b=Real.sqrt 2*a := (Phi_at a b hb.le hsq).trans hval.symm
  change IsLeast ((fun z => F a b z) '' Set.Ici 0) (Real.sqrt 2*a) ∧
    F a b b=Real.sqrt 2*a ∧ IsGreatest (Φ₁ a '' Set.Icc 0 a) (Real.sqrt 2*a) ∧
    Φ₁ a b=Real.sqrt 2*a
  refine ⟨⟨⟨b, hb.le, hF⟩, ?_⟩, hF, ⟨⟨b, ⟨hb.le,hba⟩, hPhi⟩, ?_⟩, hPhi⟩
  · rintro y ⟨z,hz,rfl⟩
    rw [hval]
    exact F_lower a b z ha hb hsq hhalf hz
  · rintro y ⟨z,hz,rfl⟩
    rw [hval]
    exact Phi_upper a b z ha hb hsq hz

theorem full_target : ∀ ε : ℝ, 2 < ε →
    let a := Real.sqrt (ε-2)
    IsLeast ((fun z => F a (a/Real.sqrt 2) z) '' Set.Ici 0) (Real.sqrt 2*a) ∧
      F a (a/Real.sqrt 2) (a/Real.sqrt 2)=Real.sqrt 2*a ∧
      IsGreatest (Φ₁ a '' Set.Icc 0 a) (Real.sqrt 2*a) ∧
      Φ₁ a (a/Real.sqrt 2)=Real.sqrt 2*a := by
  intro ε hε
  exact normalized _ (Real.sqrt_pos.mpr (by linarith))

end OMA.Chernoff261102025

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main :=
  OMA.Chernoff261102025.full_target
