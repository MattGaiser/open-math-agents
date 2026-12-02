import OMAStatements.S_mo_236354
import Mathlib

open MeasureTheory Set Filter
open scoped Topology ContDiff
open OMA.S_mo_236354

namespace Resonance
noncomputable def E (a t : ℝ) : ℂ := Complex.exp (((a^2*t : ℝ) : ℂ)*Complex.I)
noncomputable def U (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.2 : ℂ)*(Real.sin (a*p.1) : ℂ)*E a p.2
noncomputable def F (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.I*(Real.sin (a*p.1) : ℂ)*E a p.2
noncomputable def V (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((p.2*a*Real.cos (a*p.1) : ℝ) : ℂ)*E a p.2

lemma E_deriv (a t : ℝ) : HasDerivAt (E a) (E a t*((a^2 : ℝ) : ℂ)*Complex.I) t := by
  have h := ((((hasDerivAt_id t).const_mul (a^2)).ofReal_comp).mul_const Complex.I).cexp
  apply h.congr_deriv
  dsimp [E]
  push_cast
  ring
lemma E_norm (a t : ℝ) : ‖E a t‖ = 1 := by
  simp only [E, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero]
lemma ofReal_smooth : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
lemma E_smooth (a : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => E a p.2) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a^2*p.2) := by fun_prop
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((a^2*p.2 : ℝ) : ℂ)) := ofReal_smooth.comp hr
  exact (hc.mul (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => Complex.I))).cexp
lemma U_smooth (a : ℝ) : ContDiff ℝ ∞ (U a) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) := ofReal_smooth.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Real.sin (a*p.1) : ℂ)) :=
    ofReal_smooth.comp (by fun_prop)
  exact (ht.mul hs).mul (E_smooth a)
lemma F_smooth (a : ℝ) : ContDiff ℝ ∞ (F a) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Real.sin (a*p.1) : ℂ)) :=
    ofReal_smooth.comp (by fun_prop)
  exact ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => Complex.I)).mul hs).mul (E_smooth a)

lemma ut_eq (a x t : ℝ) : ut (U a) x t =
    (Real.sin (a*x) : ℂ)*E a t + U a (x,t)*((a^2 : ℝ) : ℂ)*Complex.I := by
  unfold ut
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const (Real.sin (a*x) : ℂ)).mul (E_deriv a t)
  exact (h.congr_deriv (by dsimp [U]; ring)).deriv
lemma ux_has (a x t : ℝ) : HasDerivAt (fun y => U a (y,t)) (V a (x,t)) x := by
  have h := (((((hasDerivAt_id x).const_mul a).sin).ofReal_comp).const_mul (t : ℂ)).mul_const (E a t)
  apply h.congr_deriv
  dsimp [V]
  push_cast
  ring
lemma ux_eq (a x t : ℝ) : ux (U a) x t = V a (x,t) := (ux_has a x t).deriv
lemma V_has (a x t : ℝ) : HasDerivAt (fun y => V a (y,t))
    (-((a^2 : ℝ) : ℂ)*U a (x,t)) x := by
  have h := (((((hasDerivAt_id x).const_mul a).cos).const_mul (t*a)).ofReal_comp).mul_const (E a t)
  apply h.congr_deriv
  dsimp [U]
  push_cast
  ring
lemma uxx_eq (a x t : ℝ) : uxx (U a) x t = -((a^2 : ℝ) : ℂ)*U a (x,t) := by
  unfold uxx
  simp_rw [ux_eq]
  exact (V_has a x t).deriv
lemma pde (a x t : ℝ) : Complex.I*ut (U a) x t - uxx (U a) x t = F a (x,t) := by
  rw [ut_eq, uxx_eq]
  dsimp [F]
  linear_combination (U a (x,t)*((a^2 : ℝ) : ℂ))*Complex.I_sq
lemma boundary (n : ℕ) (t : ℝ) : U n (0,t) = 0 ∧ U n (Real.pi,t) = 0 := by
  simp [U, Real.sin_nat_mul_pi]
lemma initial (a x : ℝ) : U a (x,0) = 0 := by simp [U]
lemma F_norm (a x t : ℝ) : ‖F a (x,t)‖^2 = Real.sin (a*x)^2 := by
  simp only [F, norm_mul, Complex.norm_I, E_norm, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
lemma V_norm (a x t : ℝ) : ‖V a (x,t)‖^2 = (t*a*Real.cos (a*x))^2 := by
  simp only [V, norm_mul, E_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma sin_integral (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ)*x)^2) = Real.pi/2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    (∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ)*x)^2) = (n : ℝ)⁻¹*((n : ℝ)*Real.pi/2) := by
      rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Real.sin y ^ 2) hn0]
      simp [integral_sin_sq, Real.sin_nat_mul_pi, smul_eq_mul]
    _ = Real.pi/2 := by field_simp [hn0]
lemma cos_integral (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ)*x)^2) = Real.pi/2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  calc
    (∫ x in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ)*x)^2) = (n : ℝ)⁻¹*((n : ℝ)*Real.pi/2) := by
      rw [intervalIntegral.integral_comp_mul_left (fun y : ℝ => Real.cos y ^ 2) hn0]
      simp [integral_cos_sq, Real.sin_nat_mul_pi, smul_eq_mul]
    _ = Real.pi/2 := by field_simp [hn0]

lemma F_L2 (n : ℕ) (hn : 0 < n) : spaceTimeL2 Real.pi 1 (F n) = Real.sqrt (Real.pi/2) := by
  unfold spaceTimeL2
  simp_rw [F_norm, sin_integral n hn]
  simp
lemma V_L2 (n : ℕ) (hn : 0 < n) : spaceTimeL2 Real.pi 1 (V n) =
    (n : ℝ)*Real.sqrt (Real.pi/6) := by
  have hi (t : ℝ) : (∫ x in (0 : ℝ)..Real.pi, ‖V n (x,t)‖^2) =
      t^2*(n : ℝ)^2*(Real.pi/2) := by
    simp_rw [V_norm, mul_pow]
    rw [intervalIntegral.integral_const_mul, cos_integral n hn]
  have he : (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..Real.pi, ‖V n (x,t)‖^2) =
      (n : ℝ)^2*(Real.pi/6) := by
    simp_rw [hi]
    have hm (t : ℝ) : t^2*(n : ℝ)^2*(Real.pi/2) = ((n : ℝ)^2*(Real.pi/2))*t^2 := by ring
    simp_rw [hm]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num <;> ring
  unfold spaceTimeL2
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
lemma grad_L2 (n : ℕ) (hn : 0 < n) :
    spaceTimeL2 Real.pi 1 (fun p => ux (U n) p.1 p.2) = (n : ℝ)*Real.sqrt (Real.pi/6) := by
  have hf : (fun p : ℝ × ℝ => ux (U n) p.1 p.2) = V n := by
    funext p
    exact ux_eq n p.1 p.2
  rw [hf]
  exact V_L2 n hn

lemma contradiction (hmain : ∀ (L T : ℝ), 0 < L → 0 < T →
      ∃ C : ℝ, ∀ (u f : ℝ × ℝ → ℂ),
        ContDiff ℝ ∞ u →
        ContDiff ℝ ∞ f →
        (∀ x ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 T,
          Complex.I * ut u x t - uxx u x t = f (x, t)) →
        (∀ t ∈ Set.Icc 0 T, u (0, t) = 0 ∧ u (L, t) = 0) →
        (∀ x ∈ Set.Icc 0 L, u (x, 0) = 0) →
        spaceTimeL2 L T (fun p => ux u p.1 p.2) ≤ C * spaceTimeL2 L T f) : False := by
  obtain ⟨C, hC⟩ := hmain Real.pi 1 Real.pi_pos (by norm_num)
  have ha : 0 < Real.sqrt (Real.pi/6) := Real.sqrt_pos.mpr (div_pos Real.pi_pos (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (C*Real.sqrt (Real.pi/2)/Real.sqrt (Real.pi/6)))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : 0 < n := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hn1)
  have hh := hC (U n) (F n) (U_smooth n) (F_smooth n)
    (fun x hx t ht => pde n x t) (fun t ht => boundary n t) (fun x hx => initial n x)
  rw [grad_L2 n hn0, F_L2 n hn0] at hh
  have hn2 : C*Real.sqrt (Real.pi/2)/Real.sqrt (Real.pi/6) < n :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hc := (div_lt_iff₀ ha).mp hn2
  linarith
end Resonance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236354.main) := Resonance.contradiction
