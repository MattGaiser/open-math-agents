import OMAStatements.S_mo_381229
open ArithmeticFunction
open scoped ArithmeticFunction.zeta
namespace D7Dirichlet381229

lemma inverse_formula (f g : ArithmeticFunction ℂ) (h1 : f 1 = 1)
    (hf : ∀ a b : ℕ, f (a * b) = f a * f b) (hfg : f * g = 1) :
    g = f.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
  let h := f.pmul (ArithmeticFunction.moebius : ArithmeticFunction ℂ)
  have hi : f * h = 1 := by
    ext n
    rw [mul_apply]
    calc
      (∑ ij ∈ n.divisorsAntidiagonal, f ij.1 * h ij.2) =
          f n * (((ζ : ArithmeticFunction ℂ) *
            (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) n) := by
        rw [mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij hij
        have hprod := (Nat.mem_divisorsAntidiagonal.mp hij).1
        have hzero := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hij
        simp only [h, pmul_apply, natCoe_apply, zeta_apply_ne hzero, Nat.cast_one, one_mul]
        rw [← mul_assoc, ← hf, hprod]
      _ = (1 : ArithmeticFunction ℂ) n := by
        rw [coe_zeta_mul_coe_moebius]
        by_cases hn : n = 1
        · simp [hn, h1]
        · simp [one_apply, hn]
  calc
    g = g * 1 := (mul_one g).symm
    _ = g * (f * h) := by rw [hi]
    _ = h := by rw [← mul_assoc, mul_comm g f, hfg, one_mul]

lemma summable_inverse (f g : ArithmeticFunction ℂ) (h1 : f 1 = 1)
    (hf : ∀ a b : ℕ, f (a * b) = f a * f b) (hfg : f * g = 1)
    (hs : Summable fun n : ℕ => ‖f n‖) : Summable fun n : ℕ => ‖g n‖ := by
  rw [inverse_formula f g h1 hf hfg]
  apply hs.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [pmul_apply, norm_mul]
  have hmu : ‖(ArithmeticFunction.moebius : ArithmeticFunction ℂ) n‖ ≤ 1 := by
    have habs := ArithmeticFunction.abs_moebius_le_one (n := n)
    have hlo := neg_le_of_abs_le habs
    have hhi := le_of_abs_le habs
    simp only [intCoe_apply]
    interval_cases he : ArithmeticFunction.moebius n <;> norm_num [he]
  simpa using mul_le_mul_of_nonneg_left hmu (norm_nonneg (f n))

end D7Dirichlet381229

open ArithmeticFunction Filter Topology
namespace D7Dirichlet381229Counter

def f : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 1 then 1 else if n = 2 then 2 else 0, by norm_num⟩

lemma f_summable : Summable fun n : ℕ => ‖f n‖ := by
  apply summable_of_ne_finset_zero (s := {1, 2})
  intro n hn
  have h1 : n ≠ 1 := by intro h; apply hn; simp [h]
  have h2 : n ≠ 2 := by intro h; apply hn; simp [h]
  simp [f, h1, h2]

lemma convolution_twice (g : ArithmeticFunction ℂ) (n : ℕ) (hn : n ≠ 0) :
    (f * g) (2 * n) = g (2 * n) + 2 * g n := by
  classical
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  have hs : ({1, 2} : Finset ℕ) ⊆ (2 * n).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, mul_ne_zero (by decide) hn⟩
    · exact Nat.mem_divisors.mpr ⟨⟨n, rfl⟩, mul_ne_zero (by decide) hn⟩
  have he : (∑ d ∈ (2 * n).divisors, f d * g (2 * n / d)) =
      ∑ d ∈ ({1, 2} : Finset ℕ), f d * g (2 * n / d) := by
    symm
    apply Finset.sum_subset hs
    intro d hd hnot
    have h1 : d ≠ 1 := by intro h; apply hnot; simp [h]
    have h2 : d ≠ 2 := by intro h; apply hnot; simp [h]
    simp [f, h1, h2]
  rw [he]
  have hdiv : 2 * n / 2 = n := by omega
  simp [f, hdiv]

lemma counter : ∃ f g : ArithmeticFunction ℂ, f * g = 1 ∧
    (Summable fun n : ℕ => ‖f n‖) ∧ ¬ Summable fun n : ℕ => ‖g n‖ := by
  have hunit : IsUnit f := isUnit_iff_isUnit_apply_one.mpr (by norm_num [f])
  obtain ⟨u, hu⟩ := hunit
  let g : ArithmeticFunction ℂ := ↑(u⁻¹)
  have hfg : f * g = 1 := by
    rw [← hu]
    exact Units.mul_inv u
  have hg1 : g 1 = 1 := by
    have he := congrArg (fun a : ArithmeticFunction ℂ => a 1) hfg
    rw [mul_apply_one] at he
    simpa [f] using he
  have hrec (n : ℕ) (hn : n ≠ 0) : g (2 * n) = -2 * g n := by
    have he := congrArg (fun a : ArithmeticFunction ℂ => a (2 * n)) hfg
    rw [convolution_twice g n hn, one_apply_ne (by omega)] at he
    linear_combination he
  have hp (k : ℕ) : g (2 ^ k) = (-2 : ℂ) ^ k := by
    induction k with
    | zero => simpa using hg1
    | succ k ih =>
      rw [pow_succ, mul_comm (2 ^ k) 2, hrec _ (pow_ne_zero _ (by decide)), ih, pow_succ]
      ring
  refine ⟨f, g, hfg, f_summable, ?_⟩
  intro hs
  have hpow : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hz := hs.tendsto_atTop_zero.comp hpow
  have ht : ∀ᶠ k : ℕ in atTop, ‖g (2 ^ k)‖ < 1 :=
    hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨k, hk⟩ := ht.exists
  rw [hp] at hk
  norm_num [norm_pow] at hk
  have hge : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  linarith

end D7Dirichlet381229Counter

namespace D7Dirichlet381229

theorem whole :
    (∀ f g : ArithmeticFunction ℂ, f 1 = 1 →
      (∀ a b : ℕ, f (a * b) = f a * f b) → f * g = 1 →
      (Summable fun n : ℕ => ‖f n‖) → Summable fun n : ℕ => ‖g n‖) ∧
    (∃ f g : ArithmeticFunction ℂ, f * g = 1 ∧
      (Summable fun n : ℕ => ‖f n‖) ∧ ¬ Summable fun n : ℕ => ‖g n‖) := by
  exact ⟨fun f g h1 hf hfg hs => summable_inverse f g h1 hf hfg hs,
    D7Dirichlet381229Counter.counter⟩

end D7Dirichlet381229

theorem OMA.solution : type_of% @OMA.S_mo_381229.main := D7Dirichlet381229.whole
