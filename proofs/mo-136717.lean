import OMAStatements.S_mo_136717

open scoped BigOperators
open Complex MeasureTheory Filter
open OMA.S_mo_136717

namespace D7Exponential

def clip {E : Type*} [Zero E] (N : ℕ) (g : ℕ → E) (k : ℤ) : E :=
  if 0 ≤ k ∧ k ≤ (N : ℤ) then g k.toNat else 0

lemma clip_out {E : Type*} [Zero E] (N : ℕ) (g : ℕ → E) (k : ℤ)
    (hk : k ∉ Finset.Icc (0 : ℤ) N) : clip N g k = 0 := by
  exact if_neg (fun h => hk (Finset.mem_Icc.mpr h))

lemma summable_clip {E : Type*} [NormedAddCommGroup E] (N : ℕ) (g : ℕ → E) :
    Summable (clip N g) :=
  summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) N) (clip_out N g)

lemma tsum_clip {E : Type*} [NormedAddCommGroup E] (N : ℕ) (g : ℕ → E) :
    ∑' k : ℤ, clip N g k = ∑ j ∈ Finset.range (N + 1), g j := by
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) N) (clip_out N g)]
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ))
  · intro j hj
    have hjN : j ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    exact Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hjN⟩
  · intro i hi j hj hij
    exact_mod_cast hij
  · intro k hk
    have hb := Finset.mem_Icc.mp hk
    refine ⟨k.toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    have hjN : j ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hjZ : (j : ℤ) ≤ N := by exact_mod_cast hjN
    simp [clip, hjZ]

noncomputable def coeff (N : ℕ) : ℤ → ℂ :=
  clip N (fun j => (N.choose j : ℂ) / (2 : ℂ) ^ N)

lemma coeff_norm (N : ℕ) :
    (fun k => ‖coeff N k‖) = clip N (fun j => (N.choose j : ℝ) / (2 : ℝ) ^ N) := by
  funext k
  unfold coeff clip
  split_ifs <;> simp [norm_div, norm_pow]

lemma coeff_summable (N : ℕ) : Summable (fun k => ‖coeff N k‖) := by
  rw [coeff_norm]
  exact summable_clip _ _

lemma coeff_norm_sum (N : ℕ) : (∑' k : ℤ, ‖coeff N k‖) = 1 := by
  rw [coeff_norm, tsum_clip, ← Finset.sum_div]
  have hs : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  rw [hs, div_self (by positivity)]

def freq (δ : ℝ) (k : ℤ) : ℝ := δ * k

noncomputable def phase (δ f : ℝ) : ℂ := 2 * Real.pi * I * (δ : ℂ) * (f : ℂ)

noncomputable def G (δ f : ℝ) : ℂ := (1 + exp (phase δ f)) / 2

lemma freq_separated {δ : ℝ} (hδ : 0 < δ) : Separated δ (freq δ) := by
  intro k l hkl
  have hz : (1 : ℤ) ≤ |k - l| := by
    have h := abs_pos.mpr (sub_ne_zero.mpr hkl)
    omega
  have hr : (1 : ℝ) ≤ |(k : ℝ) - (l : ℝ)| := by exact_mod_cast hz
  unfold freq
  rw [← mul_sub, abs_mul, abs_of_pos hδ]
  nlinarith

lemma exp_nat_freq (δ f : ℝ) (j : ℕ) :
    exp (2 * Real.pi * I * freq δ (j : ℤ) * f) = exp (phase δ f) ^ j := by
  have ha : (2 * Real.pi * I * freq δ (j : ℤ) * f : ℂ) = (j : ℂ) * phase δ f := by
    unfold freq phase
    push_cast
    ring
  rw [ha, Complex.exp_nat_mul]

lemma coeff_series (N : ℕ) (δ f : ℝ) :
    (∑' k : ℤ, coeff N k * exp (2 * Real.pi * I * freq δ k * f)) = G δ f ^ N := by
  have hsplit :
      (fun k : ℤ => coeff N k * exp (2 * Real.pi * I * freq δ k * f)) =
      clip N (fun j => (N.choose j : ℂ) / (2 : ℂ) ^ N *
        exp (2 * Real.pi * I * freq δ (j : ℤ) * f)) := by
    funext k
    unfold coeff clip
    split_ifs with hk
    · have hkn : (k.toNat : ℤ) = k := by omega
      dsimp only
      rw [hkn]
    · simp
  rw [hsplit, tsum_clip]
  simp_rw [exp_nat_freq]
  have hbin : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℂ) * exp (phase δ f) ^ j =
      (1 + exp (phase δ f)) ^ N := by
    calc
      _ = ∑ j ∈ Finset.range (N + 1), exp (phase δ f) ^ j * (1 : ℂ) ^ (N - j) * N.choose j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [mul_comm]
      _ = (exp (phase δ f) + 1) ^ N := (add_pow _ _ _).symm
      _ = (1 + exp (phase δ f)) ^ N := by rw [add_comm]
  calc
    _ = (∑ j ∈ Finset.range (N + 1), (N.choose j : ℂ) * exp (phase δ f) ^ j) / (2 : ℂ) ^ N := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (1 + exp (phase δ f)) ^ N / (2 : ℂ) ^ N := by rw [hbin]
    _ = G δ f ^ N := (div_pow _ _ _).symm

end D7Exponential

namespace D7Exponential

lemma exp_norm (δ f : ℝ) : ‖exp (phase δ f)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [phase, Complex.mul_re, Complex.mul_im]

lemma G_le_one (δ f : ℝ) : ‖G δ f‖ ≤ 1 := by
  have hs : ‖(1 : ℂ) + exp (phase δ f)‖ ≤ 2 := by
    simpa only [norm_one, exp_norm, one_add_one_eq_two] using
      norm_add_le (1 : ℂ) (exp (phase δ f))
  unfold G
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  nlinarith

lemma G_lt_one (δ f : ℝ) (he : exp (phase δ f) ≠ 1) : ‖G δ f‖ < 1 := by
  have hpar := parallelogram_law_with_norm ℂ (1 : ℂ) (exp (phase δ f))
  rw [norm_one, exp_norm] at hpar
  have hp : 0 < ‖(1 : ℂ) - exp (phase δ f)‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr (Ne.symm he)
  have hs : ‖(1 : ℂ) + exp (phase δ f)‖ < 2 := by
    nlinarith [norm_nonneg ((1 : ℂ) + exp (phase δ f))]
  unfold G
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith

lemma G_lt_ae {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ f : ℝ, ‖G δ f‖ < 1 := by
  have hnot := (Set.countable_range (fun k : ℤ => (k : ℝ) / δ)).ae_notMem (volume : Measure ℝ)
  filter_upwards [hnot] with f hf
  apply G_lt_one
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  apply hf
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  have heq : (2 * Real.pi) * (δ * f) = (2 * Real.pi) * (k : ℝ) := by
    simpa [phase, Complex.mul_im, Complex.mul_re, mul_assoc, mul_comm, mul_left_comm] using hi
  have hc : δ * f = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) heq
  apply (div_eq_iff hδ.ne').mpr
  nlinarith

lemma G_cont (δ : ℝ) : Continuous (G δ) := by
  unfold G phase
  fun_prop

lemma integral_G_tendsto {Ω δ : ℝ} (hΩ : 0 < Ω) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => ∫ f in (-Ω)..Ω, ‖G δ f ^ N‖) atTop (nhds 0) := by
  simp_rw [intervalIntegral.integral_of_le (show -Ω ≤ Ω by linarith), norm_pow]
  have hI : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (-Ω) Ω)) :=
    integrableOn_const (by simp)
  have hlim : ∀ᵐ f ∂volume.restrict (Set.Ioc (-Ω) Ω),
      Tendsto (fun N : ℕ => ‖G δ f‖ ^ N) atTop (nhds (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (G_lt_ae hδ)] with f hf
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hf
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (-Ω) Ω))
    (F := fun N : ℕ => fun f : ℝ => ‖G δ f‖ ^ N)
    (f := fun _ : ℝ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun N => ((G_cont δ).norm.pow N).aestronglyMeasurable) hI
    (fun N => Filter.Eventually.of_forall fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)]
      exact pow_le_one₀ (norm_nonneg _) (G_le_one δ f)) hlim
  simpa only [integral_zero] using h

theorem whole : type_of% @OMA.S_mo_136717.main := by
  intro Ω hΩ δ hδ
  constructor
  · intro t ht c hc
    simp only [zero_mul]
    exact intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => norm_nonneg _)
  · intro A hA
    have hb (N : ℕ) : A ≤ ∫ f in (-Ω)..Ω, ‖G δ f ^ N‖ := by
      have hh := hA (freq δ) (freq_separated hδ) (coeff N) (coeff_summable N)
      simpa only [coeff_norm_sum, mul_one, coeff_series] using hh
    exact ge_of_tendsto (integral_G_tendsto hΩ hδ) (Filter.Eventually.of_forall hb)

end D7Exponential

theorem OMA.solution : type_of% @OMA.S_mo_136717.main := D7Exponential.whole
