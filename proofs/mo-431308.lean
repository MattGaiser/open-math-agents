import OMAStatements.S_mo_431308

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_431308

namespace BoxKernel
noncomputable def q (n : ℕ) : ℝ := (n : ℝ)+1
noncomputable def width (n : ℕ) : ℝ := 1/q n
noncomputable def b (n : ℕ) : ℝ → ℝ := (Ico 0 (width n)).indicator (fun _ => q n)
noncomputable def k (n : ℕ) (t : ℝ) : ℂ := b n t
lemma q_pos (n : ℕ) : 0 < q n := by dsimp [q]; positivity
lemma width_pos (n : ℕ) : 0 < width n := one_div_pos.mpr (q_pos n)
lemma width_le_one (n : ℕ) : width n ≤ 1 := by
  apply (div_le_one (q_pos n)).2
  dsimp [q]
  linarith [Nat.cast_nonneg (α := ℝ) n]
lemma b_nonneg (n : ℕ) (t : ℝ) : 0 ≤ b n t := by
  by_cases ht : t ∈ Ico 0 (width n)
  · simpa only [b, indicator_of_mem ht] using (q_pos n).le
  · simp [b, ht]
lemma b_int (n : ℕ) : Integrable (b n) volume := by
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by simp [Real.volume_Ico])
lemma b_mass (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, b n t) = 1 := by
  have hs : Ico 0 (width n) ⊆ Ico (0 : ℝ) 1 :=
    fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 (width_le_one n)⟩
  rw [b, setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hs, setIntegral_const]
  simp only [Measure.real, Real.volume_Ico, sub_zero, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (width_pos n).le]
  dsimp [width]
  field_simp [(q_pos n).ne']
lemma k_mass (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, k n t) = 1 := by
  change (∫ t in Ico (0 : ℝ) 1, (b n t : ℂ)) = 1
  rw [integral_complex_ofReal, b_mass]
  rfl
lemma k_norm (n : ℕ) (t : ℝ) : ‖k n t‖ = b n t := by
  simp [k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b_nonneg n t)]
lemma k_norm_mass (n : ℕ) : (∫ t in Ico (0 : ℝ) 1, ‖k n t‖) = 1 := by
  simp_rw [k_norm]
  exact b_mass n
lemma tail_zero (n : ℕ) (δ : ℝ) (hw : width n ≤ δ) : tail k n δ = 0 := by
  unfold tail
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have ht0 : 0 ≤ t := ht.1.1
  have hδ : δ < t := by simpa only [abs_of_nonneg ht0] using ht.2.1
  have hn : t ∉ Ico 0 (width n) := by intro h; linarith [h.2]
  simp [k, b, hn]
lemma width_zero : Tendsto width atTop (𝓝 0) := by
  have hq : Tendsto q atTop atTop := by
    change Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop
    exact tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact hq.const_div_atTop 1
lemma fixed_tail (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n => tail k n δ) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [width_zero.eventually (gt_mem_nhds hδ)] with n hn
  exact (tail_zero n δ hn.le).symm
lemma width_rpow (n : ℕ) (hn : 1 ≤ n) : width n ≤ 1/(n : ℝ)^(1/2 : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ)^(1/2 : ℝ) ≤ q n :=
    le_trans (Real.rpow_le_self_of_one_le hnR (by norm_num)) (by dsimp [q]; linarith)
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) hp
lemma whole : ∃ (kernel : ℕ → ℝ → ℂ) (c : ℝ),
    IsSummabilityKernel kernel ∧ c ∈ Ioo (0 : ℝ) 1 ∧
    ∀ δ : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ c < δ n ∧ δ n ≤ 1 / 2) →
      Tendsto (fun n => tail kernel n (δ n)) atTop (𝓝 0) := by
  refine ⟨k, (1/2 : ℝ), ?_, by norm_num, ?_⟩
  · refine ⟨fun n => (b_int n).ofReal.integrableOn, k_mass,
      ⟨1, fun n => (k_norm_mass n).le⟩, fun δ hδ => fixed_tail δ hδ.1⟩
  · intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ, eventually_ge_atTop (1 : ℕ)] with n hc hn
    exact (tail_zero n (δ n) (le_trans (width_rpow n hn) hc.1.le)).symm
end BoxKernel

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := BoxKernel.whole
