import OMAStatements.S_mo_232742

open scoped BigOperators
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_232742

namespace D7Covariance

instance normal_prob : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

instance vector_prob (n : ℕ) : IsProbabilityMeasure (vectorNormal n) := by
  unfold vectorNormal
  infer_instance

noncomputable def vecs (n m : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi (fun _ => vectorNormal n)

instance vecs_prob (n m : ℕ) : IsProbabilityMeasure (vecs n m) := by
  unfold vecs
  infer_instance

def cap (x : ℝ) : ℝ := min (x ^ 2) 1

lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := le_min (sq_nonneg x) zero_le_one
lemma cap_le_one (x : ℝ) : cap x ≤ 1 := min_le_right _ _
lemma cap_le_sq (x : ℝ) : cap x ≤ x ^ 2 := min_le_left _ _
lemma cap_cont : Continuous cap := by unfold cap; fun_prop

lemma cap_int : Integrable cap normal := by
  apply Integrable.mono' (integrable_const (1 : ℝ)) cap_cont.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (cap_nonneg x)] using cap_le_one x

lemma tail_nonzero (r : ℝ) : normal (Ioi r) ≠ 0 := by
  intro h
  have hz := (gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num)) h
  simpa using hz

lemma tail_positive (r : ℝ) : 0 < normal.real (Ioi r) :=
  ENNReal.toReal_pos (tail_nonzero r) (measure_ne_top _ _)

noncomputable def eta : ℝ := ∫ x, cap x ∂normal

lemma eta_pos : 0 < eta := by
  apply (integral_pos_iff_support_of_nonneg cap_nonneg cap_int).2
  apply lt_of_lt_of_le (pos_iff_ne_zero.mpr (tail_nonzero 1))
  apply measure_mono
  intro x hx
  have hs : 1 ≤ x ^ 2 := by nlinarith [show 1 < x from hx]
  change cap x ≠ 0
  simp [cap, min_eq_right hs]

lemma eta_le_one : eta ≤ 1 := by
  calc
    eta ≤ ∫ _ : ℝ, (1 : ℝ) ∂normal := integral_mono cap_int (integrable_const _) cap_le_one
    _ = 1 := by simp

lemma bounded_mean_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    (∫ x, f x ∂μ) / 2 ≤ μ.real {x | (∫ x, f x ∂μ) / 2 ≤ f x} := by
  let e : ℝ := ∫ x, f x ∂μ
  let S : Set Ω := {x | e / 2 ≤ f x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have he : 0 ≤ e := integral_nonneg h0
  have hfi : Integrable f μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x
  have hI : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hS
  have hpt : ∀ x, f x ≤ e / 2 + S.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      linarith [h1 x]
    · simp only [Set.indicator_of_notMem hx]
      have hx' : f x < e / 2 := lt_of_not_ge hx
      linarith
  have hi : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
    rw [integral_indicator hS]
    simp
  have hlim := integral_mono hfi ((integrable_const (e / 2)).add hI) hpt
  rw [integral_add' (integrable_const _) hI, hi] at hlim
  simp only [integral_const, smul_eq_mul] at hlim
  simp [Measure.real] at hlim
  change e / 2 ≤ μ.real S
  change e ≤ e / 2 + μ.real S at hlim
  linarith

noncomputable def avg {n m : ℕ} (i : Fin n) (a : Fin m → Fin n → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k, cap (a k i)

lemma avg_cont {n m : ℕ} (i : Fin n) : Continuous (avg (m := m) i) := by
  unfold avg
  exact continuous_const.mul (continuous_finset_sum _ fun k _ => cap_cont.comp (by fun_prop))

lemma avg_nonneg {n m : ℕ} (i : Fin n) (a : Fin m → Fin n → ℝ) : 0 ≤ avg i a :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun k _ => cap_nonneg _)

lemma avg_le_one {n m : ℕ} (hm : 0 < m) (i : Fin n)
    (a : Fin m → Fin n → ℝ) : avg i a ≤ 1 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ∑ k : Fin m, cap (a k i) ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ => cap_le_one _
      _ = (m : ℝ) := by simp
  calc
    avg i a ≤ (m : ℝ)⁻¹ * m := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hmR.le)
    _ = 1 := inv_mul_cancel₀ hmR.ne'

lemma avg_integral {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    ∫ a, avg i a ∂vecs n m = eta := by
  have hi : Integrable (fun x : Fin n → ℝ => cap (x i)) (vectorNormal n) := by
    exact integrable_comp_eval (μ := fun _ : Fin n => normal) (i := i) cap_int
  have hk (k : Fin m) : Integrable (fun a : Fin m → Fin n → ℝ => cap (a k i)) (vecs n m) := by
    exact integrable_comp_eval (μ := fun _ : Fin m => vectorNormal n) (i := k) hi
  have he (k : Fin m) : ∫ a : Fin m → Fin n → ℝ, cap (a k i) ∂vecs n m = eta := by
    change (∫ a, (fun x : Fin n → ℝ => cap (x i)) (a k) ∂Measure.pi (fun _ => vectorNormal n)) = eta
    rw [integral_comp_eval (μ := fun _ : Fin m => vectorNormal n) (i := k) hi.aestronglyMeasurable]
    change (∫ x, cap (x i) ∂Measure.pi (fun _ : Fin n => normal)) = eta
    rw [integral_comp_eval (μ := fun _ : Fin n => normal) (i := i) cap_int.aestronglyMeasurable]
    rfl
  unfold avg
  rw [integral_const_mul, integral_finset_sum _ (fun k _ => hk k)]
  simp_rw [he]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [hmR, mul_assoc]

lemma avg_event_lower {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    eta / 2 ≤ (vecs n m).real {a | eta / 2 ≤ avg i a} := by
  have h := bounded_mean_tail (vecs n m) (avg i) (avg_cont i).measurable
    (avg_nonneg i) (avg_le_one hm i)
  simpa only [avg_integral hm i] using h

end D7Covariance

namespace D7Covariance

noncomputable def weights (m : ℕ) : Measure (Fin m → ℝ) :=
  normal.map (fun z _ => z)

lemma diag_meas (m : ℕ) : Measurable (fun z : ℝ => fun _ : Fin m => z) := by fun_prop

instance weights_prob (m : ℕ) : IsProbabilityMeasure (weights m) := by
  unfold weights
  exact Measure.isProbabilityMeasure_map (diag_meas m).aemeasurable

lemma weights_marginal {m : ℕ} (k : Fin m) :
    (weights m).map (Function.eval k) = normal := by
  unfold weights
  rw [Measure.map_map (measurable_pi_apply k) (diag_meas m)]
  change Measure.map (id : ℝ → ℝ) normal = normal
  exact Measure.map_id

lemma upper_meas (n m : ℕ) (δ : ℝ) : MeasurableSet (upperEvent n m δ) := by
  apply IsClosed.measurableSet
  unfold upperEvent
  simp only [Set.setOf_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_le
  · fun_prop
  · exact continuous_const

lemma transport (n m : ℕ) :
    MeasurePreserving (Prod.map id (fun z : ℝ => fun _ : Fin m => z))
      ((vecs n m).prod normal) (samples n m (weights m)) := by
  have hd : MeasurePreserving (fun z : ℝ => fun _ : Fin m => z) normal (weights m) :=
    ⟨diag_meas m, rfl⟩
  exact (MeasurePreserving.id (vecs n m)).prod hd

lemma cutoff (z : ℝ) (hz : 4 / eta < z) : 2 < z ^ 2 * (eta / 2) := by
  have hR : 4 ≤ 4 / eta := (le_div_iff₀ eta_pos).mpr (by nlinarith [eta_le_one])
  have hz4 : 4 < z := lt_of_le_of_lt hR hz
  have hzeta : 4 < z * eta := (div_lt_iff₀ eta_pos).mp hz
  have hmul := mul_lt_mul hzeta hz4.le (by norm_num : (0 : ℝ) < 4)
    (by nlinarith : 0 ≤ z * eta)
  norm_num at hmul
  nlinarith

lemma fail_on_product {n m : ℕ} (hm : 0 < m) (i : Fin n)
    (a : Fin m → Fin n → ℝ) (z : ℝ)
    (ha : eta / 2 ≤ avg i a) (hz : 4 / eta < z) :
    (a, fun _ : Fin m => z) ∉ upperEvent n m 1 := by
  intro hu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : (m : ℝ) * (eta / 2) ≤ ∑ k, cap (a k i) :=
    (le_inv_mul_iff₀ hmR).mp ha
  have hv := hu (Pi.single i 1)
  have hupper : ∑ k, z ^ 2 * (a k i) ^ 2 ≤ (m : ℝ) * 2 := by
    norm_num [Pi.single_apply] at hv
    exact hv
  have hcap : z ^ 2 * ∑ k, cap (a k i) ≤ ∑ k, z ^ 2 * (a k i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (cap_le_sq _) (sq_nonneg z)
  have hbound := (mul_le_mul_of_nonneg_left hsum (sq_nonneg z)).trans (hcap.trans hupper)
  have hstrict := mul_lt_mul_of_pos_left (cutoff z hz) hmR
  nlinarith

lemma success_bound {n m : ℕ} (hm : 0 < m) (i : Fin n) :
    (samples n m (weights m)).real (upperEvent n m 1) ≤
      1 - (eta / 2) * normal.real (Ioi (4 / eta)) := by
  let μ := (vecs n m).prod normal
  let F := Prod.map (id : (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ))
    (fun z : ℝ => fun _ : Fin m => z)
  let S := F ⁻¹' upperEvent n m 1
  let A : Set (Fin m → Fin n → ℝ) := {a | eta / 2 ≤ avg i a}
  have hF : MeasurePreserving F μ (samples n m (weights m)) := transport n m
  have hS : MeasurableSet S := hF.measurable (upper_meas n m 1)
  have hsub : A ×ˢ Ioi (4 / eta) ⊆ Sᶜ := by
    rintro ⟨a, z⟩ ⟨ha, hz⟩
    exact fail_on_product hm i a z ha hz
  have hlow : (eta / 2) * normal.real (Ioi (4 / eta)) ≤ μ.real Sᶜ := by
    calc
      _ ≤ (vecs n m).real A * normal.real (Ioi (4 / eta)) :=
        mul_le_mul_of_nonneg_right (avg_event_lower hm i) ENNReal.toReal_nonneg
      _ = μ.real (A ×ˢ Ioi (4 / eta)) := (measureReal_prod_prod _ _).symm
      _ ≤ μ.real Sᶜ := measureReal_mono hsub
  have hcomp : μ.real S + μ.real Sᶜ = 1 := probReal_add_probReal_compl hS
  have htrans : (samples n m (weights m)).real (upperEvent n m 1) = μ.real S := by
    unfold Measure.real
    rw [← hF.map_eq, Measure.map_apply hF.measurable (upper_meas n m 1)]
  rw [htrans]
  linarith

theorem whole : ¬ type_of% @OMA.S_mo_232742.main := by
  intro h
  obtain ⟨C, hC, hrest⟩ := h 1 (by norm_num)
  let p : ℝ := (eta / 2) * normal.real (Ioi (4 / eta))
  have hp : 0 < p := mul_pos (half_pos eta_pos) (tail_positive _)
  obtain ⟨N, hN⟩ := hrest (p / 2) (half_pos hp)
  let n : ℕ := N + 1
  have hn : 0 < n := by omega
  obtain ⟨m, hmgt⟩ := exists_nat_gt (max (C * (n : ℝ)) 0)
  have hmR : (0 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hmgt
  have hm : 0 < m := by exact_mod_cast hmR
  have hcm : C * (n : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hmgt.le
  have hprob := hN n m hn (by omega) hm hcm (weights m) (by infer_instance) weights_marginal
  have hbound := success_bound hm (⟨0, hn⟩ : Fin n)
  change 1 - p / 2 ≤ _ at hprob
  change _ ≤ 1 - p at hbound
  linarith

end D7Covariance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232742.main) := D7Covariance.whole
