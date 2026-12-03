import OMAStatements.S_mo_375379

open Finset Set MeasureTheory
open scoped BigOperators

open OMA.S_mo_375379

namespace D7Independence

noncomputable def momentL (n : ℕ) : (Index n → ℝ) →ₗ[ℝ] (Index n → ℝ) where
  toFun := moment
  map_add' x y := by ext s; simp [moment, Finset.sum_add_distrib]
  map_smul' c x := by ext s; simp [moment, Finset.mul_sum]

lemma moment_injective (n : ℕ) : Function.Injective (momentL n) := by
  intro x y h
  ext s
  have hx := IncidenceAlgebra.moebius_inversion_top x (moment x) (fun _ => rfl) s
  have hy := IncidenceAlgebra.moebius_inversion_top y (moment y) (fun _ => rfl) s
  change moment x = moment y at h
  rw [h] at hx
  exact hx.trans hy.symm

noncomputable def momentE (n : ℕ) : (Index n → ℝ) ≃L[ℝ] (Index n → ℝ) :=
  (LinearEquiv.ofInjectiveEndo (momentL n) (moment_injective n)).toContinuousLinearEquiv

@[simp] lemma momentE_apply (n : ℕ) (x : Index n → ℝ) : momentE n x = moment x := rfl

abbrev Free (n k : ℕ) := {s : Index n // s.card = 1 ∨ k < s.card}

instance (n k : ℕ) : Fintype (Free n k) := by unfold Free; infer_instance

def single {n k : ℕ} (i : Fin n) : Free n k := ⟨{i}, Or.inl (Finset.card_singleton i)⟩

noncomputable def complete {n k : ℕ} (z : Free n k → ℝ) (s : Index n) : ℝ :=
  if h : s.card = 1 ∨ k < s.card then z ⟨s, h⟩ else ∏ i ∈ s, z (single i)

@[simp] lemma complete_free {n k : ℕ} (z : Free n k → ℝ) (s : Free n k) :
    complete z s.val = z s := by
  rw [complete, dif_pos s.property]

@[simp] lemma complete_single {n k : ℕ} (z : Free n k → ℝ) (i : Fin n) :
    complete z {i} = z (single i) := by simp [complete, single]

noncomputable def param {n k : ℕ} (z : Free n k → ℝ) : Index n → ℝ :=
  (momentE n).symm (complete z)

@[simp] lemma moment_param {n k : ℕ} (z : Free n k → ℝ) :
    moment (param z) = complete z := (momentE n).apply_symm_apply _

noncomputable def projectL (n k : ℕ) : (Index n → ℝ) →ₗ[ℝ] (Free n k → ℝ) :=
  LinearMap.pi fun s => (LinearMap.proj s.val).comp (momentL n)

@[simp] lemma projectL_apply {n k : ℕ} (x : Index n → ℝ) (s : Free n k) :
    projectL n k x s = moment x s.val := rfl

lemma project_param {n k : ℕ} (z : Free n k → ℝ) : projectL n k (param z) = z := by
  ext s
  simp only [projectL_apply, moment_param, complete_free]

lemma contDiff_complete (n k : ℕ) : ContDiff ℝ 1 (@complete n k) := by
  apply contDiff_pi.mpr
  intro s
  by_cases h : s.card = 1 ∨ k < s.card
  · simpa only [complete, dif_pos h] using contDiff_apply ℝ ℝ (⟨s, h⟩ : Free n k)
  · simpa only [complete, dif_neg h] using
      (contDiff_prod fun i (_ : i ∈ s) => contDiff_apply ℝ ℝ (single i : Free n k))

lemma contDiff_param (n k : ℕ) : ContDiff ℝ 1 (@param n k) :=
  (momentE n).symm.contDiff.comp (contDiff_complete n k)

lemma param_of_valid {n k : ℕ} (hk : 1 ≤ k) {x : Index n → ℝ} (hx : valid (k := k) x) :
    param (projectL n k x) = x := by
  apply (momentE n).injective
  rw [momentE_apply, moment_param, momentE_apply]
  ext s
  by_cases h : s.card = 1 ∨ k < s.card
  · rw [complete, dif_pos h]
    rfl
  · have hs : s.card ≤ k := by omega
    simpa only [complete, dif_neg h, projectL_apply, single] using (hx.2 s hs).symm

lemma param_valid {n k : ℕ} (hk : 1 ≤ k) (z : Free n k → ℝ)
    (hz : ∀ s, 0 < param z s) : valid (k := k) (param z) := by
  refine ⟨hz, ?_⟩
  intro s hs
  rw [moment_param]
  by_cases h : s.card = 1 ∨ k < s.card
  · have hc : s.card = 1 := h.resolve_right (by omega)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    simp
  · simp [complete, h, single]


lemma moment_uniform {n : ℕ} (s : Index n) :
    moment (fun _ : Index n => (1 / 2 : ℝ) ^ n) s = (1 / 2 : ℝ) ^ s.card := by
  have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
  have hc : (Finset.Ici s).card = 2 ^ (n - s.card) := by
    rw [Finset.Ici_eq_Icc]
    simpa using Finset.card_Icc_finset (Finset.subset_univ s)
  simp only [moment, Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat]
  rw [one_div, inv_pow, inv_pow]
  field_simp
  rw [← pow_add, Nat.sub_add_cancel hs]

lemma uniform_valid (n k : ℕ) : valid (k := k) (fun _ : Index n => (1 / 2 : ℝ) ^ n) := by
  refine ⟨fun _ => by positivity, fun s _ => ?_⟩
  simp only [moment_uniform, Finset.card_singleton, pow_one, Finset.prod_const]

lemma count_card (n j : ℕ) :
    (Finset.univ.filter fun s : Index n => s.card = j).card = Nat.choose n j := by
  have h : (Finset.univ.filter fun s : Index n => s.card = j) =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext s
    simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma count_low (n k : ℕ) :
    (Finset.univ.filter fun s : Index n => s.card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Index n))
    (Finset.range (k + 1)) Finset.card
  simp only [Finset.mem_range, Nat.lt_succ_iff] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  exact count_card n j

lemma card_free (n k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Free n k) =
      2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) := by
  classical
  let A := Finset.univ.filter fun s : Index n => s.card ≤ k
  let B := Finset.univ.filter fun s : Index n => s.card = 1
  have hBA : B ⊆ A := by
    intro s hs
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have heq : (Finset.univ.filter fun s : Index n => s.card = 1 ∨ k < s.card) =
      Finset.univ \ (A \ B) := by
    ext s
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    omega
  change Fintype.card {s : Index n // s.card = 1 ∨ k < s.card} = _
  rw [Fintype.card_subtype, heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset hBA]
  have hA : A.card = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := count_low n k
  have hB : B.card = n := by simpa [B] using count_card n 1
  rw [hA, hB]
  simp

noncomputable def domain (n k : ℕ) : Set (Free n k → ℝ) := {z | ∀ s, 0 < param z s}

lemma domain_open (n k : ℕ) : IsOpen (domain n k) := by
  have h : IsOpen (⋂ s : Index n, {z : Free n k → ℝ | 0 < param z s}) :=
    isOpen_iInter_of_finite fun s : Index n =>
    isOpen_lt continuous_const ((continuous_apply s).comp (contDiff_param n k).continuous)
  simpa only [domain, Set.setOf_forall] using h

lemma domain_nonempty (n k : ℕ) (hk : 1 ≤ k) : (domain n k).Nonempty := by
  let x : Index n → ℝ := fun _ => (1 / 2 : ℝ) ^ n
  refine ⟨projectL n k x, ?_⟩
  change ∀ s, 0 < param (projectL n k x) s
  rw [param_of_valid hk (uniform_valid n k)]
  intro s
  positivity

lemma valid_eq_image (n k : ℕ) (hk : 1 ≤ k) :
    {x : Index n → ℝ | valid (k := k) x} = param '' domain n k := by
  ext x
  constructor
  · intro hx
    refine ⟨projectL n k x, ?_, param_of_valid hk hx⟩
    change ∀ s, 0 < param (projectL n k x) s
    rw [param_of_valid hk hx]
    exact hx.1
  · rintro ⟨z, hz, rfl⟩
    exact param_valid hk z hz

lemma dimension_free (n k : ℕ) (hk : 1 ≤ k) :
    dimH {x : Index n → ℝ | valid (k := k) x} = Fintype.card (Free n k) := by
  obtain ⟨z₀, hz₀⟩ := domain_nonempty n k hk
  have hdim : dimH (domain n k) = Fintype.card (Free n k) := by
    simpa using Real.dimH_of_mem_nhds ((domain_open n k).mem_nhds hz₀)
  rw [valid_eq_image n k hk]
  apply le_antisymm
  · calc
      dimH (param '' domain n k) ≤ dimH (domain n k) := by
        apply dimH_image_le_of_locally_lipschitzOn
        intro z _
        obtain ⟨K, t, ht, hLip⟩ := (contDiff_param n k).contDiffAt.exists_lipschitzOnWith (x := z)
        exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩
      _ = _ := hdim
  · let P := (projectL n k).toContinuousLinearMap
    have himage : P '' (param '' domain n k) = domain n k := by
      ext z
      constructor
      · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
        change projectL n k (param w) ∈ domain n k
        simpa only [project_param] using hw
      · intro hz
        exact ⟨param z, ⟨z, hz, rfl⟩, project_param z⟩
    have h := P.lipschitz.dimH_image_le (param '' domain n k)
    rw [himage, hdim] at h
    exact h

theorem whole (n k : ℕ) (hk : 1 ≤ k) (_hkn : k ≤ n) :
    dimH {x : Index n → ℝ | valid (k := k) x} =
      (2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) : ℕ) := by
  rw [dimension_free n k hk, card_free n k hk]

end D7Independence

theorem OMA.solution : type_of% @OMA.S_mo_375379.main := D7Independence.whole
