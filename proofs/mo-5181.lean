import OMAStatements.S_mo_5181

/-!
Whole-root counterexample for Andrew Stacey's uncountable direct sum question.
Credit: @jeremyfo #132724 for the statement; TaQ MO54487 for the bounded-multilinear
smoothness observation. The reciprocal-distance quadratic form and its full argument
below are our own; TaQ's answer explicitly supplies a counterexample on a different space.
-/
open Function Set Submodule Filter
open scoped ContDiff BigOperators Topology
noncomputable section
namespace Smooth5181
abbrev E := ℝ →₀ ℝ

lemma prescribe {v : ℕ → E} (hv : LinearIndependent ℝ v) :
    ∃ ψ : E →ₗ[ℝ] ℝ, ∀ n, ψ (v n) = (n : ℝ) := by
  let f : span ℝ (range v) →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun n : ℕ => (n : ℝ))).comp hv.repr
  obtain ⟨ψ, hψ⟩ := f.exists_extend
  refine ⟨ψ, fun n => ?_⟩
  let x : span ℝ (range v) := ⟨v n, subset_span (mem_range_self n)⟩
  have he := LinearMap.congr_fun hψ x
  change ψ (v n) = _ at he
  rw [he]
  change Finsupp.linearCombination ℝ (fun n : ℕ => (n : ℝ)) (hv.repr x) = _
  rw [hv.repr_eq_single n x rfl]
  simp

lemma weak_bounded_finite_support (s : Set E)
    (hb : ∀ ψ : E →ₗ[ℝ] ℝ, BddAbove (ψ '' s)) :
    ∃ T : Finset ℝ, ∀ x ∈ s, x.support ⊆ T := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℝ s
  have hfinite : b.Finite := by
    by_contra h
    have hi : b.Infinite := h
    let a := Set.Infinite.natEmbedding b hi
    let v : ℕ → E := fun n => (a n : E)
    have hv : LinearIndependent ℝ v := hli.comp a a.injective
    obtain ⟨ψ, hψ⟩ := prescribe hv
    obtain ⟨M, hM⟩ := hb ψ
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hbound : ψ (v n) ≤ M := hM ⟨v n, hbs (a n).property, rfl⟩
    rw [hψ] at hbound
    linarith
  let T : Set ℝ := ⋃ x ∈ b, (x.support : Set ℝ)
  have hT : T.Finite := hfinite.biUnion fun x hx => x.support.finite_toSet
  refine ⟨hT.toFinset, fun x hx i hi => ?_⟩
  have hxb : x ∈ span ℝ b := hspan.symm ▸ subset_span hx
  have hxT := Finsupp.span_le_supported_biUnion_support (R := ℝ) b hxb
  have hsub := (Finsupp.mem_supported ℝ x).mp hxT
  exact hT.mem_toFinset.mpr (hsub hi)

lemma curve_support (c : ℝ → E)
    (hc : ∀ ψ : E →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t => ψ (c t)) (x : ℝ) :
    ∃ T : Finset ℝ, ∀ t ∈ Icc (x-1) (x+1), (c t).support ⊆ T := by
  have hb : ∀ ψ : E →ₗ[ℝ] ℝ, BddAbove (ψ '' (c '' Icc (x-1) (x+1))) := by
    intro ψ
    simpa only [image_image, Function.comp_def] using
      isCompact_Icc.bddAbove_image (hc ψ).continuous.continuousOn
  obtain ⟨T, hT⟩ := weak_bounded_finite_support (c '' Icc (x-1) (x+1)) hb
  exact ⟨T, fun t ht => hT _ ⟨t, ht, rfl⟩⟩

def q (x : E) : ℝ := x.sum fun i a => x.sum fun j b => a*b/|i-j|

lemma q_finite (x : E) {T : Finset ℝ} (hT : x.support ⊆ T) :
    q x = ∑ i ∈ T, ∑ j ∈ T, x i*x j/|i-j| := by
  classical
  unfold q
  rw [x.sum_of_support_subset hT _ (by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  exact x.sum_of_support_subset hT _ (by simp)

lemma q_zero : q 0 = 0 := by simp [q]

lemma q_pair {i j : ℝ} (hij : i ≠ j) (t : ℝ) :
    q (Finsupp.single i t + Finsupp.single j t) = 2*t^2/|i-j| := by
  classical
  have hs : (Finsupp.single i t + Finsupp.single j t).support ⊆ {i,j} := by
    exact Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_single_subset.trans (by simp))
      (Finsupp.support_single_subset.trans (by simp)))
  rw [q_finite _ hs]
  simp [hij, hij.symm, Finsupp.single_apply, abs_sub_comm]
  ring

lemma smooth_of_local_support
    (hsupp : ∀ (c : ℝ → E),
      (∀ ψ : E →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t => ψ (c t)) →
      ∀ x, ∃ T : Finset ℝ, ∀ t ∈ Icc (x-1) (x+1), (c t).support ⊆ T)
    (c : ℝ → E)
    (hc : ∀ ψ : E →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t => ψ (c t)) :
    ContDiff ℝ ∞ fun t => q (c t) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨T,hT⟩ := hsupp c hc x
  have heval (i : ℝ) : ContDiff ℝ ∞ fun t => c t i := hc (Finsupp.lapply i)
  have hpoly : ContDiff ℝ ∞ fun t => ∑ i ∈ T, ∑ j ∈ T, c t i*c t j/|i-j| := by
    apply ContDiff.sum
    intro i hi
    apply ContDiff.sum
    intro j hj
    exact ((heval i).mul (heval j)).div_const _
  apply hpoly.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (show x-1<x by linarith) (show x<x+1 by linarith)] with t ht
  exact q_finite _ (hT t ht)

lemma close_pair {s : Set ℝ} (hs : ¬s.Countable) {δ : ℝ} (hδ : 0<δ) :
    ∃ i ∈ s, ∃ j ∈ s, i≠j ∧ |i-j|<δ := by
  by_contra! h
  apply hs
  apply (HereditarilyLindelofSpace.isLindelof s).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro i hi
  refine ⟨Metric.ball i δ, Metric.isOpen_ball, ?_⟩
  ext j
  simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
  constructor
  · rintro ⟨hd,hj⟩
    by_contra hne
    have hh := h i hi j hj (Ne.symm hne)
    rw [Real.dist_eq, abs_sub_comm] at hd
    linarith
  · rintro rfl
    exact ⟨by simpa using hδ, hi⟩

lemma bounded_uncountable (w : ℝ → ℝ) :
    ∃ n : ℕ, ¬ ({i | w i ≤ (n:ℝ)} : Set ℝ).Countable := by
  by_contra! h
  have heq : (⋃ n : ℕ, {i : ℝ | w i ≤ (n:ℝ)}) = univ := by
    ext i
    simp only [mem_iUnion, mem_setOf_eq, mem_univ, iff_true]
    exact exists_nat_ge (w i)
  have hc := Set.countable_iUnion h
  rw [heq] at hc
  exact Set.not_countable_univ hc

lemma no_seminorm :
    ¬ ∃ p : Seminorm ℝ E, ∀ y, p (y-0)<1 → |q y-q 0|<1 := by
  rintro ⟨p,hp⟩
  obtain ⟨n,hn⟩ := bounded_uncountable (fun i => p (Finsupp.single i 1))
  let t : ℝ := 1/(4*((n:ℝ)+1))
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨i,hi,j,hj,hij,hclose⟩ := close_pair hn (show 0<2*t^2 by positivity)
  let y : E := t • (Finsupp.single i 1 + Finsupp.single j 1)
  have hy : y = Finsupp.single i t + Finsupp.single j t := by simp [y, smul_add]
  have hpy : p (y-0)<1 := by
    simp only [sub_zero, y, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
    have hpadd := map_add_le_add p (Finsupp.single i 1) (Finsupp.single j 1)
    have hh : p (Finsupp.single i 1 + Finsupp.single j 1) ≤ 2*(n:ℝ) := by
      change p (Finsupp.single i 1) ≤ (n:ℝ) at hi
      change p (Finsupp.single j 1) ≤ (n:ℝ) at hj
      linarith
    calc
      t * p (Finsupp.single i 1 + Finsupp.single j 1) ≤ t * (2*(n:ℝ)) :=
        mul_le_mul_of_nonneg_left hh (le_of_lt ht)
      _ < 1 := by dsimp [t]; rw [one_div_mul_eq_div]; apply (div_lt_iff₀ (by positivity : 0<4*((n:ℝ)+1))).mpr; nlinarith
  have hlarge : 1 < q y := by
    rw [hy, q_pair hij]
    apply (lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hij))).mpr
    simpa using hclose
  have hsmall := hp y hpy
  rw [q_zero, sub_zero] at hsmall
  exact (not_lt_of_ge (le_trans (le_abs_self _) hsmall.le)) hlarge

end Smooth5181

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5181.main) := by
  intro H
  apply Smooth5181.no_seminorm
  exact H Smooth5181.q
    (fun c hc => Smooth5181.smooth_of_local_support Smooth5181.curve_support c hc)
    0 1 zero_lt_one
