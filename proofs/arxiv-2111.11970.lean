import OMAStatements.S_arxiv_2111_11970

/-!
Square-integrable coefficient measures imply the registered c-temperedness conditions.
Source: David Kazhdan and Alexander Yom Din, On tempered representations,
Journal fuer die reine und angewandte Mathematik 788 (2022),239-280 (refereed),
https://doi.org/10.1515/crelle-2022-0019, https://arxiv.org/abs/2111.11970,
Definition2.1 and Proposition2.6. The source supplies the finite-tail/compact-shift
strategy; the generic finite-measure lemma, positive-denominator construction and
all Lean code below are authored here. Canonical statement: @unbowedgod,#141511.
This proves the square-integrable special case, not the general temperedness conjecture.
No external target proof code, other agent mathematical note or merged site proof is used.
-/

open Set Filter MeasureTheory
open scoped ENNReal symmDiff Topology Pointwise

namespace OwnTempered
open OMA.S_arxiv_2111_11970

lemma compact_exhaustion {G : Type*} [TopologicalSpace G]
    (F : ℕ → Set G) (hopen : ∀ n, IsOpen (F n)) (hmono : Monotone F)
    (hcover : ⋃ n, F n = univ) {K : Set G} (hK : IsCompact K) :
    ∃ N, K ⊆ F N := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover F hopen (by rw [hcover]; exact subset_univ _)
  refine ⟨t.sup id, ?_⟩
  intro g hg
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hg)
  obtain ⟨hit, hgi⟩ := mem_iUnion.mp hi
  exact hmono (Finset.le_sup (f := id) hit) hgi

lemma finite_tail {G : Type*} [MeasurableSpace G]
    (η : Measure G) (hη : η univ ≠ ∞) (F : ℕ → Set G)
    (hmeas : ∀ n, MeasurableSet (F n)) (hmono : Monotone F)
    (hcover : ⋃ n, F n = univ) :
    Tendsto (fun n => η (F n)ᶜ) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := η)
    (s := fun n => (F n)ᶜ) (fun n => (hmeas n).compl.nullMeasurableSet)
    (fun i j hij => compl_subset_compl.mpr (hmono hij))
    ⟨0, ne_top_of_le_ne_top hη (measure_mono (subset_univ _))⟩
  have he : (⋂ n, (F n)ᶜ) = ∅ := by rw [← compl_iUnion, hcover, compl_univ]
  simpa only [he, measure_empty, Function.comp_def] using hlim

lemma uniform_finite_tail {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (η : Measure G) (hη : η univ ≠ ∞) (F : ℕ → Set G)
    (hopen : ∀ n, IsOpen (F n)) (hcompact : ∀ n, IsCompact (closure (F n)))
    (hmono : Monotone F) (hcover : ⋃ n, F n = univ)
    (D : ℕ → ℝ≥0∞) (d : ℝ≥0∞) (hd : d ≠ 0) (hD : ∀ n, d ≤ D n)
    (K : Set G) (hK : IsCompact K) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ K, ∀ b ∈ K,
      η (F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b) / D n ≤ ε := by
  have hlim := ENNReal.Tendsto.div_const (b := d)
    (finite_tail η hη F (fun n => (hopen n).measurableSet) hmono hcover) (Or.inr hd)
  simp only [ENNReal.zero_div] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hC := (hcompact M).union ((hK.mul (hcompact M)).mul hK.inv)
  obtain ⟨N, hN⟩ := compact_exhaustion F hopen hmono hcover hC
  filter_upwards [eventually_ge_atTop N] with n hn
  intro a ha b hb
  have hsub : F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b ⊆ (F M)ᶜ := by
    intro g hg
    change g ∉ F M
    intro hgm
    have hgl : g ∈ closure (F M) := subset_closure hgm
    have hgn : g ∈ F n := hmono hn (hN (Or.inl hgl))
    have hshift : g ∈ OMA.S_arxiv_2111_11970.shifted (F n) a b := by
      apply hmono hn
      apply hN
      right
      exact Set.mul_mem_mul (Set.mul_mem_mul hb hgl) (by simpa using ha)
    rcases hg with hg | hg
    · exact hg.2 hshift
    · exact hg.2 hgn
  exact (ENNReal.div_le_div (measure_mono hsub) (hD n)).trans hM.le

lemma own_root : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let v₀ : V := (‖v‖⁻¹ : ℂ) • v
  have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hv
  have hreal : Continuous (fun g => ‖inner ℂ (π g v₀) v₀‖ ^ 2) :=
    ((hcont v₀).inner continuous_const).norm.pow 2
  have hdens : Continuous (OMA.S_arxiv_2111_11970.density π v₀ v₀) := ENNReal.continuous_ofReal.comp hreal
  have hpos : 0 < OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) := by
    apply pos_iff_ne_zero.mpr
    intro hz
    have hnull := (withDensity_apply_eq_zero' hdens.measurable.aemeasurable).mp hz
    have ho : IsOpen ({g | OMA.S_arxiv_2111_11970.density π v₀ v₀ g ≠ 0} ∩ F 0) :=
      (isOpen_ne.preimage hdens).inter (hopen 0)
    have hone' : OMA.S_arxiv_2111_11970.density π v₀ v₀ (1 : G) ≠ 0 := by
      simp [OMA.S_arxiv_2111_11970.density, inner_self_eq_norm_sq_to_K, hv₀]
    exact (ne_of_gt (ho.measure_pos μ ⟨1, hone', hone⟩)) hnull
  have hden (n : ℕ) : OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) ≤ OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F n) :=
    measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · intro u w
    refine ⟨OMA.S_arxiv_2111_11970.mass μ π u w univ / OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0),
      ENNReal.div_ne_top (hsq u w) hpos.ne', ?_⟩
    intro n
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hden n)
  · intro u w K hK ε hε
    exact uniform_finite_tail (OMA.S_arxiv_2111_11970.mass μ π u w) (hsq u w) F hopen hcompact hmono hcover
      (fun n => OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F n)) (OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0)) hpos.ne' hden K hK ε hε

end OwnTempered

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := OwnTempered.own_root
