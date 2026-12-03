import OMAStatements.S_mo_80910
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic




namespace D7Barrier80910

open Set MeasureTheory
open OMA.S_mo_80910

def U : Set ℂ := {z | 2 < z.im}
def V : Set ℂ := {z | z.re < 0}
def W : Set ℂ := {z | 0 < z.re}
def D : Set ℂ := (U ∪ V) ∪ W

lemma domain : Domain D := by
  have hU : Convex ℝ U := (convex_Ioi (2 : ℝ)).linear_preimage Complex.imLm
  have hV : Convex ℝ V := (convex_Iio (0 : ℝ)).linear_preimage Complex.reLm
  have hW : Convex ℝ W := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hUc : IsConnected U := hU.isConnected ⟨3 * Complex.I, by norm_num [U]⟩
  have hVc : IsConnected V := hV.isConnected ⟨-1, by norm_num [V]⟩
  have hWc : IsConnected W := hW.isConnected ⟨1, by norm_num [W]⟩
  have hUV : (U ∩ V).Nonempty := ⟨-1 + 3 * Complex.I, by norm_num [U, V]⟩
  have hUVc : IsConnected (U ∪ V) := IsConnected.union hUV hUc hVc
  have hUW : ((U ∪ V) ∩ W).Nonempty := ⟨1 + 3 * Complex.I, by norm_num [U, V, W]⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ((isOpen_lt continuous_const Complex.continuous_im).union
      (isOpen_lt Complex.continuous_re continuous_const)).union
      (isOpen_lt continuous_const Complex.continuous_re)
  · exact IsConnected.union hUW hUVc hWc
  · exact ⟨-1, by norm_num [D, U, V, W]⟩

lemma two_segment_bound (p : ℝ → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (dist (p 0) (p s) + dist (p s) (p 1)) ≤
      eVariationOn p (Icc (0 : ℝ) 1) := by
  have h0 := eVariationOn.edist_le p (s := Icc (0 : ℝ) s)
    (show 0 ∈ Icc (0 : ℝ) s from ⟨le_rfl, hs.1⟩)
    (show s ∈ Icc (0 : ℝ) s from ⟨hs.1, le_rfl⟩)
  have h1 := eVariationOn.edist_le p (s := Icc s (1 : ℝ))
    (show s ∈ Icc s (1 : ℝ) from ⟨le_rfl, hs.2⟩)
    (show 1 ∈ Icc s (1 : ℝ) from ⟨hs.2, le_rfl⟩)
  have hsplit : eVariationOn p (Icc (0 : ℝ) s) + eVariationOn p (Icc s 1) =
      eVariationOn p (Icc (0 : ℝ) 1) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc p (s := univ) hs.1 hs.2 (mem_univ s)
  rw [ENNReal.ofReal_add (dist_nonneg) (dist_nonneg)]
  simpa only [edist_dist] using (add_le_add h0 h1).trans_eq hsplit

lemma no_short : ¬ ShortPath D ∅ (-1) 1 1 := by
  rintro ⟨p, hp, hp0, hp1, hD, hv⟩
  have hc : ContinuousOn (fun s => (p s).re) (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn hp
  have hbetween : (0 : ℝ) ∈ Icc ((p 0).re) ((p 1).re) := by
    rw [hp0, hp1]
    norm_num
  obtain ⟨s, hs, hre⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hbetween
  have hmem : p s ∈ D := (hD s hs).1
  have him : 2 < (p s).im := by
    change (2 < (p s).im ∨ (p s).re < 0) ∨ 0 < (p s).re at hmem
    rcases hmem with (h | h) | h
    · exact h
    · linarith
    · linarith
  have hd0 : (p s).im ≤ dist (p 0) (p s) := by
    rw [dist_comm, dist_eq_norm, hp0]
    have hh := (le_abs_self (p s - (-1 : ℂ)).im).trans (Complex.abs_im_le_norm _)
    simpa only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero] using hh
  have hd1 : (p s).im ≤ dist (p s) (p 1) := by
    rw [dist_eq_norm, hp1]
    have hh := (le_abs_self (p s - (1 : ℂ)).im).trans (Complex.abs_im_le_norm _)
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using hh
  have hd01 : dist (-1 : ℂ) 1 = 2 := by norm_num [dist_eq_norm]
  have hl := (two_segment_bound p hs).trans hv
  rw [hd01] at hl
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hl
  have hlen : dist (p 0) (p s) + dist (p s) (p 1) ≤ 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3)).mp hl
  linarith

theorem whole :
    ¬ (∀ (D A : Set ℂ), Domain D → A ⊆ D → NullProjections A →
      ∀ x y : ℂ, x ∈ D \ A → y ∈ D \ A →
        ∀ ε : ℝ, 0 < ε → ShortPath D A x y ε) := by
  intro h
  apply no_short
  apply h D ∅ domain (empty_subset D)
  · simp [NullProjections]
  · norm_num [D, U, V, W]
  · norm_num [D, U, V, W]
  · norm_num

end D7Barrier80910


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := D7Barrier80910.whole
