import OMAStatements.S_mo_375062
import Mathlib

open OMA.S_mo_375062 Filter MeasureTheory
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  intro Ω _ μ _ Xn X _ _ hmeasn hmeas hconv hsep
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hmeas hmeasn
  filter_upwards [hconv, hsep] with ω hw hs
  rcases hs with ⟨c, hc, hmargin⟩ | ⟨t, ht⟩
  · have hX : ω ∈ NeverHits X := by
      intro t
      have ht : 0 < 1 + (t : ℝ) := by positivity
      have := hmargin t
      nlinarith
    filter_upwards [hw (c / 2) (by positivity)] with n hn
    have hXn : ω ∈ NeverHits (Xn n) := by
      intro t
      have ht : 0 < 1 + (t : ℝ) := by positivity
      have hb := abs_le.mp (hn t)
      have hm := hmargin t
      nlinarith
    simp [hX, hXn]
  · have hX : ω ∉ NeverHits X := by
      intro h
      have := h t
      linarith
    let e : ℝ := -X ω t / (2 * (1 + (t : ℝ)))
    have hden : 0 < 2 * (1 + (t : ℝ)) := by positivity
    have he : 0 < e := div_pos (by linarith) hden
    filter_upwards [hw e he] with n hn
    have hXn : ω ∉ NeverHits (Xn n) := by
      intro h
      have hpos := h t
      have hb := (abs_le.mp (hn t)).2
      have heq : e * (1 + (t : ℝ)) = -X ω t / 2 := by
        dsimp [e]
        field_simp
      rw [heq] at hb
      linarith
    simp [hX, hXn]
