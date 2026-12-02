import OMAStatements.S_mo_447167
import Mathlib.Tactic

namespace D8CubicMinima
open OMA.S_mo_447167

lemma identity (c : Fin 10 → ℝ) (p q : ℝ × ℝ) (h : ℝ) :
    (1+h)*(cubic c (p+h • (q-p))-cubic c p) +
    (1-h)*(cubic c (p-h • (q-p))-cubic c p) +
    (1-h)*(cubic c (q+h • (q-p))-cubic c q) +
    (1+h)*(cubic c (q-h • (q-p))-cubic c q) = 0 := by
  simp only [cubic,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma small (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (r : ℝ × ℝ) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ h*‖r‖ < ε ∧ h*‖r‖ < δ := by
  let e := min ε δ
  have he : 0 < e := lt_min hε hδ
  have hn : 0 ≤ ‖r‖ := norm_nonneg _
  have hd : 0 < 2*(‖r‖+1) := by positivity
  let h := min (1/2 : ℝ) (e/(2*(‖r‖+1)))
  have hh : 0 < h := lt_min (by norm_num) (div_pos he hd)
  have hl : h ≤ (1/2 : ℝ) := min_le_left _ _
  have hr : h ≤ e/(2*(‖r‖+1)) := min_le_right _ _
  have hm := (le_div_iff₀ hd).mp hr
  have hb : h*‖r‖ < e := by nlinarith
  exact ⟨h,hh,by linarith,lt_of_lt_of_le hb (min_le_left _ _),lt_of_lt_of_le hb (min_le_right _ _)⟩

lemma shifted_dist (p r : ℝ × ℝ) (h : ℝ) :
    dist (p+h • r) p=|h| * ‖r‖ ∧ dist (p-h • r) p=|h| * ‖r‖ := by
  constructor
  · simp [dist_eq_norm,norm_smul,Real.norm_eq_abs]
  · have he : p-h • r-p=-(h • r) := by abel
    rw [dist_eq_norm,he,norm_neg,norm_smul,Real.norm_eq_abs]

lemma solution (c : Fin 10 → ℝ) (p q : ℝ × ℝ)
    (hp : StrictLocMin (cubic c) p) (hq : StrictLocMin (cubic c) q) : p=q := by
  by_contra hpq
  obtain ⟨ε,hε,hp⟩ := hp
  obtain ⟨δ,hδ,hq⟩ := hq
  obtain ⟨h,hh,hh1,he,hδ'⟩ := small ε δ hε hδ (q-p)
  have hr : q-p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hs : h • (q-p) ≠ 0 := smul_ne_zero hh.ne' hr
  have hn1 : p+h • (q-p) ≠ p := by simpa using hs
  have hn2 : p-h • (q-p) ≠ p := by simpa using hs
  have hn3 : q+h • (q-p) ≠ q := by simpa using hs
  have hn4 : q-h • (q-p) ≠ q := by simpa using hs
  have hpdist := shifted_dist p (q-p) h
  have hqdist := shifted_dist q (q-p) h
  rw [abs_of_pos hh] at hpdist hqdist
  have h1 := hp (p+h • (q-p)) hn1 (by rw [hpdist.1];exact he)
  have h2 := hp (p-h • (q-p)) hn2 (by rw [hpdist.2];exact he)
  have h3 := hq (q+h • (q-p)) hn3 (by rw [hqdist.1];exact hδ')
  have h4 := hq (q-h • (q-p)) hn4 (by rw [hqdist.2];exact hδ')
  have ht1 := mul_pos (by linarith : 0 < 1+h) (sub_pos.mpr h1)
  have ht2 := mul_pos (by linarith : 0 < 1-h) (sub_pos.mpr h2)
  have ht3 := mul_pos (by linarith : 0 < 1-h) (sub_pos.mpr h3)
  have ht4 := mul_pos (by linarith : 0 < 1+h) (sub_pos.mpr h4)
  have hid := identity c p q h
  linarith

end D8CubicMinima

theorem OMA.solution : type_of% @OMA.S_mo_447167.main := D8CubicMinima.solution
