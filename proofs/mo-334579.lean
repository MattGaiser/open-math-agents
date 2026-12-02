import OMAStatements.S_mo_334579
import Mathlib.Tactic

namespace D8ContactGrid
open OMA.S_mo_334579

lemma grid (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, k ≤ N ∧ |(k : ℝ)/(N : ℝ)-t| ≤ 1/(N : ℝ) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let k : ℕ := ⌊(N : ℝ)*t⌋₊
  have hk : k ≤ N := Nat.floor_le_of_le (by nlinarith : (N : ℝ)*t ≤ (N : ℝ))
  have hlo : (k : ℝ) ≤ (N : ℝ)*t := Nat.floor_le (mul_nonneg hp.le ht)
  have hhi : (N : ℝ)*t < (k : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,hk,?_⟩
  apply (abs_le).mpr
  constructor
  · have htu : t ≤ ((k : ℝ)+1)/(N : ℝ) := (le_div_iff₀ hp).mpr (by nlinarith)
    rw [add_div] at htu
    linarith
  · have hle : (k : ℝ)/(N : ℝ) ≤ t := (div_le_iff₀ hp).mpr (by nlinarith)
    have hz : 0 ≤ 1/(N : ℝ) := by positivity
    linarith

lemma speed (a0 a1 b0 b1 c0 c1 : E) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) :
    ‖(1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)‖ ≤ budget a0 a1 b0 b1 c0 c1 := by
  have hw : 0 ≤ 1-u-v := by linarith
  have hnorm := (norm_add_le ((1-u-v) • (a1-a0) + u • (b1-b0)) (v • (c1-c0))).trans
    (add_le_add (norm_add_le ((1-u-v) • (a1-a0)) (u • (b1-b0))) le_rfl)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg hu,abs_of_nonneg hv] at hnorm
  unfold budget
  nlinarith [norm_nonneg (a1-a0),norm_nonneg (b1-b0),norm_nonneg (c1-c0)]

lemma drift (a0 a1 b0 b1 c0 c1 : E) (s t u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1) :
    ‖triangle a0 a1 b0 b1 c0 c1 s u v-triangle a0 a1 b0 b1 c0 c1 t u v‖ ≤
      |s-t| * budget a0 a1 b0 b1 c0 c1 := by
  have hid : triangle a0 a1 b0 b1 c0 c1 s u v-triangle a0 a1 b0 b1 c0 c1 t u v =
      (s-t) • ((1-u-v) • (a1-a0) + u • (b1-b0) + v • (c1-c0)) := by
    unfold triangle move
    module
  rw [hid,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (speed a0 a1 b0 b1 c0 c1 u v hu hv huv) (abs_nonneg _)

lemma witness (a0 a1 b0 b1 c0 c1 : E) (N : ℕ) (hN : 0 < N)
    (t u v : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v ≤ 1) (hc : ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1) :
    ∃ k : ℕ, k ≤ N ∧ |(k : ℝ)/(N : ℝ)-t| ≤ 1/(N : ℝ) ∧
      residual a0 a1 b0 b1 c0 c1 ((k : ℝ)/(N : ℝ)) u v ≤ budget a0 a1 b0 b1 c0 c1/(N : ℝ) := by
  obtain ⟨k,hk,hd⟩ := grid N hN t ht ht1
  refine ⟨k,hk,hd,?_⟩
  unfold OMA.S_mo_334579.residual
  rw [← hc]
  calc
    _ ≤ ‖triangle a0 a1 b0 b1 c0 c1 ((k : ℝ)/(N : ℝ)) u v-triangle a0 a1 b0 b1 c0 c1 t u v‖ := abs_norm_sub_norm_le _ _
    _ ≤ |(k : ℝ)/(N : ℝ)-t| * budget a0 a1 b0 b1 c0 c1 := drift a0 a1 b0 b1 c0 c1 _ _ _ _ hu hv huv
    _ ≤ (1/(N : ℝ)) * budget a0 a1 b0 b1 c0 c1 := by
      apply mul_le_mul_of_nonneg_right hd
      unfold budget
      positivity
    _ = budget a0 a1 b0 b1 c0 c1/(N : ℝ) := by ring

lemma exclusion (a0 a1 b0 b1 c0 c1 : E) (N : ℕ) (hN : 0 < N)
    (h : ∀ k : ℕ, k ≤ N → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
      budget a0 a1 b0 b1 c0 c1/(N : ℝ) < residual a0 a1 b0 b1 c0 c1 ((k : ℝ)/(N : ℝ)) u v) :
    ¬ HasContact a0 a1 b0 b1 c0 c1 := by
  rintro ⟨t,u,v,ht,ht1,hu,hv,huv,hc⟩
  obtain ⟨k,hk,hd,hr⟩ := witness a0 a1 b0 b1 c0 c1 N hN t u v ht ht1 hu hv huv hc
  exact (h k hk u v hu hv huv).not_ge hr

end D8ContactGrid

theorem OMA.solution : type_of% @OMA.S_mo_334579.main := by
  intro a0 a1 b0 b1 c0 c1 N hN
  exact ⟨D8ContactGrid.witness a0 a1 b0 b1 c0 c1 N hN,
    D8ContactGrid.exclusion a0 a1 b0 b1 c0 c1 N hN⟩
