import OMAStatements.S_mo_461163
import Mathlib

open OMA.S_mo_461163

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  constructor
  · refine ⟨0, 0, 0, ?_, ?_⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro x y
      norm_num
    · rintro ⟨p, hp, h⟩
      have := h 0 (by norm_num)
      norm_num at this
  · refine ⟨-1, ?_, ?_⟩
    · refine ⟨1, by norm_num, ?_⟩
      intro D hD h01 h10
      rw [h01]
      norm_num
    · rintro ⟨p, hp, h⟩
      let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
      have hD : contraction D := by
        intro x y
        simp [D, Matrix.cons_val_zero, Matrix.cons_val_one]
        positivity
      have hh := h D hD
      norm_num [D] at hh
