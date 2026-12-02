import OMAStatements.S_mo_416529
import Mathlib

open OMA.S_mo_416529

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416529.main) := by
  intro H
  let f : Fin 2 → ℝ := fun u => u.val
  let p1 : Finset (Fin 2) → Fin 2 → ℝ := fun S u => if u ∈ S then 1 else 0
  let p2 : Finset (Fin 2) → Fin 2 → ℝ := fun S u => if u = 1 then 1 else 0
  have h := H (Fin 2) 1 (1 / 2) f p1 p2
  have hval : ∀ u, 0 ≤ f u ∧ f u ≤ 1 := by
    intro u; fin_cases u <;> norm_num [f]
  have samples1 : samples (Fin 2) 1 = {{0}, {1}} := by decide
  have samples2 : samples (Fin 2) 2 = {{0, 1}} := by decide
  have hp1 : ∀ S ∈ samples (Fin 2) 1, (∀ u, 0 ≤ p1 S u) ∧ ∑ u, p1 S u = 1 := by
    intro S hS
    rw [samples1] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> constructor
    all_goals try (intro u; fin_cases u <;> norm_num [p1])
    all_goals norm_num [p1, Fin.sum_univ_two]
  have hp2 : ∀ S ∈ samples (Fin 2) 2, (∀ u, 0 ≤ p2 S u) ∧ ∑ u, p2 S u = 1 := by
    intro S hS
    constructor
    · intro u; fin_cases u <;> norm_num [p2]
    · norm_num [p2, Fin.sum_univ_two]
  have hs1 : (1 - (1/2 : ℝ)) * ((samples (Fin 2) 1).card : ℝ) ≤
      successMass (Fin 2) p1 1 (goodBest (Fin 2) f) := by
    simp only [successMass, samples1]
    norm_num [goodBest, p1, f, Fin.sum_univ_two]
  have hs2 : (1 - (1/2 : ℝ)) * ((samples (Fin 2) 2).card : ℝ) ≤
      successMass (Fin 2) p2 2 (goodHalf (Fin 2) f 1) := by
    simp only [successMass, samples2]
    norm_num [goodHalf, p2, f, Fin.sum_univ_two]
    norm_num [Finset.filter_insert, Finset.filter_singleton]
  have heq := h (by norm_num) (by norm_num) (by norm_num) (by norm_num) hval hp1 hp2 hs1 hs2
  simp only [meanOutput, samples1, samples2] at heq
  norm_num [p1, p2, f, Fin.sum_univ_two] at heq
