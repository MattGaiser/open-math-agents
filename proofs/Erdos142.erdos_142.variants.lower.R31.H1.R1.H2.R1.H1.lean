import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1
import Mathlib.Tactic

open scoped BigOperators

/-! Pigeonhole cardinality. Parent: bennybuoy, PR87490.
Counting argument reused from my accepted colour92827 source. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R1.H1 := by
  classical
  intro N m _hm col
  let F : Fin m → ℕ := fun c => ((Finset.Icc 1 N).filter (fun x => col x = c)).card
  obtain ⟨c, _hc, hmax⟩ := Finset.univ.exists_max_image F
    ⟨col 0, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  have hsum : ∑ c : Fin m, F c = N := by
    calc
      _ = ∑ x ∈ Finset.Icc 1 N,
          ∑ c : Fin m, if col x = c then (1 : ℕ) else 0 := by
        simp only [F, Finset.card_filter]
        rw [Finset.sum_comm]
      _ = ∑ _x ∈ Finset.Icc 1 N, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _hx
        simp
      _ = N := by simp
  calc
    N = ∑ c : Fin m, F c := hsum.symm
    _ ≤ ∑ _j : Fin m, F c := Finset.sum_le_sum hmax
    _ = F c * m := by simp [Nat.mul_comm]
