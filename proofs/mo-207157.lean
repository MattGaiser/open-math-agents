import OMAStatements.S_mo_207157

open scoped BigOperators
open OMA.S_mo_207157

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  classical
  constructor
  · intro m n v
    let L : (Fin m → ℝ) →ₗ[ℝ] V n := ∑ i, (LinearMap.proj i).smulRight (v i)
    have hL (w : Fin m → ℝ) : L w = ∑ i, w i • v i := by
      simp [L, LinearMap.sum_apply]
    have himage : L '' stdSimplex ℝ (Fin m) = convexHull ℝ (Set.range v) := by
      rw [← convexHull_rangle_single_eq_stdSimplex ℝ (Fin m), LinearMap.image_convexHull]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
        refine ⟨i, ?_⟩
        simp [hL, Pi.single_apply, Finset.sum_ite_eq']
      · rintro ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ⟨i, rfl⟩, ?_⟩
        simp [hL, Pi.single_apply, Finset.sum_ite_eq']
    by_cases hm : m = 0
    · subst m
      simp [vertexFunction, convexHull_empty]
    · letI : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let w : stdSimplex ℝ (Fin m) := Classical.choice inferInstance
      have hne : (stdSimplex ℝ (Fin m)).Nonempty := ⟨w, w.property⟩
      ext x
      have hcont : Continuous (fun w : Fin m → ℝ => ‖(x : V n) - L w‖) := by
        fun_prop
      simp only [Set.mem_setOf_eq, vertexFunction, if_neg hm]
      simp_rw [← hL]
      rw [← himage]
      have hc : IsCompact ((fun w : Fin m → ℝ => ‖x - L w‖) '' stdSimplex ℝ (Fin m)) :=
        (isCompact_stdSimplex ℝ (Fin m)).image hcont
      have himne : ((fun w : Fin m → ℝ => ‖x - L w‖) '' stdSimplex ℝ (Fin m)).Nonempty := hne.image _
      obtain ⟨w, hw, hwval⟩ := hc.sInf_mem himne
      constructor
      · intro h
        have hz : ‖x - L w‖ = 0 := by
          have hn := norm_nonneg (x - L w)
          rw [← hwval] at h
          linarith
        exact ⟨w, hw, (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hle := csInf_le hc.bddBelow (Set.mem_image_of_mem (fun w : Fin m → ℝ => ‖L u - L w‖) hu)
        simp only [sub_self, norm_zero] at hle
        linarith
  · intro m n a b
    ext x
    simp only [Set.mem_setOf_eq, halfspaceFunction]
    split_ifs with hm
    · have heq : (1 + Finset.univ.sup' hm (fun i => (∑ j, a i j * x j) - b i) ≤ 1) ↔
          Finset.univ.sup' hm (fun i => (∑ j, a i j * x j) - b i) ≤ 0 := by constructor <;> intro h <;> linarith
      rw [heq, Finset.sup'_le_iff]
      simp only [Finset.mem_univ, true_implies]
      constructor <;> intro h i <;> specialize h i <;> linarith
    · have hempty : IsEmpty (Fin m) := ⟨fun i => hm ⟨i, Finset.mem_univ i⟩⟩
      simp

