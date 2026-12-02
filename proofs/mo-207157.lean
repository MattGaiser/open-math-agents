import OMAStatements.S_mo_207157
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

namespace D8PolytopeSublevel
open OMA.S_mo_207157

lemma mixtures_eq {n : ℕ} (s : Finset (E n)) :
    vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
  ext x
  exact (Finset.mem_convexHull' (R := ℝ)).symm

lemma vertices (n : ℕ) (s : Finset (E n)) (hs : s.Nonempty) (x : E n) :
    fromVertices s x ≤ 1 ↔ x ∈ convexHull ℝ (s : Set (E n)) := by
  classical
  obtain ⟨v,hv⟩ := hs
  have hn : (convexHull ℝ (s : Set (E n))).Nonempty :=
    ⟨v,subset_convexHull ℝ _ hv⟩
  have hc : IsClosed (convexHull ℝ (s : Set (E n))) :=
    s.finite_toSet.isClosed_convexHull ℝ
  rw [fromVertices,mixtures_eq,hc.mem_iff_infDist_zero hn]
  constructor
  · intro h
    have hnon := Metric.infDist_nonneg (x := x) (s := convexHull ℝ (s : Set (E n)))
    linarith
  · intro h
    rw [h]
    norm_num

lemma halfspaces (n m : ℕ) (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ) (x : E n) :
    fromHalfspaces a b x ≤ 1 ↔ ∀ i : Fin m, a i x ≤ b i := by
  classical
  constructor
  · intro h i
    change 1 + ∑ j : Fin m, max 0 (a j x - b j) ≤ 1 at h
    have hi : max 0 (a i x - b i) ≤ ∑ j : Fin m, max 0 (a j x - b j) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (a j x - b j)) (Finset.mem_univ i)
    have hle : a i x - b i ≤ max 0 (a i x - b i) := le_max_right _ _
    linarith
  · intro h
    change 1 + ∑ j : Fin m, max 0 (a j x - b j) ≤ 1
    have hz : (∑ j : Fin m, max 0 (a j x - b j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact max_eq_left (sub_nonpos.mpr (h i))
    rw [hz]
    norm_num

end D8PolytopeSublevel

theorem OMA.solution : type_of% @OMA.S_mo_207157.main :=
  ⟨D8PolytopeSublevel.vertices,D8PolytopeSublevel.halfspaces⟩
