import OMAStatements.S_mo_510172
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic

namespace D8OrderedGroup
open Set Filter Topology

lemma locallyCompact (G : Type*) [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
    [IsOrderedAddMonoid G] [DenselyOrdered G] [TopologicalSpace G] [OrderTopology G]
    [T2Space G] [IsTopologicalAddGroup G] : LocallyCompactSpace G := by
  classical
  by_cases hs : Subsingleton G
  · letI := hs
    infer_instance
  · letI : Nontrivial G := not_subsingleton_iff_nontrivial.mp hs
    letI : WeaklyLocallyCompactSpace G := ⟨fun x => by
      obtain ⟨a,ha⟩ := exists_lt x
      obtain ⟨b,hb⟩ := exists_gt x
      exact ⟨Icc a b,isCompact_Icc,Icc_mem_nhds ha hb⟩⟩
    infer_instance

lemma solution : ∀ (G : Type*) [AddCommGroup G] [ConditionallyCompleteLinearOrder G]
    [IsOrderedAddMonoid G] [DenselyOrdered G] [TopologicalSpace G]
    [OrderTopology G] [T2Space G] [IsTopologicalAddGroup G],
    (∀ a b : G, 0 < a → 0 < b → ∃ n : ℕ, b < n • a) →
    OMA.S_mo_510172.finiteCoveringDimension G →
    ∃ t : TopologicalSpace G,
      letI : TopologicalSpace G := t
      OrderTopology G ∧ IsTopologicalAddGroup G ∧ LocallyCompactSpace G := by
  intro G _ _ _ _ t _ _ _ _ _
  exact ⟨t,inferInstance,inferInstance,locallyCompact G⟩

end D8OrderedGroup

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := D8OrderedGroup.solution
