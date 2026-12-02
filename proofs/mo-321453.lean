import OMAStatements.S_mo_321453

namespace D8BundleTransitions
open Bundle OMA.S_mo_321453
universe u v w
variable {B : Type u} {F : Type v} {E : Type w}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E] {proj : E → B}

lemma joint_change (ei ej : Trivialization F proj) {U : Type*} [TopologicalSpace U]
    (b : U → B) (hb : Continuous b) (hi : ∀ u,b u ∈ ei.baseSet) (hj : ∀ u,b u ∈ ej.baseSet) :
    Continuous (fun p : U × F => ei.coordChange ej (b p.1) p.2) := by
  refine continuous_snd.comp (ej.toOpenPartialHomeomorph.continuousOn.comp_continuous
    (ei.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous ?_ ?_) ?_)
  · exact (hb.comp continuous_fst).prodMk continuous_snd
  · exact fun p => ei.mem_target.mpr (hi p.1)
  · intro p
    rw [ej.mem_source,ei.proj_symm_apply' (hi p.1)]
    exact hj p.1

lemma inverse_continuous (ei ej : Trivialization F proj) :
    Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet) =>
      toCO (transition ei ej x.2.1 x.2.2).symm := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ↥(ei.baseSet ∩ ej.baseSet) × F => ej.coordChange ei p.1.1 p.2)
  exact joint_change ej ei Subtype.val continuous_subtype_val (fun u => u.2.2) (fun u => u.2.1)

lemma composition_continuous (ei ej ek : Trivialization F proj) :
    Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) =>
      toCO ((transition ei ej x.2.1.1 x.2.1.2).trans
        (transition ej ek x.2.1.2 x.2.2)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) × F =>
    ej.coordChange ek p.1.1 (ei.coordChange ej p.1.1 p.2))
  have he : (fun p : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) × F =>
    ej.coordChange ek p.1.1 (ei.coordChange ej p.1.1 p.2)) =
      fun p => ei.coordChange ek p.1.1 p.2 := by
    funext p
    exact ei.coordChange_coordChange ej ek p.1.2.1.1 p.1.2.1.2 p.2
  rw [he]
  exact joint_change ei ek Subtype.val continuous_subtype_val (fun u => u.2.1.1) (fun u => u.2.2)

lemma whole :
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B,∃ e : Trivialization F proj,b ∈ e.baseSet) →
      ∀ ei ej : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet) =>
          toCO (transition ei ej x.2.1 x.2.2).symm) ∧
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B,∃ e : Trivialization F proj,b ∈ e.baseSet) →
      ∀ ei ej ek : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) =>
          toCO ((transition ei ej x.2.1.1 x.2.1.2).trans
            (transition ej ek x.2.1.2 x.2.2))) := by
  constructor
  · intro B F E _ _ _ proj _ ei ej
    exact inverse_continuous ei ej
  · intro B F E _ _ _ proj _ ei ej ek
    exact composition_continuous ei ej ek

end D8BundleTransitions

theorem OMA.solution : type_of% @OMA.S_mo_321453.main := D8BundleTransitions.whole
