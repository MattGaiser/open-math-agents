import OMAStatements.S_mo_482783
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic

namespace D8Intersection

lemma unique {X : Type*} (f : Set X → X) (hu : ∀ x, f {x} = x)
    (hm : ∀ U : Set (Set X), f (⋂₀ U) = f (f '' U)) : Subsingleton X := by
  let e := f ∅
  have hx : ∀ x : X, x = e := by
    intro x
    by_contra hxe
    have hI : ⋂₀ ({{e}, {x}} : Set (Set X)) = ∅ := by
      ext z
      simp only [Set.sInter_pair, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hze, hzx⟩
      exact hxe (hzx.symm.trans hze)
    have hJ : f '' ({{e}, {x}} : Set (Set X)) = {e, x} := by rw [Set.image_pair, hu e, hu x]
    have hp : f {e, x} = e := by
      have h := hm ({{e}, {x}} : Set (Set X))
      rw [hI, hJ] at h
      exact h.symm
    have hI' : ⋂₀ ({{e, x}, {x}} : Set (Set X)) = {x} := by
      ext z
      simp only [Set.sInter_pair, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hJ' : f '' ({{e, x}, {x}} : Set (Set X)) = {e, x} := by rw [Set.image_pair, hp, hu x]
    have h := hm ({{e, x}, {x}} : Set (Set X))
    rw [hI', hJ', hu, hp] at h
    exact hxe h
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

lemma whole : ∀ X : Type*,
    (∃ f : Set X → X, (∀ x : X, f {x} = x) ∧
      (∀ U : Set (Set X), f (⋂₀ U) = f (f '' U))) ↔ Nonempty X ∧ Subsingleton X := by
  intro X
  constructor
  · rintro ⟨f, hu, hm⟩
    exact ⟨⟨f ∅⟩, unique f hu hm⟩
  · rintro ⟨hne, hsub⟩
    letI := hsub
    classical
    refine ⟨fun _ => Classical.choice hne, ?_, ?_⟩
    · intro x; exact Subsingleton.elim _ _
    · intro U; rfl

end D8Intersection


theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  exact D8Intersection.whole
