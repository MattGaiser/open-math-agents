import OMAStatements.S_mo_476290

namespace D8GroupoidAdjoints
open CategoryTheory
universe v₁ v₂ u₁ u₂
lemma whole :
    ∀ (C : Type u₁) [Groupoid.{v₁} C] (D : Type u₂) [Groupoid.{v₂} D] (F : C ⥤ D),
      ((∃ G : D ⥤ C, Nonempty (G ⊣ F)) ↔ F.IsEquivalence) ∧
      ((∃ G : D ⥤ C, Nonempty (F ⊣ G)) ↔ F.IsEquivalence) := by
  intro C _ D _ F
  constructor
  · constructor
    · rintro ⟨G,⟨adj⟩⟩
      exact adj.toEquivalence.isEquivalence_inverse
    · intro hF
      letI := hF
      exact ⟨F.inv,⟨F.asEquivalence.symm.toAdjunction⟩⟩
  · constructor
    · rintro ⟨G,⟨adj⟩⟩
      exact adj.toEquivalence.isEquivalence_functor
    · intro hF
      letI := hF
      exact ⟨F.inv,⟨F.asEquivalence.toAdjunction⟩⟩
end D8GroupoidAdjoints

theorem OMA.solution : type_of% @OMA.S_mo_476290.main := D8GroupoidAdjoints.whole
