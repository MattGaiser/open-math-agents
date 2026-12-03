import OMAStatements.S_mo_453356

namespace D8SL2Zero
lemma completion {F : Type*} [Field F] (a b : F) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : F, a * d - b * c = 1 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
    exact ⟨-b⁻¹, 0, by simp [ha, hb]⟩
  · exact ⟨0, a⁻¹, by simp [ha]⟩
end D8SL2Zero

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  exact D8SL2Zero.completion a b h
