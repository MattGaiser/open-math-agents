import OMAStatements.S_mo_394525

open OMA.S_mo_394525

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  intro X G K _ _ _ _
  classical
  let f := fun x : X => Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
    (Quotient.mk (MulAction.orbitRel G X) x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {p | ∀ x, f (p x) = f x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        change f (a (b x)) = f x
        rw [ha, hb]
      inv_mem' := by
        intro a ha x
        have hh := ha (a⁻¹ x)
        simpa using hh.symm }
  refine ⟨H, ?_⟩
  intro x y
  change (∃ h : H, (h : Equiv.Perm X) x = y) ↔ f x = f y
  constructor
  · rintro ⟨h, rfl⟩
    exact (h.property x).symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, Equiv.swap_apply_left x y⟩
    intro z
    by_cases hx : z = x
    · subst z
      simpa using hxy.symm
    · by_cases hy : z = y
      · subst z
        simpa using hxy
      · simp [Equiv.swap_apply_of_ne_of_ne hx hy]
