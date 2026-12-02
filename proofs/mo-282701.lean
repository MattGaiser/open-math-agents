import OMAStatements.S_mo_282701
open Filter Set

namespace D7Transverse282701
open OMA.S_mo_282701

lemma minor_zero {n m : ℕ} {U : Set (CSpace n)} {F : CSpace n → CSpace m}
    {x : CSpace n} (hx : x ∈ critical n m U F) (rows : Fin n ↪ Fin m) :
    minor F rows x = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hk
  have hi := LinearMap.ker_eq_bot.mp hk
  apply hx.2
  intro a b hab
  apply hi
  change (LinearMap.funLeft ℂ ℂ rows) ((fderiv ℂ F x) a) =
    (LinearMap.funLeft ℂ ℂ rows) ((fderiv ℂ F x) b)
  rw [hab]

lemma whole : ∀ (n m : ℕ) (U : Set (CSpace n)) (F : CSpace n → CSpace m),
    n ≤ m → IsOpen U → DifferentiableOn ℂ F U →
    (∀ x ∈ critical n m U F, ∃ (rows : Fin n → (Fin n ↪ Fin m))
      (D : CSpace n ≃L[ℂ] CSpace n),
      HasStrictFDerivAt (fun y i => minor F (rows i) y) (D : CSpace n →L[ℂ] CSpace n) x) →
    DiscreteTopology (critical n m U F) := by
  intro n m U F _hnm _hU _hF htrans
  apply discreteTopology_subtype_iff'.mpr
  intro x hx
  obtain ⟨rows, D, hD⟩ := htrans x hx
  let G : CSpace n → CSpace n := fun y i => minor F (rows i) y
  let e := hD.toOpenPartialHomeomorph G
  have hxs : x ∈ e.source := hD.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source, e.open_source, ?_⟩
  ext y
  constructor
  · rintro ⟨hys, hy⟩
    apply Set.mem_singleton_iff.mpr
    apply e.injOn hys hxs
    change G y = G x
    funext i
    exact (minor_zero hy (rows i)).trans (minor_zero hx (rows i)).symm
  · intro hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨hxs, hx⟩

end D7Transverse282701

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := D7Transverse282701.whole
