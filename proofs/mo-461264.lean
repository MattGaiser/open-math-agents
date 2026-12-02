import OMAStatements.S_mo_461264

namespace D8Partition
open OMA.S_mo_461264
lemma suff (n k : ℕ) (h : k^2 < n) : Forced n k := by
  classical
  intro c₁ c₂ hs₁ hs₂ hd
  by_contra hh
  have hi : Function.Injective (fun x => (c₁ x,c₂ x)) := by
    intro x y he
    by_contra hxy
    exact hh ⟨x,y,hxy,congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin, Fintype.card_prod] at hc
  nlinarith
set_option maxHeartbeats 1000000 in
lemma necessity (n k : ℕ) (hk : 2 ≤ k) (hkn : k < n) (h : Forced n k) : k^2 < n := by
  classical
  by_contra hnot
  have hn : n ≤ k*k := by nlinarith
  let z : Fin k := ⟨0, by omega⟩
  let o : Fin k := ⟨1, by omega⟩
  have hzo : z ≠ o := by
    intro he
    have hv := congrArg Fin.val he
    simp [z,o] at hv
  let diag : Finset (Fin k × Fin k) := Finset.univ.image (fun i => (i,i))
  have hdiag (i : Fin k) : (i,i) ∈ diag := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hcard : diag.card = k := by
    rw [Finset.card_image_of_injective _ (fun x y he => congrArg Prod.fst he)]
    simp
  have hnotmem : (z,o) ∉ diag := by
    intro he
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp he
    exact hzo ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
  let base := insert (z,o) diag
  have hbase : base.card = k+1 := by simp only [base, Finset.card_insert_of_notMem hnotmem, hcard]
  obtain ⟨S,hbs,hsu,hS⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ base) (show base.card ≤ n by omega)
    (show n ≤ (Finset.univ : Finset (Fin k × Fin k)).card by simpa using hn)
  let e : Fin n ≃ ↥S := (Finset.equivFinOfCardEq hS).symm
  let c₁ : Fin n → Fin k := fun x => (e x).val.1
  let c₂ : Fin n → Fin k := fun x => (e x).val.2
  have hdiagS (i : Fin k) : (i,i) ∈ S := hbs (Finset.mem_insert_of_mem (hdiag i))
  have hextS : (z,o) ∈ S := hbs (Finset.mem_insert_self _ _)
  have hs₁ : Function.Surjective c₁ := by
    intro i
    refine ⟨e.symm ⟨(i,i),hdiagS i⟩,?_⟩
    simp [c₁]
  have hs₂ : Function.Surjective c₂ := by
    intro i
    refine ⟨e.symm ⟨(i,i),hdiagS i⟩,?_⟩
    simp [c₂]
  have hd : ¬ ∀ x y, (c₁ x=c₁ y ↔ c₂ x=c₂ y) := by
    intro hall
    have heq := (hall (e.symm ⟨(z,z),hdiagS z⟩) (e.symm ⟨(z,o),hextS⟩)).mp
      (by simp [c₁])
    exact hzo (by simpa [c₂] using heq)
  obtain ⟨x,y,hxy,h₁,h₂⟩ := h c₁ c₂ hs₁ hs₂ hd
  apply hxy
  apply e.injective
  apply Subtype.ext
  exact Prod.ext h₁ h₂
lemma whole : ∀ n k : ℕ, 2 ≤ k → k < n → (Forced n k ↔ k^2 < n) := by
  intro n k hk hkn
  exact ⟨necessity n k hk hkn, suff n k⟩
end D8Partition

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := D8Partition.whole
