import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H3 := by
  intro N S _hN hS
  classical
  let E := (Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)
  let O := (Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)
  change S.card ≤ E.card + O.card + 1
  have hcover : S ⊆ (E.image (fun j => j * 2)) ∪
      (O.image (fun j => 1 + j * 2)) ∪ {1} := by
    intro x hx
    have hxIcc := hS hx
    simp only [mem_Icc] at hxIcc
    rw [mem_union, mem_union, mem_singleton]
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    by_cases heven : x % 2 = 0
    · have hxeq : x / 2 * 2 = x := by omega
      refine Or.inl (Or.inl (mem_image.mpr ⟨x / 2, ?_, hxeq⟩))
      change x / 2 ∈ (Icc 1 (N / 2)).filter (fun j => 0 + j * 2 ∈ S)
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa only [zero_add, hxeq] using hx
    · have hxeq : 1 + (x - 1) / 2 * 2 = x := by omega
      refine Or.inl (Or.inr (mem_image.mpr ⟨(x - 1) / 2, ?_, hxeq⟩))
      change (x - 1) / 2 ∈ (Icc 1 ((N - 1) / 2)).filter (fun j => 1 + j * 2 ∈ S)
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa only [hxeq] using hx
  have hE : (E.image (fun j => j * 2)).card ≤ E.card := card_image_le
  have hO : (O.image (fun j => 1 + j * 2)).card ≤ O.card := card_image_le
  have hu := card_union_le (E.image (fun j => j * 2)) (O.image (fun j => 1 + j * 2))
  have hu1 := card_union_le ((E.image (fun j => j * 2)) ∪
    (O.image (fun j => 1 + j * 2))) {1}
  have hc := card_le_card hcover
  simp only [card_singleton] at hu1
  omega

