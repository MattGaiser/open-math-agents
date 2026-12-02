import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro N S hN hS
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [mem_Icc, zero_add, mul_one] at hj ⊢
    omega
  · intro j hj
    simp only [mem_Icc, zero_add] at hj ⊢
    omega
  · intro j hj
    simp only [mem_Icc] at hj ⊢
    omega
  · let F := (Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)
    let G := (Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)
    change S.card ≤ F.card + G.card + 1
    have hcover : S ⊆ F.image (fun j => j) ∪ G.image (fun j => N / 2 + j) ∪ {N} := by
      intro x hx
      have hxIcc := hS hx
      simp only [mem_Icc] at hxIcc
      rw [mem_union, mem_union, mem_singleton]
      by_cases hxN : x = N
      · exact Or.inr hxN
      by_cases hxM : x ≤ N / 2
      · refine Or.inl (Or.inl (mem_image.mpr ⟨x, ?_, rfl⟩))
        change x ∈ (Icc 1 (N / 2)).filter (fun j => 0 + j * 1 ∈ S)
        simp only [mem_filter, mem_Icc, zero_add, mul_one]
        exact ⟨⟨hxIcc.1, hxM⟩, hx⟩
      · have hxeq : N / 2 + (x - N / 2) = x := by omega
        refine Or.inl (Or.inr (mem_image.mpr ⟨x - N / 2, ?_, hxeq⟩))
        change x - N / 2 ∈ (Icc 1 (N / 2)).filter (fun j => N / 2 + j * 1 ∈ S)
        rw [mem_filter, mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simpa only [mul_one, hxeq] using hx
    have hF : (F.image (fun j => j)).card ≤ F.card := card_image_le
    have hG : (G.image (fun j => N / 2 + j)).card ≤ G.card := card_image_le
    have hu := card_union_le (F.image (fun j => j)) (G.image (fun j => N / 2 + j))
    have hu1 := card_union_le ((F.image (fun j => j)) ∪ (G.image (fun j => N / 2 + j))) {N}
    have hc := card_le_card hcover
    simp only [card_singleton] at hu1
    omega

