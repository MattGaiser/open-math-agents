import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1

-- Parent reduction: @ArtSabintsev, PR #128739.
-- Own finite prime-witness proof; the unbounded case remains open.
open OeisA103151

private theorem count_pos_of_witness (n p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (hpn : p < n+1) (hlt : 2*p < 2*n+1) (hq : (2*n+1-2*p).Prime) : 1 ≤ a n := by
  have hm : p ∈ (Finset.range (n+1)).filter (fun p : ℕ =>
      p.Prime ∧ p ≠ 2 ∧ 2*p < 2*n+1 ∧ (2*n+1-2*p).Prime) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn,hp,hne,hlt,hq⟩
  have hz : 0 < a n := Finset.card_pos.mpr ⟨p,hm⟩
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n hn h120 h3 hprime h2
  have hlist : n=8 ∨ n=14 ∨ n=20 ∨ n=26 ∨ n=32 ∨ n=38 ∨ n=44 ∨ n=50 ∨ n=56 ∨ n=62 ∨ n=68 ∨ n=74 ∨ n=80 ∨ n=86 ∨ n=92 ∨ n=98 ∨ n=104 ∨ n=110 ∨ n=116 := by omega
  have hcases : n=26 ∨ n=50 ∨ n=56 ∨ n=86 ∨ n=92 ∨ n=116 := by
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num at hprime
    all_goals norm_num
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_pos_of_witness _ 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact count_pos_of_witness _ 11 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact count_pos_of_witness _ 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact count_pos_of_witness _ 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact count_pos_of_witness _ 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · exact count_pos_of_witness _ 3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

