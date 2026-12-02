import OMAStatements.S_mo_385374

namespace D8SYT
open OMA.S_mo_385374
abbrev Good (lam : List ℕ) : Prop := List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam))
def tabs_0_0 : List (List ℕ) := [[]]
def sv_0_0 : List ℕ := [0]
def nv_0_0 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_0_0 : syt []=tabs_0_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_0_0 : (syt []).map comajS=sv_0_0 := by
  rw [tables_0_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_0_0 : (syt []).map (fun w => comajN w + bStat [])=nv_0_0 := by
  rw [tables_0_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_0_0 : Good [] := by
  change List.Perm ((syt []).map comajS) ((syt []).map (fun w => comajN w + bStat []))
  rw [left_0_0,right_0_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_0 : ∀ lam ∈ partitions 0,Good lam := by
  intro lam h
  change lam ∈ [[]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact good_0_0
def tabs_1_0 : List (List ℕ) := [[0]]
def sv_1_0 : List ℕ := [0]
def nv_1_0 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_1_0 : syt [1]=tabs_1_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_1_0 : (syt [1]).map comajS=sv_1_0 := by
  rw [tables_1_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_1_0 : (syt [1]).map (fun w => comajN w + bStat [1])=nv_1_0 := by
  rw [tables_1_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_1_0 : Good [1] := by
  change List.Perm ((syt [1]).map comajS) ((syt [1]).map (fun w => comajN w + bStat [1]))
  rw [left_1_0,right_1_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_1 : ∀ lam ∈ partitions 1,Good lam := by
  intro lam h
  change lam ∈ [[1]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact good_1_0
def tabs_2_0 : List (List ℕ) := [[0,1]]
def sv_2_0 : List ℕ := [1]
def nv_2_0 : List ℕ := [1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_2_0 : syt [1,1]=tabs_2_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_2_0 : (syt [1,1]).map comajS=sv_2_0 := by
  rw [tables_2_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_2_0 : (syt [1,1]).map (fun w => comajN w + bStat [1,1])=nv_2_0 := by
  rw [tables_2_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_2_0 : Good [1,1] := by
  change List.Perm ((syt [1,1]).map comajS) ((syt [1,1]).map (fun w => comajN w + bStat [1,1]))
  rw [left_2_0,right_2_0]
  decide
def tabs_2_1 : List (List ℕ) := [[0,0]]
def sv_2_1 : List ℕ := [0]
def nv_2_1 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_2_1 : syt [2]=tabs_2_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_2_1 : (syt [2]).map comajS=sv_2_1 := by
  rw [tables_2_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_2_1 : (syt [2]).map (fun w => comajN w + bStat [2])=nv_2_1 := by
  rw [tables_2_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_2_1 : Good [2] := by
  change List.Perm ((syt [2]).map comajS) ((syt [2]).map (fun w => comajN w + bStat [2]))
  rw [left_2_1,right_2_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_2 : ∀ lam ∈ partitions 2,Good lam := by
  intro lam h
  change lam ∈ [[1,1],[2]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact good_2_0
  · exact good_2_1
def tabs_3_0 : List (List ℕ) := [[0,1,2]]
def sv_3_0 : List ℕ := [3]
def nv_3_0 : List ℕ := [3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_3_0 : syt [1,1,1]=tabs_3_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_3_0 : (syt [1,1,1]).map comajS=sv_3_0 := by
  rw [tables_3_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_3_0 : (syt [1,1,1]).map (fun w => comajN w + bStat [1,1,1])=nv_3_0 := by
  rw [tables_3_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_3_0 : Good [1,1,1] := by
  change List.Perm ((syt [1,1,1]).map comajS) ((syt [1,1,1]).map (fun w => comajN w + bStat [1,1,1]))
  rw [left_3_0,right_3_0]
  decide
def tabs_3_1 : List (List ℕ) := [[0,1,0],[0,0,1]]
def sv_3_1 : List ℕ := [2,1]
def nv_3_1 : List ℕ := [2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_3_1 : syt [2,1]=tabs_3_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_3_1 : (syt [2,1]).map comajS=sv_3_1 := by
  rw [tables_3_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_3_1 : (syt [2,1]).map (fun w => comajN w + bStat [2,1])=nv_3_1 := by
  rw [tables_3_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_3_1 : Good [2,1] := by
  change List.Perm ((syt [2,1]).map comajS) ((syt [2,1]).map (fun w => comajN w + bStat [2,1]))
  rw [left_3_1,right_3_1]
  decide
def tabs_3_2 : List (List ℕ) := [[0,0,0]]
def sv_3_2 : List ℕ := [0]
def nv_3_2 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_3_2 : syt [3]=tabs_3_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_3_2 : (syt [3]).map comajS=sv_3_2 := by
  rw [tables_3_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_3_2 : (syt [3]).map (fun w => comajN w + bStat [3])=nv_3_2 := by
  rw [tables_3_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_3_2 : Good [3] := by
  change List.Perm ((syt [3]).map comajS) ((syt [3]).map (fun w => comajN w + bStat [3]))
  rw [left_3_2,right_3_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_3 : ∀ lam ∈ partitions 3,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1],[2,1],[3]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact good_3_0
  · exact good_3_1
  · exact good_3_2
def tabs_4_0 : List (List ℕ) := [[0,1,2,3]]
def sv_4_0 : List ℕ := [6]
def nv_4_0 : List ℕ := [6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_4_0 : syt [1,1,1,1]=tabs_4_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_4_0 : (syt [1,1,1,1]).map comajS=sv_4_0 := by
  rw [tables_4_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_4_0 : (syt [1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1])=nv_4_0 := by
  rw [tables_4_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_4_0 : Good [1,1,1,1] := by
  change List.Perm ((syt [1,1,1,1]).map comajS) ((syt [1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1]))
  rw [left_4_0,right_4_0]
  decide
def tabs_4_1 : List (List ℕ) := [[0,1,2,0],[0,1,0,2],[0,0,1,2]]
def sv_4_1 : List ℕ := [5,4,3]
def nv_4_1 : List ℕ := [4,5,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_4_1 : syt [2,1,1]=tabs_4_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_4_1 : (syt [2,1,1]).map comajS=sv_4_1 := by
  rw [tables_4_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_4_1 : (syt [2,1,1]).map (fun w => comajN w + bStat [2,1,1])=nv_4_1 := by
  rw [tables_4_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_4_1 : Good [2,1,1] := by
  change List.Perm ((syt [2,1,1]).map comajS) ((syt [2,1,1]).map (fun w => comajN w + bStat [2,1,1]))
  rw [left_4_1,right_4_1]
  decide
def tabs_4_2 : List (List ℕ) := [[0,1,0,1],[0,0,1,1]]
def sv_4_2 : List ℕ := [4,2]
def nv_4_2 : List ℕ := [4,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_4_2 : syt [2,2]=tabs_4_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_4_2 : (syt [2,2]).map comajS=sv_4_2 := by
  rw [tables_4_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_4_2 : (syt [2,2]).map (fun w => comajN w + bStat [2,2])=nv_4_2 := by
  rw [tables_4_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_4_2 : Good [2,2] := by
  change List.Perm ((syt [2,2]).map comajS) ((syt [2,2]).map (fun w => comajN w + bStat [2,2]))
  rw [left_4_2,right_4_2]
  decide
def tabs_4_3 : List (List ℕ) := [[0,1,0,0],[0,0,1,0],[0,0,0,1]]
def sv_4_3 : List ℕ := [3,2,1]
def nv_4_3 : List ℕ := [3,2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_4_3 : syt [3,1]=tabs_4_3 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_4_3 : (syt [3,1]).map comajS=sv_4_3 := by
  rw [tables_4_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_4_3 : (syt [3,1]).map (fun w => comajN w + bStat [3,1])=nv_4_3 := by
  rw [tables_4_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_4_3 : Good [3,1] := by
  change List.Perm ((syt [3,1]).map comajS) ((syt [3,1]).map (fun w => comajN w + bStat [3,1]))
  rw [left_4_3,right_4_3]
  decide
def tabs_4_4 : List (List ℕ) := [[0,0,0,0]]
def sv_4_4 : List ℕ := [0]
def nv_4_4 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_4_4 : syt [4]=tabs_4_4 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_4_4 : (syt [4]).map comajS=sv_4_4 := by
  rw [tables_4_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_4_4 : (syt [4]).map (fun w => comajN w + bStat [4])=nv_4_4 := by
  rw [tables_4_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_4_4 : Good [4] := by
  change List.Perm ((syt [4]).map comajS) ((syt [4]).map (fun w => comajN w + bStat [4]))
  rw [left_4_4,right_4_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_4 : ∀ lam ∈ partitions 4,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1,1],[2,1,1],[2,2],[3,1],[4]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact good_4_0
  · exact good_4_1
  · exact good_4_2
  · exact good_4_3
  · exact good_4_4
def tabs_5_0 : List (List ℕ) := [[0,1,2,3,4]]
def sv_5_0 : List ℕ := [10]
def nv_5_0 : List ℕ := [10]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_0 : syt [1,1,1,1,1]=tabs_5_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_0 : (syt [1,1,1,1,1]).map comajS=sv_5_0 := by
  rw [tables_5_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_0 : (syt [1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1])=nv_5_0 := by
  rw [tables_5_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_0 : Good [1,1,1,1,1] := by
  change List.Perm ((syt [1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1]))
  rw [left_5_0,right_5_0]
  decide
def tabs_5_1 : List (List ℕ) := [[0,1,2,3,0],[0,1,2,0,3],[0,1,0,2,3],[0,0,1,2,3]]
def sv_5_1 : List ℕ := [9,8,7,6]
def nv_5_1 : List ℕ := [7,8,9,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_1 : syt [2,1,1,1]=tabs_5_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_1 : (syt [2,1,1,1]).map comajS=sv_5_1 := by
  rw [tables_5_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_1 : (syt [2,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1])=nv_5_1 := by
  rw [tables_5_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_1 : Good [2,1,1,1] := by
  change List.Perm ((syt [2,1,1,1]).map comajS) ((syt [2,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1]))
  rw [left_5_1,right_5_1]
  decide
def tabs_5_2 : List (List ℕ) := [[0,1,2,0,1],[0,1,0,2,1],[0,0,1,2,1],[0,1,0,1,2],[0,0,1,1,2]]
def sv_5_2 : List ℕ := [8,6,5,7,4]
def nv_5_2 : List ℕ := [6,8,5,7,4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_2 : syt [2,2,1]=tabs_5_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_2 : (syt [2,2,1]).map comajS=sv_5_2 := by
  rw [tables_5_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_2 : (syt [2,2,1]).map (fun w => comajN w + bStat [2,2,1])=nv_5_2 := by
  rw [tables_5_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_2 : Good [2,2,1] := by
  change List.Perm ((syt [2,2,1]).map comajS) ((syt [2,2,1]).map (fun w => comajN w + bStat [2,2,1]))
  rw [left_5_2,right_5_2]
  decide
def tabs_5_3 : List (List ℕ) := [[0,1,2,0,0],[0,1,0,2,0],[0,0,1,2,0],[0,1,0,0,2],[0,0,1,0,2],[0,0,0,1,2]]
def sv_5_3 : List ℕ := [7,6,5,5,4,3]
def nv_5_3 : List ℕ := [5,7,4,6,5,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_3 : syt [3,1,1]=tabs_5_3 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_3 : (syt [3,1,1]).map comajS=sv_5_3 := by
  rw [tables_5_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_3 : (syt [3,1,1]).map (fun w => comajN w + bStat [3,1,1])=nv_5_3 := by
  rw [tables_5_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_3 : Good [3,1,1] := by
  change List.Perm ((syt [3,1,1]).map comajS) ((syt [3,1,1]).map (fun w => comajN w + bStat [3,1,1]))
  rw [left_5_3,right_5_3]
  decide
def tabs_5_4 : List (List ℕ) := [[0,1,0,1,0],[0,0,1,1,0],[0,1,0,0,1],[0,0,1,0,1],[0,0,0,1,1]]
def sv_5_4 : List ℕ := [6,3,5,4,2]
def nv_5_4 : List ℕ := [6,3,5,4,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_4 : syt [3,2]=tabs_5_4 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_4 : (syt [3,2]).map comajS=sv_5_4 := by
  rw [tables_5_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_4 : (syt [3,2]).map (fun w => comajN w + bStat [3,2])=nv_5_4 := by
  rw [tables_5_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_4 : Good [3,2] := by
  change List.Perm ((syt [3,2]).map comajS) ((syt [3,2]).map (fun w => comajN w + bStat [3,2]))
  rw [left_5_4,right_5_4]
  decide
def tabs_5_5 : List (List ℕ) := [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
def sv_5_5 : List ℕ := [4,3,2,1]
def nv_5_5 : List ℕ := [4,3,2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_5 : syt [4,1]=tabs_5_5 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_5 : (syt [4,1]).map comajS=sv_5_5 := by
  rw [tables_5_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_5 : (syt [4,1]).map (fun w => comajN w + bStat [4,1])=nv_5_5 := by
  rw [tables_5_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_5 : Good [4,1] := by
  change List.Perm ((syt [4,1]).map comajS) ((syt [4,1]).map (fun w => comajN w + bStat [4,1]))
  rw [left_5_5,right_5_5]
  decide
def tabs_5_6 : List (List ℕ) := [[0,0,0,0,0]]
def sv_5_6 : List ℕ := [0]
def nv_5_6 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_5_6 : syt [5]=tabs_5_6 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_5_6 : (syt [5]).map comajS=sv_5_6 := by
  rw [tables_5_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_5_6 : (syt [5]).map (fun w => comajN w + bStat [5])=nv_5_6 := by
  rw [tables_5_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_5_6 : Good [5] := by
  change List.Perm ((syt [5]).map comajS) ((syt [5]).map (fun w => comajN w + bStat [5]))
  rw [left_5_6,right_5_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_5 : ∀ lam ∈ partitions 5,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1,1,1],[2,1,1,1],[2,2,1],[3,1,1],[3,2],[4,1],[5]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_5_0
  · exact good_5_1
  · exact good_5_2
  · exact good_5_3
  · exact good_5_4
  · exact good_5_5
  · exact good_5_6
def tabs_6_0 : List (List ℕ) := [[0,1,2,3,4,5]]
def sv_6_0 : List ℕ := [15]
def nv_6_0 : List ℕ := [15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_0 : syt [1,1,1,1,1,1]=tabs_6_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_0 : (syt [1,1,1,1,1,1]).map comajS=sv_6_0 := by
  rw [tables_6_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_0 : (syt [1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1])=nv_6_0 := by
  rw [tables_6_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_0 : Good [1,1,1,1,1,1] := by
  change List.Perm ((syt [1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1]))
  rw [left_6_0,right_6_0]
  decide
def tabs_6_1 : List (List ℕ) := [[0,1,2,3,4,0],[0,1,2,3,0,4],[0,1,2,0,3,4],[0,1,0,2,3,4],[0,0,1,2,3,4]]
def sv_6_1 : List ℕ := [14,13,12,11,10]
def nv_6_1 : List ℕ := [11,12,13,14,10]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_1 : syt [2,1,1,1,1]=tabs_6_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_1 : (syt [2,1,1,1,1]).map comajS=sv_6_1 := by
  rw [tables_6_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_1 : (syt [2,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1])=nv_6_1 := by
  rw [tables_6_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_1 : Good [2,1,1,1,1] := by
  change List.Perm ((syt [2,1,1,1,1]).map comajS) ((syt [2,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1]))
  rw [left_6_1,right_6_1]
  decide
def tabs_6_2 : List (List ℕ) := [[0,1,2,3,0,1],[0,1,2,0,3,1],[0,1,0,2,3,1],[0,0,1,2,3,1],[0,1,2,0,1,3],[0,1,0,2,1,3],[0,0,1,2,1,3],[0,1,0,1,2,3],[0,0,1,1,2,3]]
def sv_6_2 : List ℕ := [13,11,10,9,12,9,8,11,7]
def nv_6_2 : List ℕ := [9,11,12,8,10,13,9,11,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_2 : syt [2,2,1,1]=tabs_6_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_2 : (syt [2,2,1,1]).map comajS=sv_6_2 := by
  rw [tables_6_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_2 : (syt [2,2,1,1]).map (fun w => comajN w + bStat [2,2,1,1])=nv_6_2 := by
  rw [tables_6_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_2 : Good [2,2,1,1] := by
  change List.Perm ((syt [2,2,1,1]).map comajS) ((syt [2,2,1,1]).map (fun w => comajN w + bStat [2,2,1,1]))
  rw [left_6_2,right_6_2]
  decide
def tabs_6_3 : List (List ℕ) := [[0,1,2,0,1,2],[0,1,0,2,1,2],[0,0,1,2,1,2],[0,1,0,1,2,2],[0,0,1,1,2,2]]
def sv_6_3 : List ℕ := [12,9,8,10,6]
def nv_6_3 : List ℕ := [9,12,8,10,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_3 : syt [2,2,2]=tabs_6_3 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_3 : (syt [2,2,2]).map comajS=sv_6_3 := by
  rw [tables_6_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_3 : (syt [2,2,2]).map (fun w => comajN w + bStat [2,2,2])=nv_6_3 := by
  rw [tables_6_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_3 : Good [2,2,2] := by
  change List.Perm ((syt [2,2,2]).map comajS) ((syt [2,2,2]).map (fun w => comajN w + bStat [2,2,2]))
  rw [left_6_3,right_6_3]
  decide
def tabs_6_4 : List (List ℕ) := [[0,1,2,3,0,0],[0,1,2,0,3,0],[0,1,0,2,3,0],[0,0,1,2,3,0],[0,1,2,0,0,3],[0,1,0,2,0,3],[0,0,1,2,0,3],[0,1,0,0,2,3],[0,0,1,0,2,3],[0,0,0,1,2,3]]
def sv_6_4 : List ℕ := [12,11,10,9,10,9,8,8,7,6]
def nv_6_4 : List ℕ := [8,10,11,7,9,12,8,10,9,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_4 : syt [3,1,1,1]=tabs_6_4 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_4 : (syt [3,1,1,1]).map comajS=sv_6_4 := by
  rw [tables_6_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_4 : (syt [3,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1])=nv_6_4 := by
  rw [tables_6_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_4 : Good [3,1,1,1] := by
  change List.Perm ((syt [3,1,1,1]).map comajS) ((syt [3,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1]))
  rw [left_6_4,right_6_4]
  decide
def tabs_6_5 : List (List ℕ) := [[0,1,2,0,1,0],[0,1,0,2,1,0],[0,0,1,2,1,0],[0,1,0,1,2,0],[0,0,1,1,2,0],[0,1,2,0,0,1],[0,1,0,2,0,1],[0,0,1,2,0,1],[0,1,0,0,2,1],[0,0,1,0,2,1],[0,0,0,1,2,1],[0,1,0,1,0,2],[0,0,1,1,0,2],[0,1,0,0,1,2],[0,0,1,0,1,2],[0,0,0,1,1,2]]
def sv_6_5 : List ℕ := [11,8,7,10,6,10,9,8,7,6,5,9,5,8,7,4]
def nv_6_5 : List ℕ := [8,11,7,9,5,7,10,6,9,8,5,10,6,8,7,4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_5 : syt [3,2,1]=tabs_6_5 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_5 : (syt [3,2,1]).map comajS=sv_6_5 := by
  rw [tables_6_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_5 : (syt [3,2,1]).map (fun w => comajN w + bStat [3,2,1])=nv_6_5 := by
  rw [tables_6_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_5 : Good [3,2,1] := by
  change List.Perm ((syt [3,2,1]).map comajS) ((syt [3,2,1]).map (fun w => comajN w + bStat [3,2,1]))
  rw [left_6_5,right_6_5]
  decide
def tabs_6_6 : List (List ℕ) := [[0,1,0,1,0,1],[0,0,1,1,0,1],[0,1,0,0,1,1],[0,0,1,0,1,1],[0,0,0,1,1,1]]
def sv_6_6 : List ℕ := [9,5,7,6,3]
def nv_6_6 : List ℕ := [9,5,7,6,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_6 : syt [3,3]=tabs_6_6 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_6 : (syt [3,3]).map comajS=sv_6_6 := by
  rw [tables_6_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_6 : (syt [3,3]).map (fun w => comajN w + bStat [3,3])=nv_6_6 := by
  rw [tables_6_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_6 : Good [3,3] := by
  change List.Perm ((syt [3,3]).map comajS) ((syt [3,3]).map (fun w => comajN w + bStat [3,3]))
  rw [left_6_6,right_6_6]
  decide
def tabs_6_7 : List (List ℕ) := [[0,1,2,0,0,0],[0,1,0,2,0,0],[0,0,1,2,0,0],[0,1,0,0,2,0],[0,0,1,0,2,0],[0,0,0,1,2,0],[0,1,0,0,0,2],[0,0,1,0,0,2],[0,0,0,1,0,2],[0,0,0,0,1,2]]
def sv_6_7 : List ℕ := [9,8,7,7,6,5,6,5,4,3]
def nv_6_7 : List ℕ := [6,9,5,8,7,4,7,6,5,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_7 : syt [4,1,1]=tabs_6_7 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_7 : (syt [4,1,1]).map comajS=sv_6_7 := by
  rw [tables_6_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_7 : (syt [4,1,1]).map (fun w => comajN w + bStat [4,1,1])=nv_6_7 := by
  rw [tables_6_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_7 : Good [4,1,1] := by
  change List.Perm ((syt [4,1,1]).map comajS) ((syt [4,1,1]).map (fun w => comajN w + bStat [4,1,1]))
  rw [left_6_7,right_6_7]
  decide
def tabs_6_8 : List (List ℕ) := [[0,1,0,1,0,0],[0,0,1,1,0,0],[0,1,0,0,1,0],[0,0,1,0,1,0],[0,0,0,1,1,0],[0,1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,0,1],[0,0,0,0,1,1]]
def sv_6_8 : List ℕ := [8,4,7,6,3,6,5,4,2]
def nv_6_8 : List ℕ := [8,4,7,6,3,6,5,4,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_8 : syt [4,2]=tabs_6_8 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_8 : (syt [4,2]).map comajS=sv_6_8 := by
  rw [tables_6_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_8 : (syt [4,2]).map (fun w => comajN w + bStat [4,2])=nv_6_8 := by
  rw [tables_6_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_8 : Good [4,2] := by
  change List.Perm ((syt [4,2]).map comajS) ((syt [4,2]).map (fun w => comajN w + bStat [4,2]))
  rw [left_6_8,right_6_8]
  decide
def tabs_6_9 : List (List ℕ) := [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]
def sv_6_9 : List ℕ := [5,4,3,2,1]
def nv_6_9 : List ℕ := [5,4,3,2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_9 : syt [5,1]=tabs_6_9 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_9 : (syt [5,1]).map comajS=sv_6_9 := by
  rw [tables_6_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_9 : (syt [5,1]).map (fun w => comajN w + bStat [5,1])=nv_6_9 := by
  rw [tables_6_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_9 : Good [5,1] := by
  change List.Perm ((syt [5,1]).map comajS) ((syt [5,1]).map (fun w => comajN w + bStat [5,1]))
  rw [left_6_9,right_6_9]
  decide
def tabs_6_10 : List (List ℕ) := [[0,0,0,0,0,0]]
def sv_6_10 : List ℕ := [0]
def nv_6_10 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_6_10 : syt [6]=tabs_6_10 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_6_10 : (syt [6]).map comajS=sv_6_10 := by
  rw [tables_6_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_6_10 : (syt [6]).map (fun w => comajN w + bStat [6])=nv_6_10 := by
  rw [tables_6_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_6_10 : Good [6] := by
  change List.Perm ((syt [6]).map comajS) ((syt [6]).map (fun w => comajN w + bStat [6]))
  rw [left_6_10,right_6_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_6 : ∀ lam ∈ partitions 6,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1,1,1,1],[2,1,1,1,1],[2,2,1,1],[2,2,2],[3,1,1,1],[3,2,1],[3,3],[4,1,1],[4,2],[5,1],[6]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_6_0
  · exact good_6_1
  · exact good_6_2
  · exact good_6_3
  · exact good_6_4
  · exact good_6_5
  · exact good_6_6
  · exact good_6_7
  · exact good_6_8
  · exact good_6_9
  · exact good_6_10
def tabs_7_0 : List (List ℕ) := [[0,1,2,3,4,5,6]]
def sv_7_0 : List ℕ := [21]
def nv_7_0 : List ℕ := [21]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_0 : syt [1,1,1,1,1,1,1]=tabs_7_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_0 : (syt [1,1,1,1,1,1,1]).map comajS=sv_7_0 := by
  rw [tables_7_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_0 : (syt [1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1])=nv_7_0 := by
  rw [tables_7_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_0 : Good [1,1,1,1,1,1,1] := by
  change List.Perm ((syt [1,1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1]))
  rw [left_7_0,right_7_0]
  decide
def tabs_7_1 : List (List ℕ) := [[0,1,2,3,4,5,0],[0,1,2,3,4,0,5],[0,1,2,3,0,4,5],[0,1,2,0,3,4,5],[0,1,0,2,3,4,5],[0,0,1,2,3,4,5]]
def sv_7_1 : List ℕ := [20,19,18,17,16,15]
def nv_7_1 : List ℕ := [16,17,18,19,20,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_1 : syt [2,1,1,1,1,1]=tabs_7_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_1 : (syt [2,1,1,1,1,1]).map comajS=sv_7_1 := by
  rw [tables_7_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_1 : (syt [2,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1])=nv_7_1 := by
  rw [tables_7_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_1 : Good [2,1,1,1,1,1] := by
  change List.Perm ((syt [2,1,1,1,1,1]).map comajS) ((syt [2,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1]))
  rw [left_7_1,right_7_1]
  decide
def tabs_7_2 : List (List ℕ) := [[0,1,2,3,4,0,1],[0,1,2,3,0,4,1],[0,1,2,0,3,4,1],[0,1,0,2,3,4,1],[0,0,1,2,3,4,1],[0,1,2,3,0,1,4],[0,1,2,0,3,1,4],[0,1,0,2,3,1,4],[0,0,1,2,3,1,4],[0,1,2,0,1,3,4],[0,1,0,2,1,3,4],[0,0,1,2,1,3,4],[0,1,0,1,2,3,4],[0,0,1,1,2,3,4]]
def sv_7_2 : List ℕ := [19,17,16,15,14,18,15,14,13,17,13,12,16,11]
def nv_7_2 : List ℕ := [13,15,16,17,12,14,17,18,13,15,19,14,16,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_2 : syt [2,2,1,1,1]=tabs_7_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_2 : (syt [2,2,1,1,1]).map comajS=sv_7_2 := by
  rw [tables_7_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_2 : (syt [2,2,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1])=nv_7_2 := by
  rw [tables_7_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_2 : Good [2,2,1,1,1] := by
  change List.Perm ((syt [2,2,1,1,1]).map comajS) ((syt [2,2,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1]))
  rw [left_7_2,right_7_2]
  decide
def tabs_7_3 : List (List ℕ) := [[0,1,2,3,0,1,2],[0,1,2,0,3,1,2],[0,1,0,2,3,1,2],[0,0,1,2,3,1,2],[0,1,2,0,1,3,2],[0,1,0,2,1,3,2],[0,0,1,2,1,3,2],[0,1,0,1,2,3,2],[0,0,1,1,2,3,2],[0,1,2,0,1,2,3],[0,1,0,2,1,2,3],[0,0,1,2,1,2,3],[0,1,0,1,2,2,3],[0,0,1,1,2,2,3]]
def sv_7_3 : List ℕ := [18,15,14,13,16,12,11,15,10,17,13,12,14,9]
def nv_7_3 : List ℕ := [12,15,16,11,14,18,13,15,10,13,17,12,14,9]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_3 : syt [2,2,2,1]=tabs_7_3 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_3 : (syt [2,2,2,1]).map comajS=sv_7_3 := by
  rw [tables_7_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_3 : (syt [2,2,2,1]).map (fun w => comajN w + bStat [2,2,2,1])=nv_7_3 := by
  rw [tables_7_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_3 : Good [2,2,2,1] := by
  change List.Perm ((syt [2,2,2,1]).map comajS) ((syt [2,2,2,1]).map (fun w => comajN w + bStat [2,2,2,1]))
  rw [left_7_3,right_7_3]
  decide
def tabs_7_4 : List (List ℕ) := [[0,1,2,3,4,0,0],[0,1,2,3,0,4,0],[0,1,2,0,3,4,0],[0,1,0,2,3,4,0],[0,0,1,2,3,4,0],[0,1,2,3,0,0,4],[0,1,2,0,3,0,4],[0,1,0,2,3,0,4],[0,0,1,2,3,0,4],[0,1,2,0,0,3,4],[0,1,0,2,0,3,4],[0,0,1,2,0,3,4],[0,1,0,0,2,3,4],[0,0,1,0,2,3,4],[0,0,0,1,2,3,4]]
def sv_7_4 : List ℕ := [18,17,16,15,14,16,15,14,13,14,13,12,12,11,10]
def nv_7_4 : List ℕ := [12,14,15,16,11,13,16,17,12,14,18,13,15,14,10]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_4 : syt [3,1,1,1,1]=tabs_7_4 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_4 : (syt [3,1,1,1,1]).map comajS=sv_7_4 := by
  rw [tables_7_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_4 : (syt [3,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1])=nv_7_4 := by
  rw [tables_7_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_4 : Good [3,1,1,1,1] := by
  change List.Perm ((syt [3,1,1,1,1]).map comajS) ((syt [3,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1]))
  rw [left_7_4,right_7_4]
  decide
def tabs_7_5 : List (List ℕ) := [[0,1,2,3,0,1,0],[0,1,2,0,3,1,0],[0,1,0,2,3,1,0],[0,0,1,2,3,1,0],[0,1,2,0,1,3,0],[0,1,0,2,1,3,0],[0,0,1,2,1,3,0],[0,1,0,1,2,3,0],[0,0,1,1,2,3,0],[0,1,2,3,0,0,1],[0,1,2,0,3,0,1],[0,1,0,2,3,0,1],[0,0,1,2,3,0,1],[0,1,2,0,0,3,1],[0,1,0,2,0,3,1],[0,0,1,2,0,3,1],[0,1,0,0,2,3,1],[0,0,1,0,2,3,1],[0,0,0,1,2,3,1],[0,1,2,0,1,0,3],[0,1,0,2,1,0,3],[0,0,1,2,1,0,3],[0,1,0,1,2,0,3],[0,0,1,1,2,0,3],[0,1,2,0,0,1,3],[0,1,0,2,0,1,3],[0,0,1,2,0,1,3],[0,1,0,0,2,1,3],[0,0,1,0,2,1,3],[0,0,0,1,2,1,3],[0,1,0,1,0,2,3],[0,0,1,1,0,2,3],[0,1,0,0,1,2,3],[0,0,1,0,1,2,3],[0,0,0,1,1,2,3]]
def sv_7_5 : List ℕ := [17,14,13,12,16,12,11,15,10,16,15,14,13,13,12,11,11,10,9,15,11,10,14,9,14,13,12,10,9,8,13,8,12,11,7]
def nv_7_5 : List ℕ := [11,14,15,10,12,16,11,13,8,10,13,14,9,12,16,11,13,12,8,13,17,12,14,9,11,15,10,14,13,9,15,10,12,11,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_5 : syt [3,2,1,1]=tabs_7_5 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_5 : (syt [3,2,1,1]).map comajS=sv_7_5 := by
  rw [tables_7_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_5 : (syt [3,2,1,1]).map (fun w => comajN w + bStat [3,2,1,1])=nv_7_5 := by
  rw [tables_7_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_5 : Good [3,2,1,1] := by
  change List.Perm ((syt [3,2,1,1]).map comajS) ((syt [3,2,1,1]).map (fun w => comajN w + bStat [3,2,1,1]))
  rw [left_7_5,right_7_5]
  decide
def tabs_7_6 : List (List ℕ) := [[0,1,2,0,1,2,0],[0,1,0,2,1,2,0],[0,0,1,2,1,2,0],[0,1,0,1,2,2,0],[0,0,1,1,2,2,0],[0,1,2,0,1,0,2],[0,1,0,2,1,0,2],[0,0,1,2,1,0,2],[0,1,0,1,2,0,2],[0,0,1,1,2,0,2],[0,1,2,0,0,1,2],[0,1,0,2,0,1,2],[0,0,1,2,0,1,2],[0,1,0,0,2,1,2],[0,0,1,0,2,1,2],[0,0,0,1,2,1,2],[0,1,0,1,0,2,2],[0,0,1,1,0,2,2],[0,1,0,0,1,2,2],[0,0,1,0,1,2,2],[0,0,0,1,1,2,2]]
def sv_7_6 : List ℕ := [16,12,11,13,8,15,11,10,14,9,14,13,12,10,9,8,12,7,11,10,6]
def nv_7_6 : List ℕ := [11,15,10,12,7,12,16,11,13,8,10,14,9,13,12,8,14,9,11,10,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_6 : syt [3,2,2]=tabs_7_6 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_6 : (syt [3,2,2]).map comajS=sv_7_6 := by
  rw [tables_7_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_6 : (syt [3,2,2]).map (fun w => comajN w + bStat [3,2,2])=nv_7_6 := by
  rw [tables_7_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_6 : Good [3,2,2] := by
  change List.Perm ((syt [3,2,2]).map comajS) ((syt [3,2,2]).map (fun w => comajN w + bStat [3,2,2]))
  rw [left_7_6,right_7_6]
  decide
def tabs_7_7 : List (List ℕ) := [[0,1,2,0,1,0,1],[0,1,0,2,1,0,1],[0,0,1,2,1,0,1],[0,1,0,1,2,0,1],[0,0,1,1,2,0,1],[0,1,2,0,0,1,1],[0,1,0,2,0,1,1],[0,0,1,2,0,1,1],[0,1,0,0,2,1,1],[0,0,1,0,2,1,1],[0,0,0,1,2,1,1],[0,1,0,1,0,2,1],[0,0,1,1,0,2,1],[0,1,0,0,1,2,1],[0,0,1,0,1,2,1],[0,0,0,1,1,2,1],[0,1,0,1,0,1,2],[0,0,1,1,0,1,2],[0,1,0,0,1,1,2],[0,0,1,0,1,1,2],[0,0,0,1,1,1,2]]
def sv_7_7 : List ℕ := [15,11,10,14,9,13,12,11,9,8,7,12,7,11,10,6,13,8,10,9,5]
def nv_7_7 : List ℕ := [11,15,10,12,7,9,13,8,12,11,7,14,9,11,10,6,13,8,10,9,5]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_7 : syt [3,3,1]=tabs_7_7 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_7 : (syt [3,3,1]).map comajS=sv_7_7 := by
  rw [tables_7_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_7 : (syt [3,3,1]).map (fun w => comajN w + bStat [3,3,1])=nv_7_7 := by
  rw [tables_7_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_7 : Good [3,3,1] := by
  change List.Perm ((syt [3,3,1]).map comajS) ((syt [3,3,1]).map (fun w => comajN w + bStat [3,3,1]))
  rw [left_7_7,right_7_7]
  decide
def tabs_7_8 : List (List ℕ) := [[0,1,2,3,0,0,0],[0,1,2,0,3,0,0],[0,1,0,2,3,0,0],[0,0,1,2,3,0,0],[0,1,2,0,0,3,0],[0,1,0,2,0,3,0],[0,0,1,2,0,3,0],[0,1,0,0,2,3,0],[0,0,1,0,2,3,0],[0,0,0,1,2,3,0],[0,1,2,0,0,0,3],[0,1,0,2,0,0,3],[0,0,1,2,0,0,3],[0,1,0,0,2,0,3],[0,0,1,0,2,0,3],[0,0,0,1,2,0,3],[0,1,0,0,0,2,3],[0,0,1,0,0,2,3],[0,0,0,1,0,2,3],[0,0,0,0,1,2,3]]
def sv_7_8 : List ℕ := [15,14,13,12,13,12,11,11,10,9,12,11,10,10,9,8,9,8,7,6]
def nv_7_8 : List ℕ := [9,12,13,8,11,15,10,12,11,7,10,14,9,13,12,8,11,10,9,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_8 : syt [4,1,1,1]=tabs_7_8 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_8 : (syt [4,1,1,1]).map comajS=sv_7_8 := by
  rw [tables_7_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_8 : (syt [4,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1])=nv_7_8 := by
  rw [tables_7_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_8 : Good [4,1,1,1] := by
  change List.Perm ((syt [4,1,1,1]).map comajS) ((syt [4,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1]))
  rw [left_7_8,right_7_8]
  decide
def tabs_7_9 : List (List ℕ) := [[0,1,2,0,1,0,0],[0,1,0,2,1,0,0],[0,0,1,2,1,0,0],[0,1,0,1,2,0,0],[0,0,1,1,2,0,0],[0,1,2,0,0,1,0],[0,1,0,2,0,1,0],[0,0,1,2,0,1,0],[0,1,0,0,2,1,0],[0,0,1,0,2,1,0],[0,0,0,1,2,1,0],[0,1,0,1,0,2,0],[0,0,1,1,0,2,0],[0,1,0,0,1,2,0],[0,0,1,0,1,2,0],[0,0,0,1,1,2,0],[0,1,2,0,0,0,1],[0,1,0,2,0,0,1],[0,0,1,2,0,0,1],[0,1,0,0,2,0,1],[0,0,1,0,2,0,1],[0,0,0,1,2,0,1],[0,1,0,0,0,2,1],[0,0,1,0,0,2,1],[0,0,0,1,0,2,1],[0,0,0,0,1,2,1],[0,1,0,1,0,0,2],[0,0,1,1,0,0,2],[0,1,0,0,1,0,2],[0,0,1,0,1,0,2],[0,0,0,1,1,0,2],[0,1,0,0,0,1,2],[0,0,1,0,0,1,2],[0,0,0,1,0,1,2],[0,0,0,0,1,1,2]]
def sv_7_9 : List ℕ := [14,10,9,13,8,13,12,11,9,8,7,12,7,11,10,6,12,11,10,10,9,8,8,7,6,5,11,6,10,9,5,9,8,7,4]
def nv_7_9 : List ℕ := [10,14,9,11,6,9,13,8,12,11,7,13,8,10,9,5,8,12,7,11,10,6,10,9,8,5,12,7,11,10,6,9,8,7,4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_9 : syt [4,2,1]=tabs_7_9 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_9 : (syt [4,2,1]).map comajS=sv_7_9 := by
  rw [tables_7_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_9 : (syt [4,2,1]).map (fun w => comajN w + bStat [4,2,1])=nv_7_9 := by
  rw [tables_7_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_9 : Good [4,2,1] := by
  change List.Perm ((syt [4,2,1]).map comajS) ((syt [4,2,1]).map (fun w => comajN w + bStat [4,2,1]))
  rw [left_7_9,right_7_9]
  decide
def tabs_7_10 : List (List ℕ) := [[0,1,0,1,0,1,0],[0,0,1,1,0,1,0],[0,1,0,0,1,1,0],[0,0,1,0,1,1,0],[0,0,0,1,1,1,0],[0,1,0,1,0,0,1],[0,0,1,1,0,0,1],[0,1,0,0,1,0,1],[0,0,1,0,1,0,1],[0,0,0,1,1,0,1],[0,1,0,0,0,1,1],[0,0,1,0,0,1,1],[0,0,0,1,0,1,1],[0,0,0,0,1,1,1]]
def sv_7_10 : List ℕ := [12,7,9,8,4,11,6,10,9,5,8,7,6,3]
def nv_7_10 : List ℕ := [12,7,9,8,4,11,6,10,9,5,8,7,6,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_10 : syt [4,3]=tabs_7_10 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_10 : (syt [4,3]).map comajS=sv_7_10 := by
  rw [tables_7_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_10 : (syt [4,3]).map (fun w => comajN w + bStat [4,3])=nv_7_10 := by
  rw [tables_7_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_10 : Good [4,3] := by
  change List.Perm ((syt [4,3]).map comajS) ((syt [4,3]).map (fun w => comajN w + bStat [4,3]))
  rw [left_7_10,right_7_10]
  decide
def tabs_7_11 : List (List ℕ) := [[0,1,2,0,0,0,0],[0,1,0,2,0,0,0],[0,0,1,2,0,0,0],[0,1,0,0,2,0,0],[0,0,1,0,2,0,0],[0,0,0,1,2,0,0],[0,1,0,0,0,2,0],[0,0,1,0,0,2,0],[0,0,0,1,0,2,0],[0,0,0,0,1,2,0],[0,1,0,0,0,0,2],[0,0,1,0,0,0,2],[0,0,0,1,0,0,2],[0,0,0,0,1,0,2],[0,0,0,0,0,1,2]]
def sv_7_11 : List ℕ := [11,10,9,9,8,7,8,7,6,5,7,6,5,4,3]
def nv_7_11 : List ℕ := [7,11,6,10,9,5,9,8,7,4,8,7,6,5,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_11 : syt [5,1,1]=tabs_7_11 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_11 : (syt [5,1,1]).map comajS=sv_7_11 := by
  rw [tables_7_11]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_11 : (syt [5,1,1]).map (fun w => comajN w + bStat [5,1,1])=nv_7_11 := by
  rw [tables_7_11]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_11 : Good [5,1,1] := by
  change List.Perm ((syt [5,1,1]).map comajS) ((syt [5,1,1]).map (fun w => comajN w + bStat [5,1,1]))
  rw [left_7_11,right_7_11]
  decide
def tabs_7_12 : List (List ℕ) := [[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,1,0,0,1,0,0],[0,0,1,0,1,0,0],[0,0,0,1,1,0,0],[0,1,0,0,0,1,0],[0,0,1,0,0,1,0],[0,0,0,1,0,1,0],[0,0,0,0,1,1,0],[0,1,0,0,0,0,1],[0,0,1,0,0,0,1],[0,0,0,1,0,0,1],[0,0,0,0,1,0,1],[0,0,0,0,0,1,1]]
def sv_7_12 : List ℕ := [10,5,9,8,4,8,7,6,3,7,6,5,4,2]
def nv_7_12 : List ℕ := [10,5,9,8,4,8,7,6,3,7,6,5,4,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_12 : syt [5,2]=tabs_7_12 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_12 : (syt [5,2]).map comajS=sv_7_12 := by
  rw [tables_7_12]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_12 : (syt [5,2]).map (fun w => comajN w + bStat [5,2])=nv_7_12 := by
  rw [tables_7_12]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_12 : Good [5,2] := by
  change List.Perm ((syt [5,2]).map comajS) ((syt [5,2]).map (fun w => comajN w + bStat [5,2]))
  rw [left_7_12,right_7_12]
  decide
def tabs_7_13 : List (List ℕ) := [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]
def sv_7_13 : List ℕ := [6,5,4,3,2,1]
def nv_7_13 : List ℕ := [6,5,4,3,2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_13 : syt [6,1]=tabs_7_13 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_13 : (syt [6,1]).map comajS=sv_7_13 := by
  rw [tables_7_13]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_13 : (syt [6,1]).map (fun w => comajN w + bStat [6,1])=nv_7_13 := by
  rw [tables_7_13]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_13 : Good [6,1] := by
  change List.Perm ((syt [6,1]).map comajS) ((syt [6,1]).map (fun w => comajN w + bStat [6,1]))
  rw [left_7_13,right_7_13]
  decide
def tabs_7_14 : List (List ℕ) := [[0,0,0,0,0,0,0]]
def sv_7_14 : List ℕ := [0]
def nv_7_14 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_7_14 : syt [7]=tabs_7_14 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_7_14 : (syt [7]).map comajS=sv_7_14 := by
  rw [tables_7_14]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_7_14 : (syt [7]).map (fun w => comajN w + bStat [7])=nv_7_14 := by
  rw [tables_7_14]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_7_14 : Good [7] := by
  change List.Perm ((syt [7]).map comajS) ((syt [7]).map (fun w => comajN w + bStat [7]))
  rw [left_7_14,right_7_14]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_7 : ∀ lam ∈ partitions 7,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1,1,1,1,1],[2,1,1,1,1,1],[2,2,1,1,1],[2,2,2,1],[3,1,1,1,1],[3,2,1,1],[3,2,2],[3,3,1],[4,1,1,1],[4,2,1],[4,3],[5,1,1],[5,2],[6,1],[7]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_7_0
  · exact good_7_1
  · exact good_7_2
  · exact good_7_3
  · exact good_7_4
  · exact good_7_5
  · exact good_7_6
  · exact good_7_7
  · exact good_7_8
  · exact good_7_9
  · exact good_7_10
  · exact good_7_11
  · exact good_7_12
  · exact good_7_13
  · exact good_7_14
def tabs_8_0 : List (List ℕ) := [[0,1,2,3,4,5,6,7]]
def sv_8_0 : List ℕ := [28]
def nv_8_0 : List ℕ := [28]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_0 : syt [1,1,1,1,1,1,1,1]=tabs_8_0 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_0 : (syt [1,1,1,1,1,1,1,1]).map comajS=sv_8_0 := by
  rw [tables_8_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_0 : (syt [1,1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1,1])=nv_8_0 := by
  rw [tables_8_0]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_0 : Good [1,1,1,1,1,1,1,1] := by
  change List.Perm ((syt [1,1,1,1,1,1,1,1]).map comajS) ((syt [1,1,1,1,1,1,1,1]).map (fun w => comajN w + bStat [1,1,1,1,1,1,1,1]))
  rw [left_8_0,right_8_0]
  decide
def tabs_8_1 : List (List ℕ) := [[0,1,2,3,4,5,6,0],[0,1,2,3,4,5,0,6],[0,1,2,3,4,0,5,6],[0,1,2,3,0,4,5,6],[0,1,2,0,3,4,5,6],[0,1,0,2,3,4,5,6],[0,0,1,2,3,4,5,6]]
def sv_8_1 : List ℕ := [27,26,25,24,23,22,21]
def nv_8_1 : List ℕ := [22,23,24,25,26,27,21]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_1 : syt [2,1,1,1,1,1,1]=tabs_8_1 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_1 : (syt [2,1,1,1,1,1,1]).map comajS=sv_8_1 := by
  rw [tables_8_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_1 : (syt [2,1,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1,1])=nv_8_1 := by
  rw [tables_8_1]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_1 : Good [2,1,1,1,1,1,1] := by
  change List.Perm ((syt [2,1,1,1,1,1,1]).map comajS) ((syt [2,1,1,1,1,1,1]).map (fun w => comajN w + bStat [2,1,1,1,1,1,1]))
  rw [left_8_1,right_8_1]
  decide
def tabs_8_2 : List (List ℕ) := [[0,1,2,3,4,5,0,1],[0,1,2,3,4,0,5,1],[0,1,2,3,0,4,5,1],[0,1,2,0,3,4,5,1],[0,1,0,2,3,4,5,1],[0,0,1,2,3,4,5,1],[0,1,2,3,4,0,1,5],[0,1,2,3,0,4,1,5],[0,1,2,0,3,4,1,5],[0,1,0,2,3,4,1,5],[0,0,1,2,3,4,1,5],[0,1,2,3,0,1,4,5],[0,1,2,0,3,1,4,5],[0,1,0,2,3,1,4,5],[0,0,1,2,3,1,4,5],[0,1,2,0,1,3,4,5],[0,1,0,2,1,3,4,5],[0,0,1,2,1,3,4,5],[0,1,0,1,2,3,4,5],[0,0,1,1,2,3,4,5]]
def sv_8_2 : List ℕ := [26,24,23,22,21,20,25,22,21,20,19,24,20,19,18,23,18,17,22,16]
def nv_8_2 : List ℕ := [18,20,21,22,23,17,19,22,23,24,18,20,24,25,19,21,26,20,22,16]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_2 : syt [2,2,1,1,1,1]=tabs_8_2 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_2 : (syt [2,2,1,1,1,1]).map comajS=sv_8_2 := by
  rw [tables_8_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_2 : (syt [2,2,1,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1,1])=nv_8_2 := by
  rw [tables_8_2]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_2 : Good [2,2,1,1,1,1] := by
  change List.Perm ((syt [2,2,1,1,1,1]).map comajS) ((syt [2,2,1,1,1,1]).map (fun w => comajN w + bStat [2,2,1,1,1,1]))
  rw [left_8_2,right_8_2]
  decide
def tabs_8_3 : List (List ℕ) := [[0,1,2,3,4,0,1,2],[0,1,2,3,0,4,1,2],[0,1,2,0,3,4,1,2],[0,1,0,2,3,4,1,2],[0,0,1,2,3,4,1,2],[0,1,2,3,0,1,4,2],[0,1,2,0,3,1,4,2],[0,1,0,2,3,1,4,2],[0,0,1,2,3,1,4,2],[0,1,2,0,1,3,4,2],[0,1,0,2,1,3,4,2],[0,0,1,2,1,3,4,2],[0,1,0,1,2,3,4,2],[0,0,1,1,2,3,4,2],[0,1,2,3,0,1,2,4],[0,1,2,0,3,1,2,4],[0,1,0,2,3,1,2,4],[0,0,1,2,3,1,2,4],[0,1,2,0,1,3,2,4],[0,1,0,2,1,3,2,4],[0,0,1,2,1,3,2,4],[0,1,0,1,2,3,2,4],[0,0,1,1,2,3,2,4],[0,1,2,0,1,2,3,4],[0,1,0,2,1,2,3,4],[0,0,1,2,1,2,3,4],[0,1,0,1,2,2,3,4],[0,0,1,1,2,2,3,4]]
def sv_8_3 : List ℕ := [25,22,21,20,19,23,19,18,17,22,17,16,21,15,24,20,19,18,21,16,15,20,14,23,18,17,19,13]
def nv_8_3 : List ℕ := [16,19,20,21,15,18,22,23,17,19,24,18,20,14,17,21,22,16,20,25,19,21,15,18,23,17,19,13]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_3 : syt [2,2,2,1,1]=tabs_8_3 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_3 : (syt [2,2,2,1,1]).map comajS=sv_8_3 := by
  rw [tables_8_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_3 : (syt [2,2,2,1,1]).map (fun w => comajN w + bStat [2,2,2,1,1])=nv_8_3 := by
  rw [tables_8_3]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_3 : Good [2,2,2,1,1] := by
  change List.Perm ((syt [2,2,2,1,1]).map comajS) ((syt [2,2,2,1,1]).map (fun w => comajN w + bStat [2,2,2,1,1]))
  rw [left_8_3,right_8_3]
  decide
def tabs_8_4 : List (List ℕ) := [[0,1,2,3,0,1,2,3],[0,1,2,0,3,1,2,3],[0,1,0,2,3,1,2,3],[0,0,1,2,3,1,2,3],[0,1,2,0,1,3,2,3],[0,1,0,2,1,3,2,3],[0,0,1,2,1,3,2,3],[0,1,0,1,2,3,2,3],[0,0,1,1,2,3,2,3],[0,1,2,0,1,2,3,3],[0,1,0,2,1,2,3,3],[0,0,1,2,1,2,3,3],[0,1,0,1,2,2,3,3],[0,0,1,1,2,2,3,3]]
def sv_8_4 : List ℕ := [24,20,19,18,21,16,15,20,14,22,17,16,18,12]
def nv_8_4 : List ℕ := [16,20,21,15,19,24,18,20,14,17,22,16,18,12]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_4 : syt [2,2,2,2]=tabs_8_4 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_4 : (syt [2,2,2,2]).map comajS=sv_8_4 := by
  rw [tables_8_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_4 : (syt [2,2,2,2]).map (fun w => comajN w + bStat [2,2,2,2])=nv_8_4 := by
  rw [tables_8_4]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_4 : Good [2,2,2,2] := by
  change List.Perm ((syt [2,2,2,2]).map comajS) ((syt [2,2,2,2]).map (fun w => comajN w + bStat [2,2,2,2]))
  rw [left_8_4,right_8_4]
  decide
def tabs_8_5 : List (List ℕ) := [[0,1,2,3,4,5,0,0],[0,1,2,3,4,0,5,0],[0,1,2,3,0,4,5,0],[0,1,2,0,3,4,5,0],[0,1,0,2,3,4,5,0],[0,0,1,2,3,4,5,0],[0,1,2,3,4,0,0,5],[0,1,2,3,0,4,0,5],[0,1,2,0,3,4,0,5],[0,1,0,2,3,4,0,5],[0,0,1,2,3,4,0,5],[0,1,2,3,0,0,4,5],[0,1,2,0,3,0,4,5],[0,1,0,2,3,0,4,5],[0,0,1,2,3,0,4,5],[0,1,2,0,0,3,4,5],[0,1,0,2,0,3,4,5],[0,0,1,2,0,3,4,5],[0,1,0,0,2,3,4,5],[0,0,1,0,2,3,4,5],[0,0,0,1,2,3,4,5]]
def sv_8_5 : List ℕ := [25,24,23,22,21,20,23,22,21,20,19,21,20,19,18,19,18,17,17,16,15]
def nv_8_5 : List ℕ := [17,19,20,21,22,16,18,21,22,23,17,19,23,24,18,20,25,19,21,20,15]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_5 : syt [3,1,1,1,1,1]=tabs_8_5 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_5 : (syt [3,1,1,1,1,1]).map comajS=sv_8_5 := by
  rw [tables_8_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_5 : (syt [3,1,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1,1])=nv_8_5 := by
  rw [tables_8_5]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_5 : Good [3,1,1,1,1,1] := by
  change List.Perm ((syt [3,1,1,1,1,1]).map comajS) ((syt [3,1,1,1,1,1]).map (fun w => comajN w + bStat [3,1,1,1,1,1]))
  rw [left_8_5,right_8_5]
  decide
def tabs_8_6 : List (List ℕ) := [[0,1,2,3,4,0,1,0],[0,1,2,3,0,4,1,0],[0,1,2,0,3,4,1,0],[0,1,0,2,3,4,1,0],[0,0,1,2,3,4,1,0],[0,1,2,3,0,1,4,0],[0,1,2,0,3,1,4,0],[0,1,0,2,3,1,4,0],[0,0,1,2,3,1,4,0],[0,1,2,0,1,3,4,0],[0,1,0,2,1,3,4,0],[0,0,1,2,1,3,4,0],[0,1,0,1,2,3,4,0],[0,0,1,1,2,3,4,0],[0,1,2,3,4,0,0,1],[0,1,2,3,0,4,0,1],[0,1,2,0,3,4,0,1],[0,1,0,2,3,4,0,1],[0,0,1,2,3,4,0,1],[0,1,2,3,0,0,4,1],[0,1,2,0,3,0,4,1],[0,1,0,2,3,0,4,1],[0,0,1,2,3,0,4,1],[0,1,2,0,0,3,4,1],[0,1,0,2,0,3,4,1],[0,0,1,2,0,3,4,1],[0,1,0,0,2,3,4,1],[0,0,1,0,2,3,4,1],[0,0,0,1,2,3,4,1],[0,1,2,3,0,1,0,4],[0,1,2,0,3,1,0,4],[0,1,0,2,3,1,0,4],[0,0,1,2,3,1,0,4],[0,1,2,0,1,3,0,4],[0,1,0,2,1,3,0,4],[0,0,1,2,1,3,0,4],[0,1,0,1,2,3,0,4],[0,0,1,1,2,3,0,4],[0,1,2,3,0,0,1,4],[0,1,2,0,3,0,1,4],[0,1,0,2,3,0,1,4],[0,0,1,2,3,0,1,4],[0,1,2,0,0,3,1,4],[0,1,0,2,0,3,1,4],[0,0,1,2,0,3,1,4],[0,1,0,0,2,3,1,4],[0,0,1,0,2,3,1,4],[0,0,0,1,2,3,1,4],[0,1,2,0,1,0,3,4],[0,1,0,2,1,0,3,4],[0,0,1,2,1,0,3,4],[0,1,0,1,2,0,3,4],[0,0,1,1,2,0,3,4],[0,1,2,0,0,1,3,4],[0,1,0,2,0,1,3,4],[0,0,1,2,0,1,3,4],[0,1,0,0,2,1,3,4],[0,0,1,0,2,1,3,4],[0,0,0,1,2,1,3,4],[0,1,0,1,0,2,3,4],[0,0,1,1,0,2,3,4],[0,1,0,0,1,2,3,4],[0,0,1,0,1,2,3,4],[0,0,0,1,1,2,3,4]]
def sv_8_6 : List ℕ := [24,21,20,19,18,23,19,18,17,22,17,16,21,15,23,22,21,20,19,20,19,18,17,18,17,16,16,15,14,22,18,17,16,21,16,15,20,14,21,20,19,18,17,16,15,15,14,13,20,15,14,19,13,19,18,17,14,13,12,18,12,17,16,11]
def nv_8_6 : List ℕ := [15,18,19,20,14,16,20,21,15,17,22,16,18,12,14,17,18,19,13,16,20,21,15,17,22,16,18,17,12,17,21,22,16,18,23,17,19,13,15,19,20,14,18,23,17,19,18,13,19,24,18,20,14,16,21,15,20,19,14,21,15,17,16,11]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_6 : syt [3,2,1,1,1]=tabs_8_6 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_6 : (syt [3,2,1,1,1]).map comajS=sv_8_6 := by
  rw [tables_8_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_6 : (syt [3,2,1,1,1]).map (fun w => comajN w + bStat [3,2,1,1,1])=nv_8_6 := by
  rw [tables_8_6]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_6 : Good [3,2,1,1,1] := by
  change List.Perm ((syt [3,2,1,1,1]).map comajS) ((syt [3,2,1,1,1]).map (fun w => comajN w + bStat [3,2,1,1,1]))
  rw [left_8_6,right_8_6]
  decide
def tabs_8_7 : List (List ℕ) := [[0,1,2,3,0,1,2,0],[0,1,2,0,3,1,2,0],[0,1,0,2,3,1,2,0],[0,0,1,2,3,1,2,0],[0,1,2,0,1,3,2,0],[0,1,0,2,1,3,2,0],[0,0,1,2,1,3,2,0],[0,1,0,1,2,3,2,0],[0,0,1,1,2,3,2,0],[0,1,2,0,1,2,3,0],[0,1,0,2,1,2,3,0],[0,0,1,2,1,2,3,0],[0,1,0,1,2,2,3,0],[0,0,1,1,2,2,3,0],[0,1,2,3,0,1,0,2],[0,1,2,0,3,1,0,2],[0,1,0,2,3,1,0,2],[0,0,1,2,3,1,0,2],[0,1,2,0,1,3,0,2],[0,1,0,2,1,3,0,2],[0,0,1,2,1,3,0,2],[0,1,0,1,2,3,0,2],[0,0,1,1,2,3,0,2],[0,1,2,3,0,0,1,2],[0,1,2,0,3,0,1,2],[0,1,0,2,3,0,1,2],[0,0,1,2,3,0,1,2],[0,1,2,0,0,3,1,2],[0,1,0,2,0,3,1,2],[0,0,1,2,0,3,1,2],[0,1,0,0,2,3,1,2],[0,0,1,0,2,3,1,2],[0,0,0,1,2,3,1,2],[0,1,2,0,1,0,3,2],[0,1,0,2,1,0,3,2],[0,0,1,2,1,0,3,2],[0,1,0,1,2,0,3,2],[0,0,1,1,2,0,3,2],[0,1,2,0,0,1,3,2],[0,1,0,2,0,1,3,2],[0,0,1,2,0,1,3,2],[0,1,0,0,2,1,3,2],[0,0,1,0,2,1,3,2],[0,0,0,1,2,1,3,2],[0,1,0,1,0,2,3,2],[0,0,1,1,0,2,3,2],[0,1,0,0,1,2,3,2],[0,0,1,0,1,2,3,2],[0,0,0,1,1,2,3,2],[0,1,2,0,1,2,0,3],[0,1,0,2,1,2,0,3],[0,0,1,2,1,2,0,3],[0,1,0,1,2,2,0,3],[0,0,1,1,2,2,0,3],[0,1,2,0,1,0,2,3],[0,1,0,2,1,0,2,3],[0,0,1,2,1,0,2,3],[0,1,0,1,2,0,2,3],[0,0,1,1,2,0,2,3],[0,1,2,0,0,1,2,3],[0,1,0,2,0,1,2,3],[0,0,1,2,0,1,2,3],[0,1,0,0,2,1,2,3],[0,0,1,0,2,1,2,3],[0,0,0,1,2,1,2,3],[0,1,0,1,0,2,2,3],[0,0,1,1,0,2,2,3],[0,1,0,0,1,2,2,3],[0,0,1,0,1,2,2,3],[0,0,0,1,1,2,2,3]]
def sv_8_7 : List ℕ := [23,19,18,17,20,15,14,19,13,22,17,16,18,12,22,18,17,16,21,16,15,20,14,21,20,19,18,17,16,15,15,14,13,19,14,13,18,12,18,17,16,13,12,11,17,11,16,15,10,21,16,15,17,11,20,15,14,19,13,19,18,17,14,13,12,16,10,15,14,9]
def nv_8_7 : List ℕ := [14,18,19,13,17,22,16,18,12,15,20,14,16,10,15,19,20,14,16,21,15,17,11,13,17,18,12,16,21,15,17,16,11,18,23,17,19,13,15,20,14,19,18,13,20,14,16,15,10,16,21,15,17,11,17,22,16,18,12,14,19,13,18,17,12,19,13,15,14,9]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_7 : syt [3,2,2,1]=tabs_8_7 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_7 : (syt [3,2,2,1]).map comajS=sv_8_7 := by
  rw [tables_8_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_7 : (syt [3,2,2,1]).map (fun w => comajN w + bStat [3,2,2,1])=nv_8_7 := by
  rw [tables_8_7]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_7 : Good [3,2,2,1] := by
  change List.Perm ((syt [3,2,2,1]).map comajS) ((syt [3,2,2,1]).map (fun w => comajN w + bStat [3,2,2,1]))
  rw [left_8_7,right_8_7]
  decide
def tabs_8_8 : List (List ℕ) := [[0,1,2,3,0,1,0,1],[0,1,2,0,3,1,0,1],[0,1,0,2,3,1,0,1],[0,0,1,2,3,1,0,1],[0,1,2,0,1,3,0,1],[0,1,0,2,1,3,0,1],[0,0,1,2,1,3,0,1],[0,1,0,1,2,3,0,1],[0,0,1,1,2,3,0,1],[0,1,2,3,0,0,1,1],[0,1,2,0,3,0,1,1],[0,1,0,2,3,0,1,1],[0,0,1,2,3,0,1,1],[0,1,2,0,0,3,1,1],[0,1,0,2,0,3,1,1],[0,0,1,2,0,3,1,1],[0,1,0,0,2,3,1,1],[0,0,1,0,2,3,1,1],[0,0,0,1,2,3,1,1],[0,1,2,0,1,0,3,1],[0,1,0,2,1,0,3,1],[0,0,1,2,1,0,3,1],[0,1,0,1,2,0,3,1],[0,0,1,1,2,0,3,1],[0,1,2,0,0,1,3,1],[0,1,0,2,0,1,3,1],[0,0,1,2,0,1,3,1],[0,1,0,0,2,1,3,1],[0,0,1,0,2,1,3,1],[0,0,0,1,2,1,3,1],[0,1,0,1,0,2,3,1],[0,0,1,1,0,2,3,1],[0,1,0,0,1,2,3,1],[0,0,1,0,1,2,3,1],[0,0,0,1,1,2,3,1],[0,1,2,0,1,0,1,3],[0,1,0,2,1,0,1,3],[0,0,1,2,1,0,1,3],[0,1,0,1,2,0,1,3],[0,0,1,1,2,0,1,3],[0,1,2,0,0,1,1,3],[0,1,0,2,0,1,1,3],[0,0,1,2,0,1,1,3],[0,1,0,0,2,1,1,3],[0,0,1,0,2,1,1,3],[0,0,0,1,2,1,1,3],[0,1,0,1,0,2,1,3],[0,0,1,1,0,2,1,3],[0,1,0,0,1,2,1,3],[0,0,1,0,1,2,1,3],[0,0,0,1,1,2,1,3],[0,1,0,1,0,1,2,3],[0,0,1,1,0,1,2,3],[0,1,0,0,1,1,2,3],[0,0,1,0,1,1,2,3],[0,0,0,1,1,1,2,3]]
def sv_8_8 : List ℕ := [22,18,17,16,21,16,15,20,14,20,19,18,17,16,15,14,14,13,12,19,14,13,18,12,18,17,16,13,12,11,17,11,16,15,10,20,15,14,19,13,17,16,15,12,11,10,16,10,15,14,9,18,12,14,13,8]
def nv_8_8 : List ℕ := [14,18,19,13,15,20,14,16,10,12,16,17,11,15,20,14,16,15,10,17,22,16,18,12,14,19,13,18,17,12,19,13,15,14,9,16,21,15,17,11,13,18,12,17,16,11,20,14,16,15,10,18,12,14,13,8]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_8 : syt [3,3,1,1]=tabs_8_8 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_8 : (syt [3,3,1,1]).map comajS=sv_8_8 := by
  rw [tables_8_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_8 : (syt [3,3,1,1]).map (fun w => comajN w + bStat [3,3,1,1])=nv_8_8 := by
  rw [tables_8_8]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_8 : Good [3,3,1,1] := by
  change List.Perm ((syt [3,3,1,1]).map comajS) ((syt [3,3,1,1]).map (fun w => comajN w + bStat [3,3,1,1]))
  rw [left_8_8,right_8_8]
  decide
def tabs_8_9 : List (List ℕ) := [[0,1,2,0,1,2,0,1],[0,1,0,2,1,2,0,1],[0,0,1,2,1,2,0,1],[0,1,0,1,2,2,0,1],[0,0,1,1,2,2,0,1],[0,1,2,0,1,0,2,1],[0,1,0,2,1,0,2,1],[0,0,1,2,1,0,2,1],[0,1,0,1,2,0,2,1],[0,0,1,1,2,0,2,1],[0,1,2,0,0,1,2,1],[0,1,0,2,0,1,2,1],[0,0,1,2,0,1,2,1],[0,1,0,0,2,1,2,1],[0,0,1,0,2,1,2,1],[0,0,0,1,2,1,2,1],[0,1,0,1,0,2,2,1],[0,0,1,1,0,2,2,1],[0,1,0,0,1,2,2,1],[0,0,1,0,1,2,2,1],[0,0,0,1,1,2,2,1],[0,1,2,0,1,0,1,2],[0,1,0,2,1,0,1,2],[0,0,1,2,1,0,1,2],[0,1,0,1,2,0,1,2],[0,0,1,1,2,0,1,2],[0,1,2,0,0,1,1,2],[0,1,0,2,0,1,1,2],[0,0,1,2,0,1,1,2],[0,1,0,0,2,1,1,2],[0,0,1,0,2,1,1,2],[0,0,0,1,2,1,1,2],[0,1,0,1,0,2,1,2],[0,0,1,1,0,2,1,2],[0,1,0,0,1,2,1,2],[0,0,1,0,1,2,1,2],[0,0,0,1,1,2,1,2],[0,1,0,1,0,1,2,2],[0,0,1,1,0,1,2,2],[0,1,0,0,1,1,2,2],[0,0,1,0,1,1,2,2],[0,0,0,1,1,1,2,2]]
def sv_8_9 : List ℕ := [21,16,15,17,11,19,14,13,18,12,18,17,16,13,12,11,15,9,14,13,8,20,15,14,19,13,17,16,15,12,11,10,16,10,15,14,9,17,11,13,12,7]
def nv_8_9 : List ℕ := [14,19,13,15,9,16,21,15,17,11,13,18,12,17,16,11,18,12,14,13,8,15,20,14,16,10,12,17,11,16,15,10,19,13,15,14,9,17,11,13,12,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_9 : syt [3,3,2]=tabs_8_9 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_9 : (syt [3,3,2]).map comajS=sv_8_9 := by
  rw [tables_8_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_9 : (syt [3,3,2]).map (fun w => comajN w + bStat [3,3,2])=nv_8_9 := by
  rw [tables_8_9]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_9 : Good [3,3,2] := by
  change List.Perm ((syt [3,3,2]).map comajS) ((syt [3,3,2]).map (fun w => comajN w + bStat [3,3,2]))
  rw [left_8_9,right_8_9]
  decide
def tabs_8_10 : List (List ℕ) := [[0,1,2,3,4,0,0,0],[0,1,2,3,0,4,0,0],[0,1,2,0,3,4,0,0],[0,1,0,2,3,4,0,0],[0,0,1,2,3,4,0,0],[0,1,2,3,0,0,4,0],[0,1,2,0,3,0,4,0],[0,1,0,2,3,0,4,0],[0,0,1,2,3,0,4,0],[0,1,2,0,0,3,4,0],[0,1,0,2,0,3,4,0],[0,0,1,2,0,3,4,0],[0,1,0,0,2,3,4,0],[0,0,1,0,2,3,4,0],[0,0,0,1,2,3,4,0],[0,1,2,3,0,0,0,4],[0,1,2,0,3,0,0,4],[0,1,0,2,3,0,0,4],[0,0,1,2,3,0,0,4],[0,1,2,0,0,3,0,4],[0,1,0,2,0,3,0,4],[0,0,1,2,0,3,0,4],[0,1,0,0,2,3,0,4],[0,0,1,0,2,3,0,4],[0,0,0,1,2,3,0,4],[0,1,2,0,0,0,3,4],[0,1,0,2,0,0,3,4],[0,0,1,2,0,0,3,4],[0,1,0,0,2,0,3,4],[0,0,1,0,2,0,3,4],[0,0,0,1,2,0,3,4],[0,1,0,0,0,2,3,4],[0,0,1,0,0,2,3,4],[0,0,0,1,0,2,3,4],[0,0,0,0,1,2,3,4]]
def sv_8_10 : List ℕ := [22,21,20,19,18,20,19,18,17,18,17,16,16,15,14,19,18,17,16,17,16,15,15,14,13,16,15,14,14,13,12,13,12,11,10]
def nv_8_10 : List ℕ := [13,16,17,18,12,15,19,20,14,16,21,15,17,16,11,14,18,19,13,17,22,16,18,17,12,15,20,14,19,18,13,16,15,14,10]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_10 : syt [4,1,1,1,1]=tabs_8_10 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_10 : (syt [4,1,1,1,1]).map comajS=sv_8_10 := by
  rw [tables_8_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_10 : (syt [4,1,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1,1])=nv_8_10 := by
  rw [tables_8_10]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_10 : Good [4,1,1,1,1] := by
  change List.Perm ((syt [4,1,1,1,1]).map comajS) ((syt [4,1,1,1,1]).map (fun w => comajN w + bStat [4,1,1,1,1]))
  rw [left_8_10,right_8_10]
  decide
def tabs_8_11 : List (List ℕ) := [[0,1,2,3,0,1,0,0],[0,1,2,0,3,1,0,0],[0,1,0,2,3,1,0,0],[0,0,1,2,3,1,0,0],[0,1,2,0,1,3,0,0],[0,1,0,2,1,3,0,0],[0,0,1,2,1,3,0,0],[0,1,0,1,2,3,0,0],[0,0,1,1,2,3,0,0],[0,1,2,3,0,0,1,0],[0,1,2,0,3,0,1,0],[0,1,0,2,3,0,1,0],[0,0,1,2,3,0,1,0],[0,1,2,0,0,3,1,0],[0,1,0,2,0,3,1,0],[0,0,1,2,0,3,1,0],[0,1,0,0,2,3,1,0],[0,0,1,0,2,3,1,0],[0,0,0,1,2,3,1,0],[0,1,2,0,1,0,3,0],[0,1,0,2,1,0,3,0],[0,0,1,2,1,0,3,0],[0,1,0,1,2,0,3,0],[0,0,1,1,2,0,3,0],[0,1,2,0,0,1,3,0],[0,1,0,2,0,1,3,0],[0,0,1,2,0,1,3,0],[0,1,0,0,2,1,3,0],[0,0,1,0,2,1,3,0],[0,0,0,1,2,1,3,0],[0,1,0,1,0,2,3,0],[0,0,1,1,0,2,3,0],[0,1,0,0,1,2,3,0],[0,0,1,0,1,2,3,0],[0,0,0,1,1,2,3,0],[0,1,2,3,0,0,0,1],[0,1,2,0,3,0,0,1],[0,1,0,2,3,0,0,1],[0,0,1,2,3,0,0,1],[0,1,2,0,0,3,0,1],[0,1,0,2,0,3,0,1],[0,0,1,2,0,3,0,1],[0,1,0,0,2,3,0,1],[0,0,1,0,2,3,0,1],[0,0,0,1,2,3,0,1],[0,1,2,0,0,0,3,1],[0,1,0,2,0,0,3,1],[0,0,1,2,0,0,3,1],[0,1,0,0,2,0,3,1],[0,0,1,0,2,0,3,1],[0,0,0,1,2,0,3,1],[0,1,0,0,0,2,3,1],[0,0,1,0,0,2,3,1],[0,0,0,1,0,2,3,1],[0,0,0,0,1,2,3,1],[0,1,2,0,1,0,0,3],[0,1,0,2,1,0,0,3],[0,0,1,2,1,0,0,3],[0,1,0,1,2,0,0,3],[0,0,1,1,2,0,0,3],[0,1,2,0,0,1,0,3],[0,1,0,2,0,1,0,3],[0,0,1,2,0,1,0,3],[0,1,0,0,2,1,0,3],[0,0,1,0,2,1,0,3],[0,0,0,1,2,1,0,3],[0,1,0,1,0,2,0,3],[0,0,1,1,0,2,0,3],[0,1,0,0,1,2,0,3],[0,0,1,0,1,2,0,3],[0,0,0,1,1,2,0,3],[0,1,2,0,0,0,1,3],[0,1,0,2,0,0,1,3],[0,0,1,2,0,0,1,3],[0,1,0,0,2,0,1,3],[0,0,1,0,2,0,1,3],[0,0,0,1,2,0,1,3],[0,1,0,0,0,2,1,3],[0,0,1,0,0,2,1,3],[0,0,0,1,0,2,1,3],[0,0,0,0,1,2,1,3],[0,1,0,1,0,0,2,3],[0,0,1,1,0,0,2,3],[0,1,0,0,1,0,2,3],[0,0,1,0,1,0,2,3],[0,0,0,1,1,0,2,3],[0,1,0,0,0,1,2,3],[0,0,1,0,0,1,2,3],[0,0,0,1,0,1,2,3],[0,0,0,0,1,1,2,3]]
def sv_8_11 : List ℕ := [21,17,16,15,20,15,14,19,13,20,19,18,17,16,15,14,14,13,12,19,14,13,18,12,18,17,16,13,12,11,17,11,16,15,10,19,18,17,16,17,16,15,15,14,13,15,14,13,13,12,11,12,11,10,9,18,13,12,17,11,17,16,15,12,11,10,16,10,15,14,9,16,15,14,14,13,12,11,10,9,8,15,9,14,13,8,13,12,11,7]
def nv_8_11 : List ℕ := [13,17,18,12,14,19,13,15,9,12,16,17,11,15,20,14,16,15,10,16,21,15,17,11,13,18,12,17,16,11,18,12,14,13,8,11,15,16,10,14,19,13,15,14,9,13,18,12,17,16,11,14,13,12,8,15,20,14,16,10,14,19,13,18,17,12,19,13,15,14,9,12,17,11,16,15,10,15,14,13,9,17,11,16,15,10,13,12,11,7]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_11 : syt [4,2,1,1]=tabs_8_11 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_11 : (syt [4,2,1,1]).map comajS=sv_8_11 := by
  rw [tables_8_11]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_11 : (syt [4,2,1,1]).map (fun w => comajN w + bStat [4,2,1,1])=nv_8_11 := by
  rw [tables_8_11]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_11 : Good [4,2,1,1] := by
  change List.Perm ((syt [4,2,1,1]).map comajS) ((syt [4,2,1,1]).map (fun w => comajN w + bStat [4,2,1,1]))
  rw [left_8_11,right_8_11]
  decide
def tabs_8_12 : List (List ℕ) := [[0,1,2,0,1,2,0,0],[0,1,0,2,1,2,0,0],[0,0,1,2,1,2,0,0],[0,1,0,1,2,2,0,0],[0,0,1,1,2,2,0,0],[0,1,2,0,1,0,2,0],[0,1,0,2,1,0,2,0],[0,0,1,2,1,0,2,0],[0,1,0,1,2,0,2,0],[0,0,1,1,2,0,2,0],[0,1,2,0,0,1,2,0],[0,1,0,2,0,1,2,0],[0,0,1,2,0,1,2,0],[0,1,0,0,2,1,2,0],[0,0,1,0,2,1,2,0],[0,0,0,1,2,1,2,0],[0,1,0,1,0,2,2,0],[0,0,1,1,0,2,2,0],[0,1,0,0,1,2,2,0],[0,0,1,0,1,2,2,0],[0,0,0,1,1,2,2,0],[0,1,2,0,1,0,0,2],[0,1,0,2,1,0,0,2],[0,0,1,2,1,0,0,2],[0,1,0,1,2,0,0,2],[0,0,1,1,2,0,0,2],[0,1,2,0,0,1,0,2],[0,1,0,2,0,1,0,2],[0,0,1,2,0,1,0,2],[0,1,0,0,2,1,0,2],[0,0,1,0,2,1,0,2],[0,0,0,1,2,1,0,2],[0,1,0,1,0,2,0,2],[0,0,1,1,0,2,0,2],[0,1,0,0,1,2,0,2],[0,0,1,0,1,2,0,2],[0,0,0,1,1,2,0,2],[0,1,2,0,0,0,1,2],[0,1,0,2,0,0,1,2],[0,0,1,2,0,0,1,2],[0,1,0,0,2,0,1,2],[0,0,1,0,2,0,1,2],[0,0,0,1,2,0,1,2],[0,1,0,0,0,2,1,2],[0,0,1,0,0,2,1,2],[0,0,0,1,0,2,1,2],[0,0,0,0,1,2,1,2],[0,1,0,1,0,0,2,2],[0,0,1,1,0,0,2,2],[0,1,0,0,1,0,2,2],[0,0,1,0,1,0,2,2],[0,0,0,1,1,0,2,2],[0,1,0,0,0,1,2,2],[0,0,1,0,0,1,2,2],[0,0,0,1,0,1,2,2],[0,0,0,0,1,1,2,2]]
def sv_8_12 : List ℕ := [20,15,14,16,10,19,14,13,18,12,18,17,16,13,12,11,15,9,14,13,8,18,13,12,17,11,17,16,15,12,11,10,16,10,15,14,9,16,15,14,14,13,12,11,10,9,8,14,8,13,12,7,12,11,10,6]
def nv_8_12 : List ℕ := [13,18,12,14,8,15,20,14,16,10,12,17,11,16,15,10,17,11,13,12,7,14,19,13,15,9,13,18,12,17,16,11,18,12,14,13,8,11,16,10,15,14,9,14,13,12,8,16,10,15,14,9,12,11,10,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_12 : syt [4,2,2]=tabs_8_12 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_12 : (syt [4,2,2]).map comajS=sv_8_12 := by
  rw [tables_8_12]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_12 : (syt [4,2,2]).map (fun w => comajN w + bStat [4,2,2])=nv_8_12 := by
  rw [tables_8_12]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_12 : Good [4,2,2] := by
  change List.Perm ((syt [4,2,2]).map comajS) ((syt [4,2,2]).map (fun w => comajN w + bStat [4,2,2]))
  rw [left_8_12,right_8_12]
  decide
def tabs_8_13 : List (List ℕ) := [[0,1,2,0,1,0,1,0],[0,1,0,2,1,0,1,0],[0,0,1,2,1,0,1,0],[0,1,0,1,2,0,1,0],[0,0,1,1,2,0,1,0],[0,1,2,0,0,1,1,0],[0,1,0,2,0,1,1,0],[0,0,1,2,0,1,1,0],[0,1,0,0,2,1,1,0],[0,0,1,0,2,1,1,0],[0,0,0,1,2,1,1,0],[0,1,0,1,0,2,1,0],[0,0,1,1,0,2,1,0],[0,1,0,0,1,2,1,0],[0,0,1,0,1,2,1,0],[0,0,0,1,1,2,1,0],[0,1,0,1,0,1,2,0],[0,0,1,1,0,1,2,0],[0,1,0,0,1,1,2,0],[0,0,1,0,1,1,2,0],[0,0,0,1,1,1,2,0],[0,1,2,0,1,0,0,1],[0,1,0,2,1,0,0,1],[0,0,1,2,1,0,0,1],[0,1,0,1,2,0,0,1],[0,0,1,1,2,0,0,1],[0,1,2,0,0,1,0,1],[0,1,0,2,0,1,0,1],[0,0,1,2,0,1,0,1],[0,1,0,0,2,1,0,1],[0,0,1,0,2,1,0,1],[0,0,0,1,2,1,0,1],[0,1,0,1,0,2,0,1],[0,0,1,1,0,2,0,1],[0,1,0,0,1,2,0,1],[0,0,1,0,1,2,0,1],[0,0,0,1,1,2,0,1],[0,1,2,0,0,0,1,1],[0,1,0,2,0,0,1,1],[0,0,1,2,0,0,1,1],[0,1,0,0,2,0,1,1],[0,0,1,0,2,0,1,1],[0,0,0,1,2,0,1,1],[0,1,0,0,0,2,1,1],[0,0,1,0,0,2,1,1],[0,0,0,1,0,2,1,1],[0,0,0,0,1,2,1,1],[0,1,0,1,0,0,2,1],[0,0,1,1,0,0,2,1],[0,1,0,0,1,0,2,1],[0,0,1,0,1,0,2,1],[0,0,0,1,1,0,2,1],[0,1,0,0,0,1,2,1],[0,0,1,0,0,1,2,1],[0,0,0,1,0,1,2,1],[0,0,0,0,1,1,2,1],[0,1,0,1,0,1,0,2],[0,0,1,1,0,1,0,2],[0,1,0,0,1,1,0,2],[0,0,1,0,1,1,0,2],[0,0,0,1,1,1,0,2],[0,1,0,1,0,0,1,2],[0,0,1,1,0,0,1,2],[0,1,0,0,1,0,1,2],[0,0,1,0,1,0,1,2],[0,0,0,1,1,0,1,2],[0,1,0,0,0,1,1,2],[0,0,1,0,0,1,1,2],[0,0,0,1,0,1,1,2],[0,0,0,0,1,1,1,2]]
def sv_8_13 : List ℕ := [19,14,13,18,12,16,15,14,11,10,9,15,9,14,13,8,17,11,13,12,7,18,13,12,17,11,17,16,15,12,11,10,16,10,15,14,9,15,14,13,13,12,11,10,9,8,7,14,8,13,12,7,12,11,10,6,16,10,12,11,6,15,9,14,13,8,11,10,9,5]
def nv_8_13 : List ℕ := [14,19,13,15,9,11,16,10,15,14,9,18,12,14,13,8,16,10,12,11,6,13,18,12,14,8,12,17,11,16,15,10,17,11,13,12,7,10,15,9,14,13,8,13,12,11,7,16,10,15,14,9,12,11,10,6,17,11,13,12,7,15,9,14,13,8,11,10,9,5]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_13 : syt [4,3,1]=tabs_8_13 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_13 : (syt [4,3,1]).map comajS=sv_8_13 := by
  rw [tables_8_13]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_13 : (syt [4,3,1]).map (fun w => comajN w + bStat [4,3,1])=nv_8_13 := by
  rw [tables_8_13]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_13 : Good [4,3,1] := by
  change List.Perm ((syt [4,3,1]).map comajS) ((syt [4,3,1]).map (fun w => comajN w + bStat [4,3,1]))
  rw [left_8_13,right_8_13]
  decide
def tabs_8_14 : List (List ℕ) := [[0,1,0,1,0,1,0,1],[0,0,1,1,0,1,0,1],[0,1,0,0,1,1,0,1],[0,0,1,0,1,1,0,1],[0,0,0,1,1,1,0,1],[0,1,0,1,0,0,1,1],[0,0,1,1,0,0,1,1],[0,1,0,0,1,0,1,1],[0,0,1,0,1,0,1,1],[0,0,0,1,1,0,1,1],[0,1,0,0,0,1,1,1],[0,0,1,0,0,1,1,1],[0,0,0,1,0,1,1,1],[0,0,0,0,1,1,1,1]]
def sv_8_14 : List ℕ := [16,10,12,11,6,14,8,13,12,7,10,9,8,4]
def nv_8_14 : List ℕ := [16,10,12,11,6,14,8,13,12,7,10,9,8,4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_14 : syt [4,4]=tabs_8_14 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_14 : (syt [4,4]).map comajS=sv_8_14 := by
  rw [tables_8_14]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_14 : (syt [4,4]).map (fun w => comajN w + bStat [4,4])=nv_8_14 := by
  rw [tables_8_14]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_14 : Good [4,4] := by
  change List.Perm ((syt [4,4]).map comajS) ((syt [4,4]).map (fun w => comajN w + bStat [4,4]))
  rw [left_8_14,right_8_14]
  decide
def tabs_8_15 : List (List ℕ) := [[0,1,2,3,0,0,0,0],[0,1,2,0,3,0,0,0],[0,1,0,2,3,0,0,0],[0,0,1,2,3,0,0,0],[0,1,2,0,0,3,0,0],[0,1,0,2,0,3,0,0],[0,0,1,2,0,3,0,0],[0,1,0,0,2,3,0,0],[0,0,1,0,2,3,0,0],[0,0,0,1,2,3,0,0],[0,1,2,0,0,0,3,0],[0,1,0,2,0,0,3,0],[0,0,1,2,0,0,3,0],[0,1,0,0,2,0,3,0],[0,0,1,0,2,0,3,0],[0,0,0,1,2,0,3,0],[0,1,0,0,0,2,3,0],[0,0,1,0,0,2,3,0],[0,0,0,1,0,2,3,0],[0,0,0,0,1,2,3,0],[0,1,2,0,0,0,0,3],[0,1,0,2,0,0,0,3],[0,0,1,2,0,0,0,3],[0,1,0,0,2,0,0,3],[0,0,1,0,2,0,0,3],[0,0,0,1,2,0,0,3],[0,1,0,0,0,2,0,3],[0,0,1,0,0,2,0,3],[0,0,0,1,0,2,0,3],[0,0,0,0,1,2,0,3],[0,1,0,0,0,0,2,3],[0,0,1,0,0,0,2,3],[0,0,0,1,0,0,2,3],[0,0,0,0,1,0,2,3],[0,0,0,0,0,1,2,3]]
def sv_8_15 : List ℕ := [18,17,16,15,16,15,14,14,13,12,15,14,13,13,12,11,12,11,10,9,14,13,12,12,11,10,11,10,9,8,10,9,8,7,6]
def nv_8_15 : List ℕ := [10,14,15,9,13,18,12,14,13,8,12,17,11,16,15,10,13,12,11,7,11,16,10,15,14,9,14,13,12,8,12,11,10,9,6]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_15 : syt [5,1,1,1]=tabs_8_15 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_15 : (syt [5,1,1,1]).map comajS=sv_8_15 := by
  rw [tables_8_15]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_15 : (syt [5,1,1,1]).map (fun w => comajN w + bStat [5,1,1,1])=nv_8_15 := by
  rw [tables_8_15]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_15 : Good [5,1,1,1] := by
  change List.Perm ((syt [5,1,1,1]).map comajS) ((syt [5,1,1,1]).map (fun w => comajN w + bStat [5,1,1,1]))
  rw [left_8_15,right_8_15]
  decide
def tabs_8_16 : List (List ℕ) := [[0,1,2,0,1,0,0,0],[0,1,0,2,1,0,0,0],[0,0,1,2,1,0,0,0],[0,1,0,1,2,0,0,0],[0,0,1,1,2,0,0,0],[0,1,2,0,0,1,0,0],[0,1,0,2,0,1,0,0],[0,0,1,2,0,1,0,0],[0,1,0,0,2,1,0,0],[0,0,1,0,2,1,0,0],[0,0,0,1,2,1,0,0],[0,1,0,1,0,2,0,0],[0,0,1,1,0,2,0,0],[0,1,0,0,1,2,0,0],[0,0,1,0,1,2,0,0],[0,0,0,1,1,2,0,0],[0,1,2,0,0,0,1,0],[0,1,0,2,0,0,1,0],[0,0,1,2,0,0,1,0],[0,1,0,0,2,0,1,0],[0,0,1,0,2,0,1,0],[0,0,0,1,2,0,1,0],[0,1,0,0,0,2,1,0],[0,0,1,0,0,2,1,0],[0,0,0,1,0,2,1,0],[0,0,0,0,1,2,1,0],[0,1,0,1,0,0,2,0],[0,0,1,1,0,0,2,0],[0,1,0,0,1,0,2,0],[0,0,1,0,1,0,2,0],[0,0,0,1,1,0,2,0],[0,1,0,0,0,1,2,0],[0,0,1,0,0,1,2,0],[0,0,0,1,0,1,2,0],[0,0,0,0,1,1,2,0],[0,1,2,0,0,0,0,1],[0,1,0,2,0,0,0,1],[0,0,1,2,0,0,0,1],[0,1,0,0,2,0,0,1],[0,0,1,0,2,0,0,1],[0,0,0,1,2,0,0,1],[0,1,0,0,0,2,0,1],[0,0,1,0,0,2,0,1],[0,0,0,1,0,2,0,1],[0,0,0,0,1,2,0,1],[0,1,0,0,0,0,2,1],[0,0,1,0,0,0,2,1],[0,0,0,1,0,0,2,1],[0,0,0,0,1,0,2,1],[0,0,0,0,0,1,2,1],[0,1,0,1,0,0,0,2],[0,0,1,1,0,0,0,2],[0,1,0,0,1,0,0,2],[0,0,1,0,1,0,0,2],[0,0,0,1,1,0,0,2],[0,1,0,0,0,1,0,2],[0,0,1,0,0,1,0,2],[0,0,0,1,0,1,0,2],[0,0,0,0,1,1,0,2],[0,1,0,0,0,0,1,2],[0,0,1,0,0,0,1,2],[0,0,0,1,0,0,1,2],[0,0,0,0,1,0,1,2],[0,0,0,0,0,1,1,2]]
def sv_8_16 : List ℕ := [17,12,11,16,10,16,15,14,11,10,9,15,9,14,13,8,15,14,13,13,12,11,10,9,8,7,14,8,13,12,7,12,11,10,6,14,13,12,12,11,10,11,10,9,8,9,8,7,6,5,13,7,12,11,6,11,10,9,5,10,9,8,7,4]
def nv_8_16 : List ℕ := [12,17,11,13,7,11,16,10,15,14,9,16,10,12,11,6,10,15,9,14,13,8,13,12,11,7,15,9,14,13,8,11,10,9,5,9,14,8,13,12,7,12,11,10,6,11,10,9,8,5,14,8,13,12,7,12,11,10,6,10,9,8,7,4]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_16 : syt [5,2,1]=tabs_8_16 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_16 : (syt [5,2,1]).map comajS=sv_8_16 := by
  rw [tables_8_16]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_16 : (syt [5,2,1]).map (fun w => comajN w + bStat [5,2,1])=nv_8_16 := by
  rw [tables_8_16]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_16 : Good [5,2,1] := by
  change List.Perm ((syt [5,2,1]).map comajS) ((syt [5,2,1]).map (fun w => comajN w + bStat [5,2,1]))
  rw [left_8_16,right_8_16]
  decide
def tabs_8_17 : List (List ℕ) := [[0,1,0,1,0,1,0,0],[0,0,1,1,0,1,0,0],[0,1,0,0,1,1,0,0],[0,0,1,0,1,1,0,0],[0,0,0,1,1,1,0,0],[0,1,0,1,0,0,1,0],[0,0,1,1,0,0,1,0],[0,1,0,0,1,0,1,0],[0,0,1,0,1,0,1,0],[0,0,0,1,1,0,1,0],[0,1,0,0,0,1,1,0],[0,0,1,0,0,1,1,0],[0,0,0,1,0,1,1,0],[0,0,0,0,1,1,1,0],[0,1,0,1,0,0,0,1],[0,0,1,1,0,0,0,1],[0,1,0,0,1,0,0,1],[0,0,1,0,1,0,0,1],[0,0,0,1,1,0,0,1],[0,1,0,0,0,1,0,1],[0,0,1,0,0,1,0,1],[0,0,0,1,0,1,0,1],[0,0,0,0,1,1,0,1],[0,1,0,0,0,0,1,1],[0,0,1,0,0,0,1,1],[0,0,0,1,0,0,1,1],[0,0,0,0,1,0,1,1],[0,0,0,0,0,1,1,1]]
def sv_8_17 : List ℕ := [15,9,11,10,5,14,8,13,12,7,10,9,8,4,13,7,12,11,6,11,10,9,5,9,8,7,6,3]
def nv_8_17 : List ℕ := [15,9,11,10,5,14,8,13,12,7,10,9,8,4,13,7,12,11,6,11,10,9,5,9,8,7,6,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_17 : syt [5,3]=tabs_8_17 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_17 : (syt [5,3]).map comajS=sv_8_17 := by
  rw [tables_8_17]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_17 : (syt [5,3]).map (fun w => comajN w + bStat [5,3])=nv_8_17 := by
  rw [tables_8_17]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_17 : Good [5,3] := by
  change List.Perm ((syt [5,3]).map comajS) ((syt [5,3]).map (fun w => comajN w + bStat [5,3]))
  rw [left_8_17,right_8_17]
  decide
def tabs_8_18 : List (List ℕ) := [[0,1,2,0,0,0,0,0],[0,1,0,2,0,0,0,0],[0,0,1,2,0,0,0,0],[0,1,0,0,2,0,0,0],[0,0,1,0,2,0,0,0],[0,0,0,1,2,0,0,0],[0,1,0,0,0,2,0,0],[0,0,1,0,0,2,0,0],[0,0,0,1,0,2,0,0],[0,0,0,0,1,2,0,0],[0,1,0,0,0,0,2,0],[0,0,1,0,0,0,2,0],[0,0,0,1,0,0,2,0],[0,0,0,0,1,0,2,0],[0,0,0,0,0,1,2,0],[0,1,0,0,0,0,0,2],[0,0,1,0,0,0,0,2],[0,0,0,1,0,0,0,2],[0,0,0,0,1,0,0,2],[0,0,0,0,0,1,0,2],[0,0,0,0,0,0,1,2]]
def sv_8_18 : List ℕ := [13,12,11,11,10,9,10,9,8,7,9,8,7,6,5,8,7,6,5,4,3]
def nv_8_18 : List ℕ := [8,13,7,12,11,6,11,10,9,5,10,9,8,7,4,9,8,7,6,5,3]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_18 : syt [6,1,1]=tabs_8_18 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_18 : (syt [6,1,1]).map comajS=sv_8_18 := by
  rw [tables_8_18]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_18 : (syt [6,1,1]).map (fun w => comajN w + bStat [6,1,1])=nv_8_18 := by
  rw [tables_8_18]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_18 : Good [6,1,1] := by
  change List.Perm ((syt [6,1,1]).map comajS) ((syt [6,1,1]).map (fun w => comajN w + bStat [6,1,1]))
  rw [left_8_18,right_8_18]
  decide
def tabs_8_19 : List (List ℕ) := [[0,1,0,1,0,0,0,0],[0,0,1,1,0,0,0,0],[0,1,0,0,1,0,0,0],[0,0,1,0,1,0,0,0],[0,0,0,1,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,1,0,0],[0,0,0,1,0,1,0,0],[0,0,0,0,1,1,0,0],[0,1,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,1,0],[0,0,0,0,1,0,1,0],[0,0,0,0,0,1,1,0],[0,1,0,0,0,0,0,1],[0,0,1,0,0,0,0,1],[0,0,0,1,0,0,0,1],[0,0,0,0,1,0,0,1],[0,0,0,0,0,1,0,1],[0,0,0,0,0,0,1,1]]
def sv_8_19 : List ℕ := [12,6,11,10,5,10,9,8,4,9,8,7,6,3,8,7,6,5,4,2]
def nv_8_19 : List ℕ := [12,6,11,10,5,10,9,8,4,9,8,7,6,3,8,7,6,5,4,2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_19 : syt [6,2]=tabs_8_19 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_19 : (syt [6,2]).map comajS=sv_8_19 := by
  rw [tables_8_19]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_19 : (syt [6,2]).map (fun w => comajN w + bStat [6,2])=nv_8_19 := by
  rw [tables_8_19]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_19 : Good [6,2] := by
  change List.Perm ((syt [6,2]).map comajS) ((syt [6,2]).map (fun w => comajN w + bStat [6,2]))
  rw [left_8_19,right_8_19]
  decide
def tabs_8_20 : List (List ℕ) := [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]]
def sv_8_20 : List ℕ := [7,6,5,4,3,2,1]
def nv_8_20 : List ℕ := [7,6,5,4,3,2,1]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_20 : syt [7,1]=tabs_8_20 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_20 : (syt [7,1]).map comajS=sv_8_20 := by
  rw [tables_8_20]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_20 : (syt [7,1]).map (fun w => comajN w + bStat [7,1])=nv_8_20 := by
  rw [tables_8_20]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_20 : Good [7,1] := by
  change List.Perm ((syt [7,1]).map comajS) ((syt [7,1]).map (fun w => comajN w + bStat [7,1]))
  rw [left_8_20,right_8_20]
  decide
def tabs_8_21 : List (List ℕ) := [[0,0,0,0,0,0,0,0]]
def sv_8_21 : List ℕ := [0]
def nv_8_21 : List ℕ := [0]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma tables_8_21 : syt [8]=tabs_8_21 := by
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma left_8_21 : (syt [8]).map comajS=sv_8_21 := by
  rw [tables_8_21]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma right_8_21 : (syt [8]).map (fun w => comajN w + bStat [8])=nv_8_21 := by
  rw [tables_8_21]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma good_8_21 : Good [8] := by
  change List.Perm ((syt [8]).map comajS) ((syt [8]).map (fun w => comajN w + bStat [8]))
  rw [left_8_21,right_8_21]
  decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma all_8 : ∀ lam ∈ partitions 8,Good lam := by
  intro lam h
  change lam ∈ [[1,1,1,1,1,1,1,1],[2,1,1,1,1,1,1],[2,2,1,1,1,1],[2,2,2,1,1],[2,2,2,2],[3,1,1,1,1,1],[3,2,1,1,1],[3,2,2,1],[3,3,1,1],[3,3,2],[4,1,1,1,1],[4,2,1,1],[4,2,2],[4,3,1],[4,4],[5,1,1,1],[5,2,1],[5,3],[6,1,1],[6,2],[7,1],[8]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_8_0
  · exact good_8_1
  · exact good_8_2
  · exact good_8_3
  · exact good_8_4
  · exact good_8_5
  · exact good_8_6
  · exact good_8_7
  · exact good_8_8
  · exact good_8_9
  · exact good_8_10
  · exact good_8_11
  · exact good_8_12
  · exact good_8_13
  · exact good_8_14
  · exact good_8_15
  · exact good_8_16
  · exact good_8_17
  · exact good_8_18
  · exact good_8_19
  · exact good_8_20
  · exact good_8_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma whole : ∀ n ≤ 8, ∀ lam ∈ partitions n,List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro n hn
  interval_cases n
  · exact all_0
  · exact all_1
  · exact all_2
  · exact all_3
  · exact all_4
  · exact all_5
  · exact all_6
  · exact all_7
  · exact all_8
end D8SYT

theorem OMA.solution : type_of% @OMA.S_mo_385374.main := D8SYT.whole
