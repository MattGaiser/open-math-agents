import OMAStatements.S_mo_147326
import Mathlib

namespace D8Domino
open OMA.S_mo_147326

set_option maxHeartbeats 2000000 in
lemma case_1 : ((partitions (2 * 1)).filter (fun t => tilings t = 1)).length = 2 * (partitions 1).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_2 : ((partitions (2 * 2)).filter (fun t => tilings t = 1)).length = 2 * (partitions 2).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_3 : ((partitions (2 * 3)).filter (fun t => tilings t = 1)).length = 2 * (partitions 3).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_4 : ((partitions (2 * 4)).filter (fun t => tilings t = 1)).length = 2 * (partitions 4).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_5 : ((partitions (2 * 5)).filter (fun t => tilings t = 1)).length = 2 * (partitions 5).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_6 : ((partitions (2 * 6)).filter (fun t => tilings t = 1)).length = 2 * (partitions 6).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_7 : ((partitions (2 * 7)).filter (fun t => tilings t = 1)).length = 2 * (partitions 7).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_8 : ((partitions (2 * 8)).filter (fun t => tilings t = 1)).length = 2 * (partitions 8).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_9 : ((partitions (2 * 9)).filter (fun t => tilings t = 1)).length = 2 * (partitions 9).length := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma case_10 : ((partitions (2 * 10)).filter (fun t => tilings t = 1)).length = 2 * (partitions 10).length := by
  decide +kernel

lemma full : type_of% @OMA.S_mo_147326.main := by
  intro n hn
  have h1 := (Finset.mem_Icc.mp hn).1
  have h2 := (Finset.mem_Icc.mp hn).2
  interval_cases n
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
end D8Domino


theorem OMA.solution : type_of% @OMA.S_mo_147326.main := D8Domino.full
