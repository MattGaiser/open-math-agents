import OMAStatements.S_mo_385374

namespace D8SYT
open OMA.S_mo_385374
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
lemma whole : ∀ n ≤ 8, ∀ lam ∈ partitions n,
    List.Perm ((syt lam).map comajS) ((syt lam).map (fun w => comajN w + bStat lam)) := by
  intro n hn
  interval_cases n <;> decide
end D8SYT

theorem OMA.solution : type_of% @OMA.S_mo_385374.main := D8SYT.whole
