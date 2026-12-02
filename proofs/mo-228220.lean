import OMAStatements.S_mo_228220

namespace D8MonotoneCounts

abbrev count (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (n+1) → Fin (n+1))).filter
    (fun f => ∀ i j : Fin (n+1), i ≤ j → f i ≤ f j)).card

set_option maxRecDepth 4096 in
lemma case0 : count 0=1 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case1 : count 1=3 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case2 : count 2=10 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case3 : count 3=35 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case4 : count 4=126 := by decide +kernel

lemma whole : ∀ n ∈ Finset.range 5,
    ((Finset.univ : Finset (Fin (n+1) → Fin (n+1))).filter
      (fun f => ∀ i j : Fin (n+1), i ≤ j → f i ≤ f j)).card = (2*n+1).choose n := by
  intro n hn
  have hn' : n < 5 := Finset.mem_range.mp hn
  interval_cases n
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4

end D8MonotoneCounts

theorem OMA.solution : type_of% @OMA.S_mo_228220.main := D8MonotoneCounts.whole
