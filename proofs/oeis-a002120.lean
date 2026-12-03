import OMAStatements.S_oeis_a002120

open scoped BigOperators
open OMA.S_oeis_a002120

namespace D7PrimeRecurrence

def forcing (n : ℕ) : ℤ := if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0

def seq (n : ℕ) : ℤ :=
  if hn : n ≤ 2 then (if n = 2 then -2 else 0)
  else forcing n - seq (n - 2) +
    ∑ q : ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)), seq (n - q.val)
termination_by n
decreasing_by
  · omega
  · have hq := (Finset.mem_filter.mp q.property).2.2
    omega

lemma seq_property : IsA002120 seq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [seq]
    norm_num
  · rw [seq]
    norm_num
  · rw [seq]
    norm_num
  · intro n hn
    have he : seq n = forcing n - seq (n - 2) +
        ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
      rw [seq, dif_neg (by omega)]
      apply congrArg (fun z : ℤ => forcing n - seq (n - 2) + z)
      convert! (Finset.sum_coe_sort ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q))
        (fun q => seq (n - q))) using 1
    change seq n + seq (n - 2) -
      (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q)) = forcing n
    rw [he]
    ring

theorem whole : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨seq, seq_property, ?_⟩
  intro a ha
  rcases ha with ⟨ha0, ha1, ha2, har⟩
  rcases seq_property with ⟨hs0, hs1, hs2, hsr⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp_all
    · have hd : a (n - 2) = seq (n - 2) := ih _ (by omega)
      have hsum :
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
        apply Finset.sum_congr rfl
        intro q hq
        apply ih
        have hqp := (Finset.mem_filter.mp hq).2.2
        omega
      have haN := har n (by omega)
      have hsN := hsr n (by omega)
      rw [hd, hsum] at haN
      linarith

end D7PrimeRecurrence

theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := D7PrimeRecurrence.whole
