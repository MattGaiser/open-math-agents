import OMAStatements.S_mo_391547

/-!
Independent finite kernel certificates for the exact n≤7 target.
The general identity is known: Per Alexandersson and Olivia Nabawanda,
Peaks are preserved under run-sorting, ECA2:1(2022)S2R2,
DOI10.54550/ECA2022V2S1R2, arXiv2104.04220.
Formal statement: @zarnab222-dev, PR118651.
-/

namespace D8RunSort
open OMA.S_mo_391547

def agrees (n k : ℕ) : Prop :=
  ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length=k)).length =
    ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length=k)).length

instance (n k : ℕ) : Decidable (agrees n k) := inferInstanceAs (Decidable (_ = _))

lemma peaks_length (p : List ℕ) : (peaks p).length ≤ p.length := by
  induction p with
  | nil => simp [peaks]
  | cons a l ih =>
    cases l with
    | nil => simp [peaks]
    | cons b t =>
      cases t with
      | nil => simp [peaks]
      | cons c t =>
        rw [peaks]
        split_ifs <;> simp only [List.length_append,List.length_singleton,List.length_nil,List.length_cons] at * <;> omega

lemma flatten_runs (p : List ℕ) : (runs p).flatten=p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have h : (runs (a::l)).flatten=a::(runs l).flatten := by
      cases hr : runs l with
      | nil => simp [runs,hr]
      | cons r rs =>
        cases r with
        | nil => simp [runs,hr]
        | cons b t =>
          by_cases hab : a<b <;> simp [runs,hr,hab]
    rw [h,ih]

lemma runsort_length (p : List ℕ) : (runsort p).length=p.length := by
  have h := (List.perm_insertionSort (fun r s : List ℕ => r.headD 0 ≤ s.headD 0) (runs p)).flatten.length_eq
  simpa only [runsort,flatten_runs] using h

lemma cert0 : ∀ k : Fin 8, agrees 0 k.val := by decide

lemma cert1 : ∀ k : Fin 8, agrees 1 k.val := by decide

lemma cert2 : ∀ k : Fin 8, agrees 2 k.val := by decide

lemma cert3 : ∀ k : Fin 8, agrees 3 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert4 : ∀ k : Fin 8, agrees 4 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert5 : ∀ k : Fin 8, agrees 5 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert6 : ∀ k : Fin 8, agrees 6 k.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
lemma cert7 : ∀ k : Fin 8, agrees 7 k.val := by decide

lemma certified (n : ℕ) (hn : n≤7) (k : Fin 8) : agrees n k.val := by
  interval_cases n
  · exact cert0 k
  · exact cert1 k
  · exact cert2 k
  · exact cert3 k
  · exact cert4 k
  · exact cert5 k
  · exact cert6 k
  · exact cert7 k

lemma large_count_zero (n k : ℕ) (hn : n≤7) (hk : 7<k) : agrees n k := by
  have hb (p : List ℕ) (hp : p ∈ (List.range' 1 n).permutations') : p.length=n := by
    simpa using (List.mem_permutations'.mp hp).length_eq
  have hleft : ((List.range' 1 n).permutations'.filter (fun p => (peaks p).length=k))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp he
    have he' : (peaks p).length=k := of_decide_eq_true he
    have h := peaks_length p
    rw [hb p hp] at h
    omega
  have hright : ((List.range' 1 n).permutations'.filter (fun p => (peaks (runsort p)).length=k))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp he
    have he' : (peaks (runsort p)).length=k := of_decide_eq_true he
    have h := peaks_length (runsort p)
    rw [runsort_length,hb p hp] at h
    omega
  unfold agrees
  rw [hleft,hright]

end D8RunSort

theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  by_cases hk : k≤7
  · exact D8RunSort.certified n hn ⟨k,by omega⟩
  · exact D8RunSort.large_count_zero n k hn (by omega)

