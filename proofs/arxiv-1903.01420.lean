import OMAStatements.S_arxiv_1903_01420

namespace D8Chevalley
open OMA.S_arxiv_1903_01420

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def UnitUpper {n : ℕ} (A : Mat n) : Prop :=
  (∀ i, A i i=1) ∧ ∀ i j, j < i → A i j=0

noncomputable def firstSum {n : ℕ} (A : Mat n) : ℝ :=
  ∑ i : Fin n, A i.castSucc i.succ

lemma entry_mul {n : ℕ} (j : Fin n) (t : ℝ) (A : Mat n) (i k : Fin (n+1)) :
    (x n j t*A) i k = A i k + if i=j.castSucc then t*A j.succ k else 0 := by
  rw [x,add_mul,one_mul,Matrix.add_apply]
  by_cases hi : i=j.castSucc
  · subst i
    simp
  · simp [hi,Matrix.single_mul_apply_of_ne t j.castSucc j.succ i k hi A]

lemma unitUpper_one (n : ℕ) : UnitUpper (1 : Mat n) := by
  constructor
  · intro i;simp
  · intro i j h
    simp [Matrix.one_apply,ne_of_gt h]

lemma unitUpper_step {n : ℕ} (j : Fin n) (t : ℝ) (A : Mat n) (hA : UnitUpper A) :
    UnitUpper (x n j t*A) := by
  constructor
  · intro i
    rw [entry_mul,hA.1]
    by_cases hi : i=j.castSucc
    · subst i
      rw [if_pos rfl,hA.2 _ _ (by simp)]
      ring
    · simp [hi]
  · intro i k hk
    rw [entry_mul,hA.2 i k hk]
    by_cases hi : i=j.castSucc
    · subst i
      rw [if_pos rfl,hA.2 j.succ k (by change k.val < j.val+1;change k.val < j.val at hk;omega)]
      ring
    · simp [hi]

lemma firstSum_step {n : ℕ} (j : Fin n) (t : ℝ) (A : Mat n) (hA : UnitUpper A) :
    firstSum (x n j t*A) = t+firstSum A := by
  classical
  have he (i : Fin n) : (x n j t*A) i.castSucc i.succ =
      A i.castSucc i.succ + if i=j then t else 0 := by
    rw [entry_mul]
    by_cases hi : i=j
    · subst i;simp [hA.1]
    · have hc : i.castSucc ≠ j.castSucc := by
        intro hc
        apply hi
        exact Fin.ext (congrArg (fun k : Fin (n+1) => k.val) hc)
      simp [hi,hc]
  simp only [firstSum,he,Finset.sum_add_distrib]
  simp
  ring

lemma list_invariants {n : ℕ} (l : List (Fin n × ℝ)) :
    UnitUpper ((l.map fun a => x n a.1 a.2).prod) ∧
      firstSum ((l.map fun a => x n a.1 a.2).prod) = (l.map Prod.snd).sum := by
  induction l with
  | nil =>
    constructor
    · exact unitUpper_one n
    · simp only [List.map_nil,List.prod_nil,List.sum_nil]
      unfold firstSum
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have hv := congrArg Fin.val h
        change i.val = i.val+1 at hv
        omega
      simp [Matrix.one_apply,hne]
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    exact ⟨unitUpper_step a.1 a.2 _ ih.1, by rw [firstSum_step a.1 a.2 _ ih.1,ih.2]⟩

lemma firstSum_f (n d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ) :
    firstSum (f n d Q t) = ∑ i, t i := by
  have h := (list_invariants (List.ofFn fun i => (Q i,t i))).2
  simpa [f,List.map_ofFn,Function.comp_def,List.sum_ofFn] using h

end D8Chevalley

namespace D8Chevalley
open OMA.S_arxiv_1903_01420

lemma sum_pos (n d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hp : f n d Q t ≠ 1) : 0 < ∑ i, t i := by
  have hn : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ => ht i)
  apply lt_of_le_of_ne hn
  intro hz
  have hzero : ∀ i, t i=0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht i)).mp hz.symm
    exact fun i => h i (Finset.mem_univ _)
  apply hp
  simp [f,x,hzero,List.ofFn_const]

lemma whole (n d : ℕ) (Q : Fin d → Fin n) (p : Mat n) (hp : p ≠ 1) :
    ∃ K : ℝ, 0 < K ∧
      {t : Fin d → ℝ | (∀ k, 0 ≤ t k) ∧ f n d Q t=p} =
      {t : Fin d → ℝ | ((∀ k, 0 ≤ t k) ∧ ∑ k,t k=K) ∧ f n d Q t=p} := by
  classical
  refine ⟨if 0 < firstSum p then firstSum p else 1, ?_, ?_⟩
  · split_ifs with h
    · exact h
    · norm_num
  · ext t
    constructor
    · rintro ⟨ht,hp'⟩
      have hsum : ∑ i, t i=firstSum p := by rw [←hp',firstSum_f]
      have hpos : 0 < firstSum p := by
        rw [←hsum]
        exact sum_pos n d Q t ht (by rw [hp'];exact hp)
      exact ⟨⟨ht,by simpa only [if_pos hpos] using hsum⟩,hp'⟩
    · rintro ⟨⟨ht,_⟩,hp'⟩
      exact ⟨ht,hp'⟩

end D8Chevalley

 theorem OMA.solution : type_of% @OMA.S_arxiv_1903_01420.main := D8Chevalley.whole
