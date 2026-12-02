import OMAStatements.S_mo_223262

lemma D8Indiscrete.whole : ¬ (∀ (I X : Type) [TopologicalSpace X],
    TopologicalSpace.SeparableSpace X → (∃ a b : X,a ≠ b) →
    (TopologicalSpace.SeparableSpace (I → X) ↔ Countable I)) := by
  intro h
  letI : TopologicalSpace Bool := ⊤
  have hs : TopologicalSpace.SeparableSpace ((ℕ → Bool) → Bool) := by
    refine ⟨⟨{fun _ => false},Set.countable_singleton _,?_⟩⟩
    exact dense_indiscrete (Set.singleton_nonempty _)
  have hc : Countable (ℕ → Bool) := (h (ℕ → Bool) Bool inferInstance ⟨false,true,by decide⟩).1 hs
  letI : Countable (ℕ → Bool) := hc
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(f n n)
  obtain ⟨n,hn⟩ := hf d
  have hh : f n n= !(f n n) := congrFun hn n
  cases he : f n n <;> simp [he] at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := D8Indiscrete.whole
