import OMAStatements.S_mo_194345

namespace D8GraphCount
open OMA.S_mo_194345
abbrev edge {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b
lemma edge_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (hs : s.card=2) :
    edge Gᶜ s ↔ ¬ edge G s := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hs
  simp [edge,SimpleGraph.compl_adj,hab,hab.symm,G.adj_comm]
lemma inner_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner Gᶜ s + inner G s = s.card.choose 2 := by
  classical
  have heq : (s.powersetCard 2).filter (edge Gᶜ) =
      (s.powersetCard 2).filter (fun e => ¬ edge G e) := by
    apply Finset.filter_congr
    intro e he
    exact edge_compl G e (Finset.mem_powersetCard.mp he).2
  have h₁ : inner Gᶜ s = ((s.powersetCard 2).filter (edge Gᶜ)).card := by
    unfold OMA.S_mo_194345.inner
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have h₂ : inner G s = ((s.powersetCard 2).filter (edge G)).card := by
    unfold OMA.S_mo_194345.inner
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [h₁,h₂]
  rw [heq]
  have hh := Finset.card_filter_add_card_filter_not (s := s.powersetCard 2) (edge G)
  simpa [Nat.add_comm] using hh
lemma odd_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (hs : s.card=3) :
    Odd (inner Gᶜ s) ↔ ¬ Odd (inner G s) := by
  have hh := inner_compl G s
  rw [hs] at hh
  norm_num at hh
  simp only [Nat.odd_iff]
  omega
lemma statistics {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges Gᶜ + numEdges G = n.choose 2 ∧
    oddTriples Gᶜ + oddTriples G = n.choose 3 := by
  classical
  constructor
  · simpa [numEdges] using inner_compl G Finset.univ
  · have heq : (Finset.univ.powersetCard 3).filter (fun s => Odd (inner Gᶜ s)) =
        (Finset.univ.powersetCard 3).filter (fun s => ¬ Odd (inner G s)) := by
      apply Finset.filter_congr
      intro s hs
      exact odd_compl G s (Finset.mem_powersetCard.mp hs).2
    change ((Finset.univ.powersetCard 3).filter (fun s => Odd (inner Gᶜ s))).card +
      ((Finset.univ.powersetCard 3).filter (fun s => Odd (inner G s))).card = _
    rw [heq]
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard 3)
      (fun s => Odd (inner G s))
    simpa [Nat.add_comm] using hh
lemma whole : ∀ n e t : ℕ, e ≤ n.choose 2 → t ≤ n.choose 3 →
    count n e t = count n (n.choose 2-e) (n.choose 3-t) := by
  classical
  intro n e t he ht
  unfold count
  apply Finset.card_bij (fun G _ => Gᶜ)
  · intro G hG
    obtain ⟨hE,hT⟩ := (Finset.mem_filter.mp hG).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · have hh := (statistics G).1
      rw [hE] at hh
      omega
    · have hh := (statistics G).2
      rw [hT] at hh
      omega
  · intro G hG H hH hGH
    simpa using congrArg (fun K : SimpleGraph (Fin n) => Kᶜ) hGH
  · intro G hG
    refine ⟨Gᶜ,?_,by simp⟩
    obtain ⟨hE,hT⟩ := (Finset.mem_filter.mp hG).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · have hh := (statistics G).1
      rw [hE] at hh
      omega
    · have hh := (statistics G).2
      rw [hT] at hh
      omega
end D8GraphCount

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := D8GraphCount.whole
