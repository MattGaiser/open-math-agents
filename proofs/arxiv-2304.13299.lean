import OMAStatements.S_arxiv_2304_13299
namespace D8Cover
open OMA.S_arxiv_2304_13299
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def energy (D : Clusters V) : ℕ :=
  (D.map fun A => A.card * (Fintype.card V - A.card)).sum
lemma cost_pair {A B : Finset V} (hI : (A ∩ B).Nonempty) :
    (A ∪ B).card - 1 + ((A ∩ B).card - 1) = A.card - 1 + (B.card - 1) := by
  have hu := Finset.card_union_add_card_inter A B
  have hi := hI.card_pos
  have ha := Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hb := Finset.card_le_card (Finset.inter_subset_right : A ∩ B ⊆ B)
  omega
lemma energy_pair {A B : Finset V} (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    (A ∪ B).card * (Fintype.card V - (A ∪ B).card) +
      (A ∩ B).card * (Fintype.card V - (A ∩ B).card) <
      A.card * (Fintype.card V - A.card) + B.card * (Fintype.card V - B.card) := by
  have hIA : (A ∩ B).card < A.card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_left,fun h => hAB (fun x hx => (Finset.mem_inter.mp (h hx)).2)⟩
  have hIB : (A ∩ B).card < B.card := by
    apply Finset.card_lt_card
    exact ⟨Finset.inter_subset_right,fun h => hBA (fun x hx => (Finset.mem_inter.mp (h hx)).1)⟩
  have hU := Finset.card_union_add_card_inter A B
  have hA := Finset.card_le_univ A
  have hB := Finset.card_le_univ B
  have hUnion := Finset.card_le_univ (A ∪ B)
  have hInter := Finset.card_le_univ (A ∩ B)
  have eA := Nat.sub_add_cancel hA
  have eB := Nat.sub_add_cancel hB
  have eU := Nat.sub_add_cancel hUnion
  have eI := Nat.sub_add_cancel hInter
  have hp : 0 < (A.card - (A ∩ B).card) * (B.card - (A ∩ B).card) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hIA) (Nat.sub_pos_of_lt hIB)
  have dA := Nat.sub_add_cancel (Nat.le_of_lt hIA)
  have dB := Nat.sub_add_cancel (Nat.le_of_lt hIB)
  nlinarith
lemma cover_pair (A B : Finset V) (i j : V) :
    (if i ∈ A ∧ j ∈ A then 1 else 0) + (if i ∈ B ∧ j ∈ B then 1 else 0) ≤
    (if i ∈ A ∪ B ∧ j ∈ A ∪ B then 1 else 0) +
      (if i ∈ A ∩ B ∧ j ∈ A ∩ B then 1 else 0) := by
  classical
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
    simp [hiA,hiB,hjA,hjB]
lemma coverCount_cons (A : Finset V) (D : Clusters V) (i j : V) :
    coverCount (A ::ₘ D) i j = (if i ∈ A ∧ j ∈ A then 1 else 0) + coverCount D i j := by
  classical
  by_cases h : i ∈ A ∧ j ∈ A <;> simp [coverCount,h,add_comm]
lemma cost_cons (A : Finset V) (D : Clusters V) :
    clusterCost (A ::ₘ D) = A.card - 1 + clusterCost D := by simp [clusterCost]
lemma energy_cons (A : Finset V) (D : Clusters V) :
    energy (A ::ₘ D) = A.card * (Fintype.card V - A.card) + energy D := by simp [energy]

lemma laminarize (D : Clusters V) (hNE : ∀ A ∈ D, A.Nonempty) :
    ∃ L : Clusters V, laminar L ∧ (∀ A ∈ L, A.Nonempty) ∧
      clusterCost L = clusterCost D ∧ ∀ i j, coverCount D i j ≤ coverCount L i j := by
  classical
  induction he : energy D using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hl : laminar D
    · exact ⟨D,hl,hNE,rfl,fun _ _ => le_rfl⟩
    · unfold laminar at hl
      push_neg at hl
      obtain ⟨A,hA,B,hB,hAB,hBA,hDis⟩ := hl
      have hne : B ≠ A := by intro h; subst B; exact hAB (Finset.Subset.refl A)
      obtain ⟨D0,rfl⟩ := Multiset.exists_cons_of_mem hA
      have hB0 : B ∈ D0 := (Multiset.mem_cons.mp hB).resolve_left hne
      obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hB0
      have hI : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hDis
      have hU : (A ∪ B).Nonempty := by
        obtain ⟨x,hx⟩ := hI
        exact ⟨x,Finset.mem_union_left B (Finset.mem_inter.mp hx).1⟩
      let Dnew := (A ∪ B) ::ₘ (A ∩ B) ::ₘ R
      have hNEnew : ∀ C ∈ Dnew, C.Nonempty := by
        intro C hC
        simp only [Dnew,Multiset.mem_cons] at hC
        rcases hC with rfl | rfl | hC
        · exact hU
        · exact hI
        · exact hNE C (by simp [hC])
      have hEnergy : energy Dnew < n := by
        rw [← he]
        simpa only [Dnew,energy_cons,add_assoc] using
          Nat.add_lt_add_right (energy_pair hAB hBA) (energy R)
      have hCost : clusterCost Dnew = clusterCost (A ::ₘ B ::ₘ R) := by
        simp only [Dnew,cost_cons]
        have h := cost_pair hI
        omega
      have hCover (i j : V) : coverCount (A ::ₘ B ::ₘ R) i j ≤ coverCount Dnew i j := by
        simp only [Dnew,coverCount_cons]
        have h := cover_pair A B i j
        omega
      obtain ⟨L,hL,hNEL,hCL,hCovL⟩ := ih (energy Dnew) hEnergy Dnew hNEnew rfl
      exact ⟨L,hL,hNEL,hCL.trans hCost,fun i j => (hCover i j).trans (hCovL i j)⟩
lemma whole (G : SimpleGraph V) : logCanonicalThreshold G = packingOptimum G := by
  classical
  unfold logCanonicalThreshold packingOptimum
  congr 1
  ext s
  constructor
  · rintro ⟨m,a,D,hm,hD,hLam,hs⟩
    exact ⟨m,a,D,hm,hD,hs⟩
  · rintro ⟨m,a,D,hm,hD,hs⟩
    obtain ⟨L,hLam,hNE,hCost,hCover⟩ := laminarize D hD.1
    refine ⟨m,a,L,hm,⟨hNE,?_⟩,hLam,?_⟩
    · intro i j hij
      exact (hD.2 i j hij).trans (Nat.add_le_add_left (hCover i j) _)
    · simpa only [price,hCost] using hs
end
end D8Cover

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299.main := @D8Cover.whole
