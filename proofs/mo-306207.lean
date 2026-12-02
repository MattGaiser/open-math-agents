import OMAStatements.S_mo_306207
namespace D8CycleTrace
open OMA.S_mo_306207
abbrev G : SimpleGraph (Fin 2) := ⊤
lemma edge_card : G.edgeFinset.card = 1 := by decide
lemma regular : G.IsRegularOfDegree 1 := by unfold SimpleGraph.IsRegularOfDegree; decide
lemma no_cycles (v : Fin 2) :
    {w : G.Walk v v | w.IsCycle ∧ w.length=4} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hle : (4 : ℕ) ≤ 1 := calc
    4 = w.length := hw.2.symm
    _ ≤ G.edgeFinset.card := hw.1.isTrail.length_le_card_edgeFinset
    _ = 1 := edge_card
  exact (by decide : ¬ ((4 : ℕ) ≤ 1)) hle
lemma count_zero : cycleCount G 4=0 := by simp [cycleCount,no_cycles]
lemma trace_four : Matrix.trace (G.adjMatrix ℤ ^ 4)=2 := by decide
lemma no_whole : ¬ (∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree d → ∀ k : ℕ,3 ≤ k →
      (cycleCount G k : ℤ)=Matrix.trace (G.adjMatrix ℤ ^ k)) := by
  intro h
  have hh := h 2 1 G regular 4 (by decide)
  rw [count_zero,trace_four] at hh
  exact (by decide : ¬ ((0 : ℤ)=2)) hh
end D8CycleTrace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := D8CycleTrace.no_whole
