import OMAStatements.S_mo_291809
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Separation.Regular
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

namespace D8Reed
open Set
open OMA.S_mo_291809

def U : PUnit → ℕ → Set PUnit := fun _ _ => univ

theorem local_U : localBase U := by
  constructor
  · intro x n
    exact ⟨isOpen_univ, trivial, by simp [U]⟩
  · intro x O hO hx
    have he : O = univ := (show O.Nonempty from ⟨x, hx⟩).eq_univ
    exact ⟨0, by simp [U, he]⟩

theorem bound_one : cellularBound PUnit 1 := by
  intro F hF _
  apply Set.Subsingleton.cardinalMk_le_one
  intro S hS T hT
  exact (hF S hS).2.eq_univ.trans (hF T hT).2.eq_univ.symm

def p (k : ℕ) : PUnit × List ℕ := (PUnit.unit, [k])

theorem head_of_basic {k : ℕ} {q : PUnit × List ℕ}
    (h : q ∈ basic U 0 (p k)) : q.2.head? = some k := by
  rcases h with rfl | ⟨x, t, ht, hall, hx, rfl⟩ <;> rfl

theorem basic_open (k : ℕ) :
    @IsOpen (PUnit × List ℕ) (reedTopology U) (basic U 0 (p k)) := by
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨0, p k, rfl⟩

theorem disjoint_basics : Disjoint (basic U 0 (p 0)) (basic U 0 (p 1)) := by
  rw [Set.disjoint_left]
  intro q h₀ h₁
  have he := (head_of_basic h₀).symm.trans (head_of_basic h₁)
  simp at he

theorem not_bound_one : ¬ @cellularBound (PUnit × List ℕ) (reedTopology U) 1 := by
  intro h
  let A := basic U 0 (p 0)
  let B := basic U 0 (p 1)
  let F : Set (Set (PUnit × List ℕ)) := {A, B}
  have ho : ∀ s ∈ F, @IsOpen _ (reedTopology U) s ∧ s.Nonempty := by
    intro s hs
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact ⟨basic_open 0, ⟨p 0, Or.inl rfl⟩⟩
    · exact ⟨basic_open 1, ⟨p 1, Or.inl rfl⟩⟩
  have hd : F.Pairwise Disjoint := by
    intro s hs t ht hst
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hst rfl).elim
    · exact disjoint_basics
    · exact disjoint_basics.symm
    · exact (hst rfl).elim
  have hsub : F.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp (h F ho hd)
  have he : A = B := hsub (by simp [F]) (by simp [F])
  have ha : p 0 ∈ A := Or.inl rfl
  have hb : p 0 ∈ B := he ▸ ha
  exact Set.disjoint_left.mp disjoint_basics ha hb

theorem not_claim : ¬ claim := by
  intro h
  exact not_bound_one ((h PUnit U local_U 1).mp bound_one)

end D8Reed

/-- The literal finite cellularity convention fails already for a one-point input. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291809.main) := by
  exact D8Reed.not_claim
