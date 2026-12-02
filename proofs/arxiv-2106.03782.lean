import OMAStatements.S_arxiv_2106_03782
import Mathlib.Data.Fintype.Powerset

namespace OMA.ArtinCoreCounterexample

open OMA.S_arxiv_2106_03782

local instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (W : Finset V) : Decidable (WitnessesLink G v W) := by
  unfold WitnessesLink
  infer_instance

local instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Decidable (Weak G v) := by
  unfold Weak
  infer_instance

local instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Decidable (Redundant G v) := by
  unfold Redundant
  infer_instance

local instance {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (NoRedundant G (S : Set V)) := by
  unfold NoRedundant SimpleGraph.induce
  infer_instance

private def FinsetCore {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  NoRedundant G (S : Set V) ∧
    ∀ T : Finset V, S ⊆ T → NoRedundant G (T : Set V) → T ⊆ S

local instance {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (FinsetCore G S) := by
  unfold FinsetCore
  infer_instance

private theorem isCore_of_finsetCore {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Finset V} (h : FinsetCore G S) : IsCore G (S : Set V) := by
  refine ⟨h.1, ?_⟩
  intro T hST hT
  let hfinite : T.Finite := Set.toFinite T
  have heq : (hfinite.toFinset : Set V) = T := hfinite.coe_toFinset
  have hST' : S ⊆ hfinite.toFinset := by
    change (S : Set V) ⊆ (hfinite.toFinset : Set V)
    rwa [heq]
  have hT' : NoRedundant G (hfinite.toFinset : Set V) := by rwa [heq]
  have hsub := h.2 hfinite.toFinset hST' hT'
  change (hfinite.toFinset : Set V) ⊆ (S : Set V) at hsub
  rwa [heq] at hsub

private def singleEdge : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun u v => u = 0 ∧ v = 1)

local instance : DecidableRel singleEdge.Adj := by
  unfold singleEdge
  infer_instance

private def pair : Finset (Fin 4) := {2, 3}
private def triple : Finset (Fin 4) := {0, 1, 3}

private theorem pair_isCore : IsCore singleEdge (pair : Set (Fin 4)) :=
  isCore_of_finsetCore (show FinsetCore singleEdge pair from by decide)

private theorem triple_isCore : IsCore singleEdge (triple : Set (Fin 4)) :=
  isCore_of_finsetCore (show FinsetCore singleEdge triple from by decide)

private theorem witnesses_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} {S : Finset V} (h : WitnessesLink G v S) :
    WitnessesLink H (e v) (S.map e.toEquiv.toEmbedding) := by
  intro u
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective u
  have hAdj (x y : V) : H.Adj (e.toEquiv x) (e.toEquiv y) ↔ G.Adj x y := e.map_rel_iff
  change (∀ w ∈ S.map e.toEquiv.toEmbedding, e.toEquiv a = w ∨ H.Adj w (e.toEquiv a)) ↔
    H.Adj (e.toEquiv v) (e.toEquiv a)
  simpa only [Finset.forall_mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq,
    hAdj] using h a

private theorem redundant_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (h : Redundant G v) : Redundant H (e v) := by
  obtain ⟨⟨S, hS, hSw⟩, T, hT, hTw⟩ := h
  refine ⟨⟨S.map e.toEquiv.toEmbedding, ?_, witnesses_map e hSw⟩,
    T.map e.toEquiv.toEmbedding, ?_, witnesses_map e hTw⟩
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    exact fun hAdj => hS a ha (e.map_rel_iff.mp hAdj)
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
    exact fun heq => hT a ha (e.toEquiv.injective heq)

private theorem univ_isCore {V : Type} {G : SimpleGraph V} (h : ∀ v, ¬ Redundant G v) :
    IsCore G Set.univ := by
  refine ⟨?_, fun _ _ _ => Set.subset_univ _⟩
  intro v hv
  let e := G.induceUnivIso
  exact h (e v) (redundant_map e hv)

private theorem core_eq_univ {V : Type} {G : SimpleGraph V} {S : Set V}
    (h : ∀ v, ¬ Redundant G v) (hS : IsCore G S) : S = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) (hS.2 _ (Set.subset_univ _) (univ_isCore h).1)

private theorem refutation : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) := by
  intro h
  let G₀ := singleEdge.induce (pair : Set (Fin 4))
  let G₁ := singleEdge.induce (triple : Set (Fin 4))
  have h₀ : ∀ v, ¬ Redundant G₀ v := pair_isCore.1
  have h₁ : ∀ v, ¬ Redundant G₁ v := triple_isCore.1
  have he₀ := (h _ _ singleEdge G₀).2
    ⟨_, Set.univ, pair_isCore, univ_isCore h₀, ⟨G₀.induceUnivIso.symm⟩⟩
  have he₁ := (h _ _ singleEdge G₁).2
    ⟨_, Set.univ, triple_isCore, univ_isCore h₁, ⟨G₁.induceUnivIso.symm⟩⟩
  unfold FirstOrder.Language.ElementarilyEquivalent at he₀ he₁
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := (h _ _ G₀ G₁).1 (he₀.symm.trans he₁)
  have hAu := core_eq_univ h₀ hA
  have hBu := core_eq_univ h₁ hB
  subst A
  subst B
  let e' := G₀.induceUnivIso.symm.trans (e.trans G₁.induceUnivIso)
  have hcard : Fintype.card (↥pair) = Fintype.card (↥triple) := Fintype.card_congr e'.toEquiv
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact (by decide : pair.card ≠ triple.card) hcard

end OMA.ArtinCoreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) :=
  OMA.ArtinCoreCounterexample.refutation
