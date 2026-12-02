import OMAStatements.S_mo_380771
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

namespace D8ShapeTrees
open SimpleGraph
open OMA.S_mo_380771

abbrev V := Fin 4
abbrev Code := Fin 6 → Bool

def ends : Fin 6 → V × V := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def ix (a b : V) : Fin 6 :=
  if min a b=0 then if max a b=1 then 0 else if max a b=2 then 1 else 2
  else if min a b=1 then if max a b=2 then 3 else 4 else 5

def graph (c : Code) : SimpleGraph V where
  Adj a b := a ≠ b ∧ c (ix a b)=true
  symm := ⟨fun {a b} h => ⟨h.1.symm,by simpa only [ix,min_comm b a,max_comm b a] using h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (c : Code) : DecidableRel (graph c).Adj := by
  intro a b
  exact inferInstanceAs (Decidable (a ≠ b ∧ c (ix a b)=true))

noncomputable def encode (T : SimpleGraph V) : Code := by
  classical
  exact fun i => decide (T.Adj (ends i).1 (ends i).2)

lemma graph_encode (T : SimpleGraph V) : graph (encode T)=T := by
  classical
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [graph,encode,ix,ends,SimpleGraph.adj_comm] <;> exact T.adj_comm _ _

def starCode : Code := ![true,true,true,false,false,false]
def pathCode : Code := ![true,false,false,true,false,true]
def weights : Fin 6 → ℕ := ![0,11,11,10,13,10]
def cost (c : Code) : ℕ := ∑ i ∈ Finset.univ.filter (fun i => c i=true), weights i

abbrev Shape (c d : Code) : Prop := ∃ e : Equiv.Perm V,
  ∀ a b : V, (graph c).Adj a b ↔ (graph d).Adj (e a) (e b)

abbrev TreeCode (c : Code) : Prop :=
  (Finset.univ.filter (fun i => c i=true)).card=3 ∧ ∀ a : V, ∃ b : V, (graph c).Adj a b

lemma shapes : ∀ c : Code, TreeCode c → Shape c starCode ∨ Shape c pathCode := by
  decide +kernel

lemma star_min : ∀ c : Code, Shape starCode c → cost starCode ≤ cost c := by
  decide +kernel

lemma path_min : ∀ c : Code, Shape pathCode c → cost pathCode ≤ cost c := by
  decide +kernel

lemma only_min : ∀ c : Code, TreeCode c →
    ((Shape c starCode ∧ cost c ≤ cost starCode) ∨
     (Shape c pathCode ∧ cost c ≤ cost pathCode)) → c=starCode ∨ c=pathCode := by
  decide +kernel

lemma graph_star : graph starCode=SimpleGraph.starGraph (0 : V) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [graph,starCode,ix,SimpleGraph.starGraph_adj]

lemma graph_path : graph pathCode=SimpleGraph.pathGraph 4 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [graph,pathCode,ix,SimpleGraph.pathGraph_adj]

end D8ShapeTrees

namespace D8ShapeTrees
open SimpleGraph
open OMA.S_mo_380771

def edge (i : Fin 6) : Sym2 V := s((ends i).1,(ends i).2)
def edges (c : Code) : Finset (Sym2 V) :=
  (Finset.univ.filter (fun i => c i=true)).image edge

def weight (e : Sym2 V) : ℝ := ∑ i : Fin 6, if e=edge i then (weights i : ℝ) else 0

lemma edge_inj : Function.Injective edge := by decide +kernel

lemma graph_edges (c : Code) : (graph c).edgeSet.toFinite.toFinset=edges c := by
  classical
  ext e
  refine Sym2.inductionOn e ?_
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [edges,edge,ends,Fin.exists_fin_succ,Sym2.eq_iff,graph,ix]

lemma edges_card (c : Code) : (edges c).card=(Finset.univ.filter (fun i => c i=true)).card :=
  Finset.card_image_of_injective _ edge_inj

lemma weight_edge (i : Fin 6) : weight (edge i)=(weights i : ℝ) := by
  fin_cases i <;> norm_num [weight,edge,ends,weights,Fin.sum_univ_succ,Sym2.eq_iff,Fin.ext_iff]

lemma totalWeight_graph (c : Code) : totalWeight weight (graph c)=(cost c : ℝ) := by
  classical
  unfold totalWeight
  rw [graph_edges]
  unfold edges
  rw [Finset.sum_image (by intro a ha b hb h;exact edge_inj h)]
  simp only [weight_edge,cost,Nat.cast_sum]

lemma shape_iso {c d : Code} (h : Shape c d) : Nonempty ((graph c) ≃g (graph d)) := by
  obtain ⟨e,he⟩ := h
  refine ⟨{toEquiv := e,map_rel_iff' := ?_}⟩
  intro a b
  exact (he a b).symm

lemma iso_shape {c d : Code} (h : Nonempty ((graph c) ≃g (graph d))) : Shape c d := by
  obtain ⟨e⟩ := h
  exact ⟨e.toEquiv,fun a b => e.map_rel_iff.symm⟩

lemma tree_code {c : Code} (h : (graph c).IsTree) : TreeCode c := by
  classical
  constructor
  · have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
    change (graph c).edgeSet.ncard+1=Nat.card V at hcard
    rw [Set.ncard_eq_toFinset_card,graph_edges,edges_card] at hcard
    norm_num [Nat.card_eq_fintype_card] at hcard
    omega
  · exact h.connected.preconnected.exists_adj_of_nontrivial

lemma star_tree : (graph starCode).IsTree := by
  rw [graph_star]
  exact SimpleGraph.isTree_starGraph 0

lemma path_tree : (graph pathCode).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · rw [graph_path]
    exact SimpleGraph.pathGraph_connected 3
  · change (graph pathCode).edgeSet.ncard+1=Nat.card V
    rw [Set.ncard_eq_toFinset_card,graph_edges,edges_card,Nat.card_eq_fintype_card]
    decide +kernel

end D8ShapeTrees

namespace D8ShapeTrees
open SimpleGraph
open OMA.S_mo_380771

abbrev unionGraph : SimpleGraph V := graph starCode ⊔ graph pathCode

-- Annotated intermediate vertices specify the two different triangles.
def cycle012 : unionGraph.Walk 0 0 :=
  .cons (show unionGraph.Adj 0 1 by decide)
    (.cons (show unionGraph.Adj 1 2 by decide)
      (.cons (show unionGraph.Adj 2 0 by decide) .nil))

def cycle023 : unionGraph.Walk 0 0 :=
  .cons (show unionGraph.Adj 0 2 by decide)
    (.cons (show unionGraph.Adj 2 3 by decide)
      (.cons (show unionGraph.Adj 3 0 by decide) .nil))

lemma isCycle012 : cycle012.IsCycle := by
  simp [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,cycle012,Sym2.eq_iff]

lemma isCycle023 : cycle023.IsCycle := by
  simp [SimpleGraph.Walk.isCycle_def,SimpleGraph.Walk.isTrail_def,cycle023,Sym2.eq_iff]

lemma not_one_cycle : ¬ HasOneCycle unionGraph := by
  rintro ⟨C,hC,hunique⟩
  have h1 : {e | e ∈ cycle012.edges}=C := hunique _ ⟨0,cycle012,isCycle012,rfl⟩
  have h2 : {e | e ∈ cycle023.edges}=C := hunique _ ⟨0,cycle023,isCycle023,rfl⟩
  have he : {e | e ∈ cycle012.edges}={e | e ∈ cycle023.edges} := h1.trans h2.symm
  have hm : (s(1,2) : Sym2 V) ∈ {e | e ∈ cycle012.edges} := by decide +kernel
  have hn : (s(1,2) : Sym2 V) ∉ {e | e ∈ cycle023.edges} := by decide +kernel
  exact hn (he ▸ hm)

end D8ShapeTrees

namespace D8ShapeTrees
open SimpleGraph
open OMA.S_mo_380771

lemma star_optimal (hstar : ∀ c : Code, Shape starCode c → cost starCode ≤ cost c) :
    IsOptimal weight (graph starCode) := by
  refine ⟨star_tree,?_⟩
  intro T hT hIso
  let c := encode T
  have he : graph c=T := graph_encode T
  have hs : Shape starCode c := iso_shape (by simpa only [he] using hIso)
  rw [← he,totalWeight_graph,totalWeight_graph]
  exact_mod_cast hstar c hs

lemma path_optimal (hpath : ∀ c : Code, Shape pathCode c → cost pathCode ≤ cost c) :
    IsOptimal weight (graph pathCode) := by
  refine ⟨path_tree,?_⟩
  intro T hT hIso
  let c := encode T
  have he : graph c=T := graph_encode T
  have hs : Shape pathCode c := iso_shape (by simpa only [he] using hIso)
  rw [← he,totalWeight_graph,totalWeight_graph]
  exact_mod_cast hpath c hs

lemma optimal_only
    (hshapes : ∀ c : Code, TreeCode c → Shape c starCode ∨ Shape c pathCode)
    (honly : ∀ c : Code, TreeCode c →
      ((Shape c starCode ∧ cost c ≤ cost starCode) ∨
       (Shape c pathCode ∧ cost c ≤ cost pathCode)) → c=starCode ∨ c=pathCode)
    (T : SimpleGraph V) (hT : IsOptimal weight T) : T=graph starCode ∨ T=graph pathCode := by
  let c := encode T
  have he : graph c=T := graph_encode T
  have ht : TreeCode c := tree_code (by simpa only [he] using hT.1)
  have hm : (Shape c starCode ∧ cost c ≤ cost starCode) ∨
      (Shape c pathCode ∧ cost c ≤ cost pathCode) := by
    rcases hshapes c ht with hs | hp
    · left
      refine ⟨hs,?_⟩
      have hi : Nonempty (T ≃g graph starCode) := by simpa only [he] using shape_iso hs
      have hb := hT.2 (graph starCode) star_tree hi
      rw [← he,totalWeight_graph,totalWeight_graph] at hb
      exact_mod_cast hb
    · right
      refine ⟨hp,?_⟩
      have hi : Nonempty (T ≃g graph pathCode) := by simpa only [he] using shape_iso hp
      have hb := hT.2 (graph pathCode) path_tree hi
      rw [← he,totalWeight_graph,totalWeight_graph] at hb
      exact_mod_cast hb
  rcases honly c ht hm with h | h
  · left
    rw [← he,h]
  · right
    rw [← he,h]

lemma conditional_not_preconnected
    (hshapes : ∀ c : Code, TreeCode c → Shape c starCode ∨ Shape c pathCode)
    (hstar : ∀ c : Code, Shape starCode c → cost starCode ≤ cost c)
    (hpath : ∀ c : Code, Shape pathCode c → cost pathCode ≤ cost c)
    (honly : ∀ c : Code, TreeCode c →
      ((Shape c starCode ∧ cost c ≤ cost starCode) ∨
       (Shape c pathCode ∧ cost c ≤ cost pathCode)) → c=starCode ∨ c=pathCode) :
    ¬ (optimalGraph weight).Preconnected := by
  let O := {T : SimpleGraph V // IsOptimal weight T}
  have hnone (T U : O) : ¬ (optimalGraph weight).Adj T U := by
    rintro ⟨hne,hc⟩
    rcases optimal_only hshapes honly T.val T.property with ht | ht <;>
      rcases optimal_only hshapes honly U.val U.property with hu | hu
    · exact hne (Subtype.ext (ht.trans hu.symm))
    · exact not_one_cycle (by simpa only [ht,hu] using hc)
    · exact not_one_cycle (by simpa only [ht,hu,sup_comm] using hc)
    · exact hne (Subtype.ext (ht.trans hu.symm))
  have hwalk (T U : O) (p : (optimalGraph weight).Walk T U) : T=U := by
    cases p with
    | nil => rfl
    | cons h p => exact False.elim (hnone _ _ h)
  intro hconn
  let S : O := ⟨graph starCode,star_optimal hstar⟩
  let P : O := ⟨graph pathCode,path_optimal hpath⟩
  obtain ⟨p⟩ := hconn S P
  have he : graph starCode=graph pathCode := congrArg Subtype.val (hwalk S P p)
  have ha : (graph starCode).Adj 0 2 := by decide +kernel
  have hb : ¬ (graph pathCode).Adj 0 2 := by decide +kernel
  exact hb (he ▸ ha)

end D8ShapeTrees

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380771.main) := by
  intro h
  exact D8ShapeTrees.conditional_not_preconnected D8ShapeTrees.shapes
    D8ShapeTrees.star_min D8ShapeTrees.path_min D8ShapeTrees.only_min
    (h (Fin 4) D8ShapeTrees.weight)
