import OMAReductions.R_arxiv_2208_08809_R2
import Mathlib

/-!
# Cographic witnesses for the recursive deficit criterion

This reduces the choice of split edges in #399563. In particular, the
case of a cut made strict with one extra vector can be handled without any vertex ordering. H3 is open.

For a set A of allowed edges, we charge D the dimension lost by removing
D from A. Subtract this charge from the number of signs in D. H1 lifts
expansion in this rank to a single independent witness set, preserving
all the recursive inequalities. We can then use the remaining edges to
route the parity by binary linear algebra.

H2 allows adjoining one auxiliary positive vector to a signed cut
with feasible parity to obtain strict positivity. For an ordinary unique maximum cut with an even shore the signed
condition follows by flipping any set of vertices. H3 addresses graphs
without such a cut.

Credit to u3 for the weighted sign method, w1 for parity reservations,
and xg14 for the recursive test and its maximal deficit argument.
-/
namespace OMA.R_arxiv_2208_08809_R2_H2_R1

open Finset Classical Module

/-- Independent witnesses for a recursively bounded rank deficit. -/
def H1 : Prop :=
  ∀ (I J V : Type) [DecidableEq J] [Fintype V]
    (v : J → V → ZMod 2) (A : Finset J)
    (R : Finset I) (L : I → Finset J) (d : I → ℤ),
    let sp := fun S : Finset J => Submodule.span (ZMod 2) (v '' (S : Set J))
    let r := fun D : Finset J => (D.card : ℤ) + finrank (ZMod 2) (sp (A \ D)) -
      finrank (ZMod 2) (sp A)
    (∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S,
        (∑ i ∈ S, d i) - r (S.biUnion L) ≤ (∑ i ∈ T, d i) - r (T.biUnion L) + 1) →
    ∃ W ⊆ R.biUnion L, sp (A \ W) = sp A ∧
      ∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S,
        (∑ i ∈ S, d i) - ((W ∩ S.biUnion L).card : ℤ) ≤
        (∑ i ∈ T, d i) - ((W ∩ T.biUnion L).card : ℤ) + 1

/-- One unit of slack, including unique maximum cuts with feasible parity. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let inc := fun u => (univ.filter fun w => G.Adj u w).image (fun w => s(u,w))
    let v := fun e u => if e ∈ inc u then (1 : ZMod 2) else 0
    let sp := fun S : Finset (Sym2 (Fin n)) => Submodule.span (ZMod 2) (v '' (S : Set _))
    let rows := fun p : Fin n → ZMod 2 =>
      univ.filter fun (u,w) => u < w ∧ G.Adj u w ∧ p u = p w
    let strict := ∃ (p : Fin n → ZMod 2) (H : Finset (Sym2 (Fin n))),
      let I := (rows p).image (fun e => s(e.1,e.2))
      Disjoint H I ∧ p ∈ sp H ∧
      ∃ w : Fin n → ZMod 2,
        let a := fun e => Option.elim e w v
        let X := insert none (H.image some)
        let Y := I.image some
        ∀ f : Dual (ZMod 2) (Fin n → ZMod 2), (∃ e ∈ X ∪ Y, f (a e) ≠ 0) →
          (Y.filter (fun e => f (a e) ≠ 0)).card < (X.filter (fun e => f (a e) ≠ 0)).card
    let cost := fun (A : Finset (Sym2 (Fin n))) (e : Fin n × Fin n) =>
      if s(e.1,e.2) ∈ A ∧ (inc e.1).card ≠ (inc e.2).card then 3 else (2 : ℤ)
    let L := fun e : Fin n × Fin n => (inc e.1 ∪ inc e.2).filter fun f =>
      f ≠ s(e.1,e.2) ∨ (inc e.1).card ≠ (inc e.2).card
    strict →
    ∃ (p : Fin n → ZMod 2) (A : Finset (Sym2 (Fin n))), p ∈ sp A ∧
      let r := fun D : Finset (Sym2 (Fin n)) =>
        (D.card : ℤ) + finrank (ZMod 2) (sp (A \ D)) - finrank (ZMod 2) (sp A)
      let δ := fun S : Finset (Fin n × Fin n) => (∑ e ∈ S, cost A e) - r (S.biUnion L)
      ∀ S ⊆ rows p, S.Nonempty → ∃ T ⊂ S, δ S ≤ δ T + 1

/-- The remaining cut existence question. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) →
    let inc := fun u => (univ.filter fun w => G.Adj u w).image (fun w => s(u,w))
    let v := fun e u => if e ∈ inc u then (1 : ZMod 2) else 0
    let sp := fun S : Finset (Sym2 (Fin n)) => Submodule.span (ZMod 2) (v '' (S : Set _))
    let rows := fun p : Fin n → ZMod 2 =>
      univ.filter fun (u,w) => u < w ∧ G.Adj u w ∧ p u = p w
    let strict := ∃ (p : Fin n → ZMod 2) (H : Finset (Sym2 (Fin n))),
      let I := (rows p).image (fun e => s(e.1,e.2))
      Disjoint H I ∧ p ∈ sp H ∧
      ∃ w : Fin n → ZMod 2,
        let a := fun e => Option.elim e w v
        let X := insert none (H.image some)
        let Y := I.image some
        ∀ f : Dual (ZMod 2) (Fin n → ZMod 2), (∃ e ∈ X ∪ Y, f (a e) ≠ 0) →
          (Y.filter (fun e => f (a e) ≠ 0)).card < (X.filter (fun e => f (a e) ≠ 0)).card
    let cost := fun (A : Finset (Sym2 (Fin n))) (e : Fin n × Fin n) =>
      if s(e.1,e.2) ∈ A ∧ (inc e.1).card ≠ (inc e.2).card then 3 else (2 : ℤ)
    let L := fun e : Fin n × Fin n => (inc e.1 ∪ inc e.2).filter fun f =>
      f ≠ s(e.1,e.2) ∨ (inc e.1).card ≠ (inc e.2).card
    ¬ strict →
    ∃ (p : Fin n → ZMod 2) (A : Finset (Sym2 (Fin n))), p ∈ sp A ∧
      let r := fun D : Finset (Sym2 (Fin n)) =>
        (D.card : ℤ) + finrank (ZMod 2) (sp (A \ D)) - finrank (ZMod 2) (sp A)
      let δ := fun S : Finset (Fin n × Fin n) => (∑ e ∈ S, cost A e) - r (S.biUnion L)
      ∀ S ⊆ rows p, S.Nonempty → ∃ T ⊂ S, δ S ≤ δ T + 1

section
variable {I J V : Type} [DecidableEq J]
private lemma neigh_mono (L : I → Finset J) {S T : Finset I} (h : S ⊆ T) :
    S.biUnion L ⊆ T.biUnion L := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,h hi,hj⟩


/-- Enlarging supports by the same set of columns in every row, or
decreasing costs, preserves the recursive condition. -/
lemma enlarge {R : Finset I} (L : I → Finset J) (W Z : Finset J)
    (hw : W ⊆ Z) (d d' : I → ℤ) (hle : ∀ i, d' i ≤ d i)
    (hd : ∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S,
        (∑ i ∈ S, d i) - ((W ∩ S.biUnion L).card : ℤ) ≤
        (∑ i ∈ T, d i) - ((W ∩ T.biUnion L).card : ℤ) + 1) :
    ∀ S ⊆ R, S.Nonempty → ∃ T ⊂ S,
        (∑ i ∈ S, d' i) - ((Z ∩ S.biUnion L).card : ℤ) ≤
        (∑ i ∈ T, d' i) - ((Z ∩ T.biUnion L).card : ℤ) + 1 := by
  intro S hs hne
  obtain ⟨T,ht,good⟩ := hd S hs hne
  refine ⟨T,ht,?_⟩
  have hsum := sum_le_sum (s := S \ T) (fun i _ => hle i)
  have hsum1 := sum_sdiff (f := d) ht.le
  have hsum2 := sum_sdiff (f := d') ht.le
  have h1 := card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl W) (neigh_mono L ht.le))
  have h2 := card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl Z) (neigh_mono L ht.le))
  have h3 := card_le_card (show (W ∩ S.biUnion L) \ (W ∩ T.biUnion L) ⊆
      (Z ∩ S.biUnion L) \ (Z ∩ T.biUnion L) by
    intro j hj
    simp only [mem_sdiff,mem_inter] at hj ⊢
    grind)
  omega

lemma parity_in_span (v : J → V → ZMod 2) (A : Finset J) (p : V → ZMod 2)
    (hp : p ∈ Submodule.span (ZMod 2) (v '' (A : Set J))) : ∃ M ⊆ A, ∑ e ∈ M, v e = p := by
  induction A using Finset.induction_on generalizing p with
  | empty =>
    rw [Finset.coe_empty,Set.image_empty,Submodule.span_empty,Submodule.mem_bot] at hp
    exact ⟨∅,empty_subset _,by simp [hp]⟩
  | @insert e A he ih =>
    rw [coe_insert,Set.image_insert_eq,Submodule.mem_span_insert] at hp
    obtain ⟨a,z,hz,rfl⟩ := hp
    obtain ⟨M,hm,hval⟩ := ih z hz
    have cases2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases cases2 a with rfl|rfl
    · exact ⟨M,hm.trans (subset_insert ..),by simp [hval]⟩
    · refine ⟨insert e M,insert_subset_insert _ hm,?_⟩
      rw [sum_insert (fun he' => he (hm he')), one_smul, hval]

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2208_08809_R2.H2 := by
  intro h1 h2 h3 n G hg hk
  let inc := fun u => (univ.filter fun w => G.Adj u w).image (fun w => s(u,w))
  let v := fun e u => if e ∈ inc u then (1 : ZMod 2) else 0
  let sp := fun S : Finset (Sym2 (Fin n)) => Submodule.span (ZMod 2) (v '' (S : Set _))
  let rows := fun p : Fin n → ZMod 2 =>
    univ.filter fun (u,w) => u < w ∧ G.Adj u w ∧ p u = p w
  let strict := ∃ (p : Fin n → ZMod 2) (H : Finset (Sym2 (Fin n))),
    let I := (rows p).image (fun e => s(e.1,e.2))
    Disjoint H I ∧ p ∈ sp H ∧
    ∃ w : Fin n → ZMod 2,
      let a := fun e => Option.elim e w v
      let X := insert none (H.image some)
      let Y := I.image some
      ∀ f : Dual (ZMod 2) (Fin n → ZMod 2), (∃ e ∈ X ∪ Y, f (a e) ≠ 0) →
        (Y.filter (fun e => f (a e) ≠ 0)).card < (X.filter (fun e => f (a e) ≠ 0)).card
  let cost := fun (A : Finset (Sym2 (Fin n))) (e : Fin n × Fin n) =>
    if s(e.1,e.2) ∈ A ∧ (inc e.1).card ≠ (inc e.2).card then 3 else (2 : ℤ)
  let L := fun e : Fin n × Fin n => (inc e.1 ∪ inc e.2).filter fun f =>
    f ≠ s(e.1,e.2) ∨ (inc e.1).card ≠ (inc e.2).card
  have hc :
    ∃ (p : Fin n → ZMod 2) (A : Finset (Sym2 (Fin n))), p ∈ sp A ∧
      let r := fun D : Finset (Sym2 (Fin n)) =>
        (D.card : ℤ) + finrank (ZMod 2) (sp (A \ D)) - finrank (ZMod 2) (sp A)
      let δ := fun S : Finset (Fin n × Fin n) => (∑ e ∈ S, cost A e) - r (S.biUnion L)
      ∀ S ⊆ rows p, S.Nonempty → ∃ T ⊂ S, δ S ≤ δ T + 1 := by
    by_cases hs : strict
    · exact h2 n G hs
    · exact h3 n G hg hk hs
  obtain ⟨p,A,hp,hd⟩ := hc
  obtain ⟨W,_,hw,hflag⟩ := h1 _ _ _ v A (rows p) L (cost A) hd
  have hp' : p ∈ sp (A \ W) := by rw [show sp (A \ W) = sp A from hw]; exact hp
  obtain ⟨M,hm',hs⟩ := parity_in_span v (A \ W) p hp'
  have hm : M ⊆ A := hm'.trans sdiff_subset
  have hdj : Disjoint M W := disjoint_left.mpr fun e he => (mem_sdiff.mp (hm' he)).2
  have hr : rows p = univ.filter fun (u,w) => u < w ∧ G.Adj u w ∧
      (inc u ∩ M).card % 2 = (inc w ∩ M).card % 2 := by
    have hv (u) : (p u).val = (inc u ∩ M).card % 2 := by
      have he : M.filter (fun e => e ∈ inc u) = inc u ∩ M := by ext; simp; tauto
      rw [← hs, Finset.sum_apply]
      simp only [v, ← sum_filter, he, sum_const, nsmul_one, ZMod.val_natCast]
    ext ⟨u,w⟩
    simp only [rows,mem_filter,← hv]
    have hij : Function.Injective (ZMod.val : ZMod 2 → ℕ) :=
      fun a b hab => by simpa using congrArg (fun x : ℕ => (x : ZMod 2)) hab
    rw [hij.eq_iff]
  have hw' : W ⊆ univ \ M := fun e he => mem_sdiff.mpr
    ⟨mem_univ _,disjoint_right.mp hdj he⟩
  have hle (e) : cost M e ≤ cost A e := by
    unfold cost
    split_ifs <;> grind
  have ht := enlarge L W _ hw' _ _ hle hflag
  rw [hr] at ht
  refine ⟨M,?_⟩
  dsimp only
  intro S hS hn
  obtain ⟨T,hT,good⟩ := ht S hS hn
  refine ⟨T,hT,?_⟩
  have he (U : Finset (Fin n × Fin n)) :
      (univ \ M) ∩ U.biUnion L = U.biUnion (fun e =>
        ((inc e.1 \ M) ∪ (inc e.2 \ M)).filter fun f =>
         f ≠ s(e.1,e.2) ∨ (inc e.1).card ≠ (inc e.2).card) := by
    ext j
    simp only [mem_inter,mem_sdiff,mem_univ,true_and,mem_biUnion,L,mem_filter,mem_union]
    by_cases hj : j ∈ M <;> simp [hj]
  rw [he,he] at good
  exact good

end OMA.R_arxiv_2208_08809_R2_H2_R1
