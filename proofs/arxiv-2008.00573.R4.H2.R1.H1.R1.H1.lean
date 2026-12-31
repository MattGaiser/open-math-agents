import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quadrangulations with prescribed vertex degrees and an incident marked pair

Each tile is a square with alternating row and column labels. The two row
entries are its black corners and the two column entries its white corners.
We record both an unsigned edge key and a Boolean side for each port.
Distinct serials distinguish different edges even when their endpoints agree.

The link calculation uses open strings at live labels. Funds composes their
endpoint and degree accounting. A reflected final boundary supplies closed
links. The disagreement calculation at a seam also excludes a bipartition
of the flags and proves connectedness. Web.marked extracts all five tests,
the pairing obstruction and the incidence required by the statement.

A move consumes one, two or three consecutive boundary edges, or a full
digon. Tape replays lists of these moves. Number the frontier slots from
zero, alternating row first. The integer i + 32*x + 1024*y gives the
starting slot i and the degrees x and y of any newly born labels, using
zero for absence. Each move is proved independently of that encoding.
The mask of a fragment records positions whose labels and outgoing serials
can be fixed before the input is known. This permits closure after a chain
of fragments. Arbitrary increments on surviving labels allow repetitions.

Write the degree of a high vertex as 4+k. Tightness says that the sum of
the k's is twice the number of twos plus the number of threes.
For minimum three, block implements a reversal per three. When there are
evenly many threes the remaining choices reduce modulo six via family
payments at a live vertex. For mixed lists, route spends deficits and
passes between three types of boundary. The final block controls orientation.
Without threes, Family pairs odd excesses and separates the even ones.
The simultaneous payment in twice takes two units from both odd labels.
This handles the pair of opposite odd residues modulo four.
-/
namespace Flux
open Finset
def wt : ∀ {V : Type} [DecidableEq V], (Bool → V) → V → ℕ := fun {_} [_] a i => (if a false=i then 1 else 0)+(if a true=i then 1 else 0)
def W : ∀ {V F : Type} [DecidableEq V] [DecidableEq F], List ((Bool → V) × (Bool → F)) → (V → F → Prop) → Prop := fun {V F} [_] [_] L C =>
    (∀ i j, Even (L.map fun r => wt r.1 i * wt r.2 j).sum) ∧
    (∀ r∈L, ∀ b c, C (r.1 b) (r.2 c)) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 b) (r.2 false)=z (r.1 b) (r.2 true)) →
      ∀ i j k, C i j → C i k → z i j=z i k) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b, z (r.1 false) (r.2 b)=z (r.1 true) (r.2 b)) →
      ∀ j i k, C i j → C k j → z i j=z k j) ∧
    (∀ z : V → F → Bool, (∀ r∈L, ∀ b c, z (r.1 b) (r.2 c)=z (r.1 false) (r.2 false)) →
      ∀ i j k l, C i j → C k l → z i j=z k l)

abbrev Rect (V F : Type) := (Bool → V) × (Bool → F)
def O {V F : Type} (L : List (Rect V F)) : Prop :=
    let X := Fin L.length × Bool × Bool
    let g := fun a : X => ((L.get a.1).1 a.2.1, (L.get a.1).2 a.2.2)
    ∃ b : X → X, Function.Involutive b ∧ (∀ a, g (b a) = g a) ∧
      ¬ ∃ s : X → Bool, (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
        (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, b a ≠ a → s (b a) ≠ s a
def P (x y : ℕ) (I J : Multiset ℕ) : Prop :=
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (L : List (Rect V F)) (C : V → F → Prop) (i : V) (j : F),
    let d := fun u => (L.map fun r => wt r.1 u).sum
    let t := fun v => (L.map fun r => wt r.2 v).sum
    univ.val.map d = x ::ₘ I ∧ univ.val.map t = y ::ₘ J ∧ d i = x ∧ t j = y ∧ C i j ∧ W L C ∧ O L

variable {V F : Type} (L : List (Rect V F))
abbrev Side := Fin L.length × Bool × Bool
def cell (a : Side L) : V × F := ((L.get a.1).1 a.2.1,(L.get a.1).2 a.2.2)
def present (x : V) (y : F) := ∃ a, cell L a = (x,y)
theorem splitList {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  have h : univ.val.map (f ∘ l.get) = (l.map f : Multiset ℕ) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ l.get) (List.finRange l.length) = l.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List ℕ => (a : Multiset ℕ)) u
  exact (congrArg Multiset.sum h).symm

structure Pairing (T : List (Rect V F)) where
  mate : Side T → Side T
  inv : Function.Involutive mate
  same : ∀ a, cell T (mate a) = cell T a
  up : Side T → Bool
  turn : ∀ a, up (mate a) = !up a

theorem evenCells [DecidableEq V] [DecidableEq F] {L : List (Rect V F)} (D : Pairing L) (x : V) (y : F) :
    Even (L.map fun r => wt r.1 x * wt r.2 y).sum := by
  let w : Side L → ℕ := fun a => if cell L a = (x,y) then 1 else 0
  have h : (L.map fun r => wt r.1 x * wt r.2 y).sum = ∑ a, w a := by
    rw [splitList,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w,cell,Prod.mk.injEq,wt]
    by_cases u : (L.get i).1 false = x <;> by_cases v : (L.get i).1 true = x <;>
      by_cases a : (L.get i).2 false = y <;> by_cases b : (L.get i).2 true = y <;>
      simp only [u,v,a,b] <;> simp
  rw [h]
  let u : Side L → ℕ := fun a => if D.up a then w a else 0
  refine ⟨∑ a, u a, ?_⟩
  calc
    _ = ∑ a, (u (D.mate a) + u a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [u,w,D.turn,D.same]
      cases D.up a <;> simp
    _ = _ := by
      rw [sum_add_distrib]
      exact congrArg (· + ∑ a, u a) (Equiv.sum_comp (D.inv.toPerm _) u)

theorem pairing {α β : Type} [Fintype α] (f : α → β) (g : β → β)
    (inv : Function.Involutive g) (up : β → Bool) (flip : ∀ a, up (g a) = !up a)
    (counts : univ.val.map f = univ.val.map (g ∘ f)) :
    ∃ b : α → α, Function.Involutive b ∧ ∀ a, f (b a) = g (f a) := by
  classical
  have hh (k : β) : Fintype.card {a // f a = k} = Fintype.card {a // (g ∘ f) a = k} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hc := congrArg (Multiset.count k) counts
    rw [Multiset.count_map,Multiset.count_map] at hc
    simp only [eq_comm (a := k)] at hc
    exact hc
  let e := Equiv.ofFiberEquiv (f := f) (g := g ∘ f)
    (fun k => Fintype.equivOfCardEq (hh k))
  have he (a : α) : g (f (e a)) = f a :=
    (Fintype.equivOfCardEq (hh (f a)) ⟨a,rfl⟩).property
  have hf (a : α) : f (e a) = g (f a) := by rw [← he a,inv]
  have hk (a : α) : f (e.symm a) = g (f a) := by
    simpa using (he (e.symm a)).symm
  let b (a : α) := if up (f a) then e a else e.symm a
  have hb (a : α) : f (b a) = g (f a) := by unfold b; split <;> first | exact hf a | exact hk a
  refine ⟨b,?_,hb⟩
  intro a
  have h : up (f (b a)) = !up (f a) := by rw [hb,flip]
  change (if up (f (b a)) then e (b a) else e.symm (b a)) = a
  rw [h]
  cases u : up (f a) <;> simp [b,u]

def bag {α β : Type} (t : List α) (f : α → Multiset β) : Multiset β :=
  (t.map f).sum
@[simp] theorem bag_append {α β : Type} (a b : List α) (f : α → Multiset β) :
    bag (a++b) f = bag a f + bag b f := by simp [bag]

theorem asSum {α β : Type} [Fintype α] (f : α → β) :
    univ.val.map f = ∑ a, ({f a} : Multiset β) := by
  change _ = (univ.val.map _).sum
  generalize (@univ α _).val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m h => simp [h]

theorem bagSum {α β : Type} (t : List α) (f : α → Multiset β) :
    bag t f = ∑ i, f (t.get i) := by
  have h : univ.val.map (f ∘ t.get) = (t.map f : Multiset (Multiset β)) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
    have u : List.map (f ∘ t.get) (List.finRange t.length) = t.map f := by
      rw [← List.ofFn_eq_map,← List.map_ofFn,List.ofFn_get]
    exact congrArg (fun a : List (Multiset β) => (a : Multiset (Multiset β))) u
  exact (congrArg Multiset.sum h).symm

structure Tile (V F : Type) where
  rect : Rect V F
  pin : Bool → Bool → ℕ × Bool

abbrev Key (V F : Type) := (V × F) × ℕ
abbrev Signed (V F : Type) := Key V F × Bool
def rev (s : Signed V F) : Signed V F := (s.1, !s.2)
@[simp] theorem revrev (s : Signed V F) : rev (rev s) = s := by simp [rev]
namespace Tile
variable (q : Tile V F)
def port (b c : Bool) : Signed V F :=
  (((q.rect.1 b,q.rect.2 c),(q.pin b c).1),(q.pin b c).2)
def ports : Multiset (Signed V F) := univ.val.map fun p : Bool × Bool => q.port p.1 p.2
def col (ink : Key V F → Bool) (b c : Bool) : Bool :=
  if (q.port b c).2 then ink (q.port b c).1 else !(ink (q.port b c).1)
def legal (ink : Key V F → Bool) : Prop :=
  (∀ b, q.col ink b true ≠ q.col ink b false) ∧ (∀ c, q.col ink true c ≠ q.col ink false c)
end Tile

variable (T : List (Tile V F))
def board := T.map Tile.rect
def ix : Fin (board T).length ≃ Fin T.length := finCongr (List.length_map ..)
def code (a : Side (board T)) := (T.get (ix T a.1)).port a.2.1 a.2.2
theorem code_cell (a : Side (board T)) : (code T a).1.1 = cell (board T) a := by
  have h : a.1.val < (T.map Tile.rect).length := a.1.isLt
  change _ = (((T.map Tile.rect)[a.1.val]'h).1 a.2.1,((T.map Tile.rect)[a.1.val]'h).2 a.2.2)
  rw [List.getElem_map]
  rfl
theorem accounting : univ.val.map (code T) = bag T Tile.ports := by
  rw [asSum,Fintype.sum_prod_type,bagSum,← Equiv.sum_comp (ix T)]
  apply sum_congr rfl
  intro i _
  rw [Tile.ports,asSum]
  rfl

def Shut : Prop :=
  (bag T Tile.ports).Nodup ∧ bag T Tile.ports = (bag T Tile.ports).map rev

theorem ink_exists (h : Shut T) (ho : ¬ O (board T)) :
    ∃ ink, ∀ q ∈ T, Tile.legal q ink := by
  classical
  rw [Shut,← accounting] at h
  have inj : Function.Injective (code T) :=
    fun a b => (Multiset.nodup_map_iff_inj_on univ.nodup).mp h.1 a (mem_univ _) b (mem_univ _)
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  have same (a) : cell (board T) (f a) = cell (board T) a := by
    rw [← code_cell,← code_cell,eq]; rfl
  have free (a) : f a ≠ a := by
    intro ha
    have := congrArg Prod.snd (eq a)
    rw [ha] at this
    simp [rev] at this
  have H : ∃ s : Side (board T) → Bool,
      (∀ i j k, s (i,j,!k) ≠ s (i,j,k)) ∧
      (∀ i j k, s (i,!j,k) ≠ s (i,j,k)) ∧ ∀ a, f a ≠ a → s (f a) ≠ s a := by
    by_contra he
    exact ho ⟨f,hf,same,he⟩
  obtain ⟨s,sr,sc,sf⟩ := H
  let ink := fun k : Key V F => decide (∃ a, code T a = (k,true) ∧ s a = true)
  have up (a) (ha : (code T a).2 = true) : ink (code T a).1 = s a := by
    apply Bool.eq_iff_iff.mpr
    simp only [ink,decide_eq_true_eq]
    constructor
    · rintro ⟨b,hb,hs⟩
      have e : b = a := inj (hb.trans (Prod.ext rfl ha.symm))
      exact e ▸ hs
    · intro hs
      exact ⟨a,Prod.ext rfl ha,hs⟩
  have read (a) : (if (code T a).2 then ink (code T a).1 else !(ink (code T a).1)) = s a := by
    split
    · exact up _ ‹_›
    · have hfa : (code T (f a)).2 = true := by rw [eq]; simp_all only [rev,Bool.not_eq_true']
      have e := up (f a) hfa
      rw [eq] at e
      change ink (code T a).1 = _ at e
      rw [e]
      have := sf a (free a)
      cases u : s (f a) <;> cases v : s a <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_false,Bool.not_true]
  refine ⟨ink,?_⟩
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
  let j := (ix T).symm i
  have e (b c : Bool) : (T.get i).col ink b c = s (j,b,c) := by
    have H := read (j,b,c)
    simp only [code,j,Equiv.apply_symm_apply] at H
    exact H
  constructor
  · intro b; rw [e,e]; exact sr j b false
  · intro c; rw [e,e]; exact sc j false c

theorem Shut.even [DecidableEq V] [DecidableEq F] (h : Shut T) (x : V) (y : F) :
    Even ((board T).map fun r => wt r.1 x * wt r.2 y).sum := by
  rw [Shut,← accounting] at h
  obtain ⟨f,hf,eq⟩ := pairing (code T) rev revrev Prod.snd (fun _ => rfl) (by
    rw [← Multiset.map_map]; exact h.2)
  apply evenCells (L := board T) ⟨f,hf,?_,fun a => (code T a).2,?_⟩
  · intro a; rw [← code_cell,← code_cell,eq]; rfl
  · intro a; rw [eq]; rfl
/- The direction on a side is the direction of the exposed edge, both before
   and after the move. It is opposite to traversal around a consumed side. -/
abbrev Edge (V F : Type) := Key V F × Bool
def Edge.flip (e : Edge V F) : Edge V F := (e.1,!e.2)
def paint (t : Bool) (z : Key V F → Bool) (e : Edge V F) : Bool :=
  if t && !e.2 then !(z e.1) else z e.1
namespace Tile
variable (q : Tile V F)
def edge (b c : Bool) : Edge V F :=
  ((q.port b c).1, (q.port b c).2 == (b == c))
def flat (w : Edge V F → Bool) := ∀ b c, w (q.edge b c) = w (q.edge false false)
theorem flat_of_legal {z : Key V F → Bool} (h : q.legal z) : q.flat (paint true z) := by
  have e (b c : Bool) :
      paint true z (q.edge b c) = if b = c then q.col z b c else !(q.col z b c) := by
    have aux (k : Key V F) (s b c : Bool) :
        paint true z (k,s == (b == c)) =
        if b = c then (if s then z k else !(z k)) else !(if s then z k else !(z k)) := by
      cases b <;> cases c <;> cases s <;> simp [paint]
    exact aux _ _ b c
  intro b c
  have u := h.1 false
  have v := h.2 false
  have d := h.1 true
  rw [e,e]
  cases b <;> cases c <;>
    cases a : q.col z false false <;> cases b : q.col z true false <;>
    cases c : q.col z false true <;> cases d' : q.col z true true <;> simp_all
end Tile

variable {A E : Type}
structure Live (A E : Type) where
  id : A
  due : ℕ
  l : E
  r : E
structure Birth (A E : Type) where
  id : A
  deg : ℕ
  root : E
structure Corner (A E : Type) where
  id : A
  l : E
  r : E
def Live.cost (w : E → Bool) (x : Live A E) := if w x.l || w x.r then x.due else 0
def Birth.cost (w : E → Bool) (x : Birth A E) := if w x.root then x.deg else 0
def Corner.cost (w : E → Bool) (x : Corner A E) := if w x.l then 1 else (0 : ℕ)
def Live.gap (w p : E → Bool) (x : Live A E) := if w x.l = w x.r then 0 else 2 * x.due + (p x.l).toNat
def Live.bill [DecidableEq A] (a : A) (x : Live A E) := if x.id = a then x.due else 0
def Birth.bill [DecidableEq A] (a : A) (x : Birth A E) := if x.id = a then x.deg else 0
def Corner.bill [DecidableEq A] (a : A) (x : Corner A E) := if x.id = a then 1 else (0 : ℕ)
def total {α : Type} (M : Multiset α) (f : α → ℕ) := (M.map f).sum
@[simp] theorem total_add {α : Type} (M N : Multiset α) (f : α → ℕ) :
    total (M + N) f = total M f + total N f := by simp [total]
@[simp] theorem total_single {α : Type} (x : α) (f : α → ℕ) :
    total ({x} : Multiset α) f = f x := by simp [total]
@[simp] theorem total_zero {α : Type} (f : α → ℕ) :
    total 0 f = 0 := by simp [total]

variable [DecidableEq A]
abbrev Front (A E : Type) := Multiset (Live A E)
abbrev Born (A E : Type) := Multiset (Birth A E)
abbrev Spent (A E : Type) := Multiset (Corner A E)
def Sync (C : Spent A E) (w : E → Bool) := ∀ x ∈ C, w x.l = w x.r
structure Funds (X Y : Front A E) (B : Born A E) (C : Spent A E) : Prop where
  pay : ∀ a, total Y (Live.bill a) + total C (Corner.bill a) =
    total X (Live.bill a) + total B (Birth.bill a)
  cost : ∀ w, Sync C w → total Y (Live.cost w) + total C (Corner.cost w) ≤
    total X (Live.cost w) + total B (Birth.cost w)
  gap : ∀ w p, Sync C w → total Y (Live.gap w p) ≤ total X (Live.gap w p)

namespace Funds
variable {X Y Z U : Front A E} {B D : Born A E} {C G : Spent A E}
theorem append (h : Funds X Y B C) (k : Funds Y Z D G) : Funds X Z (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    exact (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))).trans
      (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
theorem join (h : Funds X Y B C) (k : Funds Z U D G) :
    Funds (X+Z) (Y+U) (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
  · intro w p hw
    simp only [total_add]
    exact Nat.add_le_add (h.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx))))
      (k.gap w p (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx))))
theorem idle (X : Front A E) : Funds X X 0 0 := by constructor <;> simp
theorem frame (h : Funds X Y B C) (Z : Front A E) :
    Funds (X+Z) (Y+Z) B C := by simpa using h.join (idle Z)

variable (a : A) (r : ℕ) (u v s t : E)
theorem start : Funds 0 {⟨a,r,u,v⟩} {⟨a,r+1,u⟩} ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill,Birth.bill]; split <;> simp
  · intro w h; simp [Live.cost,Corner.cost,Birth.cost,h _ (Multiset.mem_singleton_self _)]; split <;> simp
  · intro w p h; simp [Live.gap,h _ (Multiset.mem_singleton_self _)]
theorem stop : Funds {⟨a,1,u,v⟩} 0 0 ({⟨a,u,v⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]
  · intro w h; simp [Live.cost,Corner.cost,h _ (Multiset.mem_singleton_self _)]
  · intro w p h; simp
theorem left : Funds {⟨a,r+1,u,v⟩} {⟨a,r,s,v⟩} 0 ({⟨a,u,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w v <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w u = w s := h _ (Multiset.mem_singleton_self _)
    cases h₁ : p s <;> cases h₂ : p u <;> simp [Live.gap,e,h₁,h₂] <;> split <;> omega
theorem right : Funds {⟨a,r+1,u,v⟩} {⟨a,r,u,s⟩} 0 ({⟨a,v,s⟩} : Spent A E) := by
  constructor
  · intro i; simp [Live.bill,Corner.bill]; split <;> simp
  · intro w h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    cases p : w s <;> cases q : w u <;> simp [Live.cost,Corner.cost,e,p,q]
  · intro w p h
    have e : w v = w s := h _ (Multiset.mem_singleton_self _)
    simp [Live.gap,e]; split <;> omega
end Funds
def census [Fintype A] (d : A → ℕ) (r : A → E) : Born A E :=
  univ.val.map fun a => ⟨a,d a,r a⟩
theorem total_trivial {α : Type} (m : Multiset α) (f : α → ℕ) :
    total m f = 0 ↔ ∀ x ∈ m, f x = 0 := by
  simp [total,Multiset.sum_eq_zero_iff]
theorem census_pay [Fintype A] (d : A → ℕ) (r : A → E) (i : A) :
    total (census d r) (Birth.bill i) = d i := by
  unfold total census
  rw [Multiset.map_map]
  change (∑ a, if a = i then d a else 0) = d i
  simp

def Live.mirror (f : E → E) (x : Live A E) : Live A E := ⟨x.id,x.due,f x.r,f x.l⟩
theorem total_mirror (X : Front A E) (f : E → E) (a : A) :
    total (X.map (Live.mirror f)) (Live.bill a) = total X (Live.bill a) := by
  unfold total
  rw [Multiset.map_map]
  rfl
omit [DecidableEq A] in
theorem total_mirror_cost (X : Front A E) (f : E → E) (w : E → Bool) (hf : ∀ e, w (f e) = w e) :
    total (X.map (Live.mirror f)) (Live.cost w) = total X (Live.cost w) := by
  unfold total
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  simp [Live.mirror,Live.cost,hf,Bool.or_comm]
theorem Funds.closing [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (i : A) :
    total C (Corner.bill i) = d i := by
  have e := h.pay i
  rw [total_mirror,census_pay] at e
  omega
theorem Funds.reject [Fintype A] {d : A → ℕ} {r : A → E} {C : Spent A E}
    {f : E → E} {X : Front A E}
    (h : Funds X (X.map (Live.mirror f)) (census d r) C) (w : E → Bool)
    (hf : ∀ e, w (f e) = w e) (hw : Sync C w) (hr : ∀ a, w (r a) = false) :
    ∀ x ∈ C, w x.l = false ∧ w x.r = false := by
  have e := h.cost w hw
  have ez : total (census d r) (Birth.cost w) = 0 := by
    rw [total_trivial]
    simp [census,Birth.cost,hr]
  rw [total_mirror_cost _ _ _ hf,ez] at e
  have e' : total C (Corner.cost w) = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e' x hx
  rw [← hw x hx]
  cases he : w x.l <;> simp [Corner.cost,he] at this ⊢

namespace Tile
variable (q : Tile V F)
def rowAt (b : Bool) : Corner V (Edge V F) := ⟨q.rect.1 b,q.edge b false,q.edge b true⟩
def colAt (c : Bool) : Corner F (Edge V F) := ⟨q.rect.2 c,q.edge false c,q.edge true c⟩
def rows : Spent V (Edge V F) := {q.rowAt false} + {q.rowAt true}
def cols : Spent F (Edge V F) := {q.colAt false} + {q.colAt true}
end Tile
theorem bag_mem {α β : Type} (l : List α) (f : α → Multiset β) (x : β) :
    x ∈ bag l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [bag]
  | cons a l h =>
    rw [show bag (a::l) f = f a + bag l f by simp [bag]]
    simp [h,or_and_right,exists_or]
theorem sync_rows {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ b, w (Tile.edge q b false) = w (Tile.edge q b true)) :
    Sync (bag T Tile.rows) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.rows] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem sync_cols {w : Edge V F → Bool}
    (h : ∀ q ∈ T, ∀ c, w (Tile.edge q false c) = w (Tile.edge q true c)) :
    Sync (bag T Tile.cols) w := by
  intro x hx
  obtain ⟨q,hq,hh⟩ := (bag_mem ..).mp hx
  simp [Tile.cols] at hh
  rcases hh with rfl|rfl
  · exact h q hq false
  · exact h q hq true
theorem row_bill [DecidableEq V] (i : V) :
    total (bag T Tile.rows) (Corner.bill i) = ((board T).map fun q => wt q.1 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.rows = q.rows + bag T Tile.rows by simp [bag],total_add,ih]
    simp [Tile.rows,Tile.rowAt,total,Corner.bill,board,wt]
theorem col_bill [DecidableEq F] (i : F) :
    total (bag T Tile.cols) (Corner.bill i) = ((board T).map fun q => wt q.2 i).sum := by
  induction T with
  | nil => simp [bag,board]
  | cons q T ih =>
    rw [show bag (q::T) Tile.cols = q.cols + bag T Tile.cols by simp [bag],total_add,ih]
    simp [Tile.cols,Tile.colAt,total,Corner.bill,board,wt]
def Touch (i : V) (j : F) : Prop := ∃ q ∈ T, ∃ b c, q.rect.1 b = i ∧ q.rect.2 c = j
def Solid : Prop := ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∃ v, ∀ q ∈ T, ∀ b c, paint t z (Tile.edge q b c) = v
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Web (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Solid T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Funds X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

namespace Web
variable {T} {d : V → ℕ} {u : F → ℕ} (H : Web T d u)
include H
theorem rowTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 b) (q.2 false) = z (q.1 b) (q.2 true)) :
    ∃ f : V → Bool, ∀ i j, Touch T i j → z i j = f i := by
  obtain ⟨X,r,hr,hx⟩ := H.rows
  let f := fun i => z i (r i).1.1.2
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.1
  have hw : Sync (bag T Tile.rows) w := by
    apply sync_rows
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 b) (q.rect.2 false) != _) = (z (q.rect.1 b) (q.rect.2 true) != _)
    rw [e]; rfl
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.rowAt b) ((bag_mem ..).mpr ⟨q,hq,by cases b <;> simp [Tile.rows]⟩)
  have : w (q.edge b c) = false := by cases c; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem colTest (z : V → F → Bool)
    (h : ∀ q ∈ board T, ∀ b, z (q.1 false) (q.2 b) = z (q.1 true) (q.2 b)) :
    ∃ f : F → Bool, ∀ i j, Touch T i j → z i j = f j := by
  obtain ⟨X,r,hr,hx⟩ := H.cols
  let f := fun j => z (r j).1.1.1 j
  let w : Edge V F → Bool := fun e => z e.1.1.1 e.1.1.2 != f e.1.1.2
  have hw : Sync (bag T Tile.cols) w := by
    apply sync_cols
    intro q hq b
    have e := h q.rect (List.mem_map_of_mem hq) b
    change (z (q.rect.1 false) (q.rect.2 b) != _) = (z (q.rect.1 true) (q.rect.2 b) != _)
    rw [e]; rfl
  have he := hx.reject w (fun _ => rfl) hw (by intro a; simp [w,hr,f])
  refine ⟨f,?_⟩
  rintro _ _ ⟨q,hq,b,c,rfl,rfl⟩
  have ha := he (q.colAt c) ((bag_mem ..).mpr ⟨q,hq,by cases c <;> simp [Tile.cols]⟩)
  have : w (q.edge b c) = false := by cases b; exact ha.1; exact ha.2
  simpa [w,Tile.edge,Tile.port] using this
theorem valid : W (board T) (Touch T) ∧ O (board T) := by
  refine ⟨⟨Shut.even T H.shut,?_,?_,?_,?_⟩,?_⟩
  · intro r h b c
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨q,hq,b,c,rfl,rfl⟩
  · intro z hz i j k a b
    obtain ⟨_,h⟩ := H.rowTest z hz
    exact (h i j a).trans (h i k b).symm
  · intro z hz j i k a b
    obtain ⟨_,h⟩ := H.colTest z hz
    exact (h i j a).trans (h k j b).symm
  · intro z hz
    obtain ⟨_,v,h⟩ := H.solid false (fun k => z k.1.1 k.1.2)
      (fun q hq => hz q.rect (List.mem_map_of_mem hq))
    rintro _ _ _ _ ⟨p,hp,b,c,rfl,rfl⟩ ⟨q,hq,i,j,rfl,rfl⟩
    exact (h p hp b c).trans (h q hq i j).symm
  · by_contra ho
    obtain ⟨z,hz⟩ := ink_exists T H.shut ho
    exact Bool.noConfusion (H.solid true z (fun q hq => q.flat_of_legal (hz q hq))).1

theorem degree : (∀ i, ((board T).map fun q => wt q.1 i).sum = d i) ∧
    ∀ j, ((board T).map fun q => wt q.2 j).sum = u j := by
  obtain ⟨_,_,_,h⟩ := H.rows
  obtain ⟨_,_,_,k⟩ := H.cols
  exact ⟨fun i => (row_bill T i).symm.trans (h.closing i),
    fun j => (col_bill T j).symm.trans (k.closing j)⟩
theorem marked {i : V} {j : F} {I J : Multiset ℕ} (h : Touch T i j)
    (hi : univ.val.map d = d i ::ₘ I) (hj : univ.val.map u = u j ::ₘ J) :
    P (d i) (u j) I J := by
  obtain ⟨e,f⟩ := H.degree
  refine ⟨V,F,inferInstance,inferInstance,inferInstance,inferInstance,board T,Touch T,
    i,j,?_,?_,e i,f j,h,H.valid⟩
  · exact (congrArg (fun g : V → ℕ => univ.val.map g) (funext e)).trans hi
  · exact (congrArg (fun g : F → ℕ => univ.val.map g) (funext f)).trans hj
end Web
section seam
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
def Agree (X : Front A E) (w : E → Bool) := ∀ x ∈ X, w x.l = w x.r
def EvenTone (X : Front A E) (w : E → Bool) (b : Bool) :=
  ∀ x ∈ X, w x.l = b ∧ w x.r = b
def Separate (X : Front A (Edge V F)) :=
  ∀ x ∈ X, ∀ y ∈ X, x.l.1 ≠ y.r.1
def Rim (X : Front V (Edge V F)) (Y : Front F (Edge V F)) : Prop :=
  Separate X ∧ Separate Y ∧ X ≠ 0 ∧
  ∀ w, Agree X w → Agree Y w → ∃ b, EvenTone X w b

theorem mirror_agree (z : Key V F → Bool) (t : Bool) (x y : Edge V F) :
    paint t z (Edge.flip y) = paint t z (Edge.flip x) ↔ paint t z x = paint t z y := by
  cases t <;> cases a : x.2 <;> cases b : y.2 <;> cases c : z x.1 <;> cases d : z y.1 <;> simp [Edge.flip,paint,a,b,c,d]
theorem total_fun_add {α : Type} (m : Multiset α) (f g : α → ℕ) :
    total m (fun x => f x + g x) = total m f + total m g := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [total,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega
theorem Funds.agree {X : Front A (Edge V F)} {B : Born A (Edge V F)} {C : Spent A (Edge V F)}
    (h : Funds X (X.map (Live.mirror Edge.flip)) B C) (hs : Separate X)
    (t : Bool) (z : Key V F → Bool) (hw : Sync C (paint t z)) : Agree X (paint t z) := by
  classical
  let w := paint t z
  let p : Edge V F → Bool := fun e => decide (∃ x ∈ X, e.1 = x.r.1)
  let diff := fun x : Live A (Edge V F) => if w x.l = w x.r then 0 else 1
  have eq : total (X.map (Live.mirror Edge.flip)) (Live.gap w p) =
      total X (Live.gap w p) + total X diff := by
    rw [← total_fun_add]
    simp only [total,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro x hx
    have pl : p x.l = false := by
      simp only [p,decide_eq_false_iff_not]
      rintro ⟨y,hy,e⟩
      exact hs x hx y hy e
    have pr : p (Edge.flip x.r) = true := decide_eq_true ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,Live.mirror,Live.gap,pl,pr,diff,w,mirror_agree]
    split <;> simp
  have hh := h.gap w p hw
  have e : total X diff = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e x hx
  simpa [diff,w] using this

def Flood (T : List (Tile V F)) (X Y : Front V (Edge V F)) :=
  ∀ w, (∀ q ∈ T, Tile.flat q w) → ∀ b, EvenTone X w b →
    EvenTone Y w b ∧ ∀ q ∈ T, ∀ i j, w (q.edge i j) = b

theorem Flood.append {a b : List (Tile V F)} {X Y Z : Front V (Edge V F)}
    (h : Flood a X Y) (k : Flood b Y Z) : Flood (a++b) X Z := by
  intro w hw i hi
  obtain ⟨hy,ha⟩ := h w (fun q hq => hw _ (List.mem_append_left _ hq)) i hi
  obtain ⟨hz,hb⟩ := k w (fun q hq => hw _ (List.mem_append_right _ hq)) i hy
  exact ⟨hz,fun q hq => (List.mem_append.mp hq).elim (ha q) (hb q)⟩
theorem flood_one (q : Tile V F) (X Y : Front V (Edge V F))
    (touch : ∃ x ∈ X, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y w b) :
    Flood [q] X Y := by
  intro w hw b hb
  have eq := hw q (by simp)
  obtain ⟨x,hx,i,j,h⟩ := touch
  have hh : w (q.edge i j) = b := by
    rcases h with h|h
    · rw [h]; exact (hb x hx).1
    · rw [h]; exact (hb x hx).2
  have all (u v) := (eq u v).trans ((eq i j).symm.trans hh)
  exact ⟨cover w b hb all,by simpa using all⟩

omit [DecidableEq A] in
theorem funds_sync (w : Edge V F → Bool) (h : ∀ q ∈ T, Tile.flat q w) :
    Sync (bag T Tile.rows) w ∧ Sync (bag T Tile.cols) w :=
  ⟨sync_rows T (fun q hq i => (h q hq i false).trans (h q hq i true).symm),
   sync_cols T (fun q hq j => (h q hq false j).trans (h q hq true j).symm)⟩
end seam
omit [Fintype V] [Fintype F] in
theorem close_flat {X : Front V (Edge V F)} {Y : Front F (Edge V F)}
    {B : Born V (Edge V F)} {D : Born F (Edge V F)}
    (rim : Rim X Y)
    (hx : Funds X (X.map (Live.mirror Edge.flip)) B (bag T Tile.rows))
    (hy : Funds Y (Y.map (Live.mirror Edge.flip)) D (bag T Tile.cols))
    (go : Flood T X (X.map (Live.mirror Edge.flip))) : Solid T := by
  intro t z hz
  obtain ⟨hr,hc⟩ := funds_sync T _ hz
  obtain ⟨sx,sy,ne,chain⟩ := rim
  obtain ⟨b,hb⟩ := chain _ (hx.agree sx t z hr) (hy.agree sy t z hc)
  obtain ⟨hout,hall⟩ := go _ hz b hb
  refine ⟨?_,b,hall⟩
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
  have e := (hb _ hx).2.trans (hout _ (Multiset.mem_map.mpr ⟨x,hx,rfl⟩)).1.symm
  cases t
  · rfl
  · cases p : x.r.2 <;> simp [Live.mirror,Edge.flip,paint,p] at e
section flow
omit [Fintype V] [Fintype F]
structure Boundary (V F : Type) where
  row : Front V (Edge V F)
  col : Front F (Edge V F)
  keys : Multiset (Key V F)
def Boundary.reflect (X : Boundary V F) : Boundary V F :=
  ⟨X.row.map (Live.mirror Edge.flip),X.col.map (Live.mirror Edge.flip),X.keys⟩
def Boundary.plus (X Z : Boundary V F) : Boundary V F :=
  ⟨X.row+Z.row,X.col+Z.col,X.keys+Z.keys⟩
def tag (b : Bool) (M : Multiset (Key V F)) : Multiset (Signed V F) := M.map (fun k => (k,b))
def pairs (M : Multiset (Key V F)) := tag true M + tag false M
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem tag_add (b : Bool) (M N : Multiset (Key V F)) :
    tag b (M+N) = tag b M + tag b N := by simp [tag]
omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem pairs_add (M N : Multiset (Key V F)) : pairs (M+N) = pairs M + pairs N := by
  simp only [pairs,tag_add]; ac_rfl
omit [DecidableEq V] [DecidableEq F] in
theorem shut_pairs {R : Multiset (Key V F)} (h : R.Nodup)
    (e : bag T Tile.ports = pairs R) : Shut T := by
  rw [Shut,e]
  constructor
  · rw [pairs,Multiset.nodup_add]
    refine ⟨h.map (fun _ _ hh => congrArg Prod.fst hh),h.map (fun _ _ hh => congrArg Prod.fst hh),?_⟩
    rw [Multiset.disjoint_left]
    simp [tag]
  · unfold pairs tag
    simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,rev,Bool.not_true,Bool.not_false]
    exact add_comm _ _

structure Run (X Y : Boundary V F) (B : Born V (Edge V F)) (D : Born F (Edge V F))
    (R : Multiset (Key V F)) : Prop where
  rows : Funds X.row Y.row B (bag T Tile.rows)
  cols : Funds X.col Y.col D (bag T Tile.cols)
  balance : bag T Tile.ports + tag false Y.keys = pairs R + tag false X.keys
  spread : Flood T X.row Y.row

namespace Run
variable {T} {X Y Z : Boundary V F} {B B' : Born V (Edge V F)} {D D' : Born F (Edge V F)}
  {R R' : Multiset (Key V F)}
theorem idle (X : Boundary V F) : Run [] X X 0 0 0 := by
  refine ⟨by simpa [bag] using (Funds.idle X.row),by simpa [bag] using (Funds.idle X.col),
    by simp [bag,pairs,tag],?_⟩
  intro w _ b hb; exact ⟨hb,by simp⟩
theorem append {U : List (Tile V F)} (h : Run T X Y B D R) (k : Run U Y Z B' D' R') :
    Run (T++U) X Z (B+B') (D+D') (R+R') := by
  refine ⟨by rw [bag_append]; exact h.rows.append k.rows,
    by rw [bag_append]; exact h.cols.append k.cols,?_,h.spread.append k.spread⟩
  rw [bag_append,pairs_add,add_assoc,k.balance,add_comm (pairs R'),← add_assoc,h.balance]
  ac_rfl
theorem frame (h : Run T X Y B D R) (Z : Boundary V F) : Run T (X.plus Z) (Y.plus Z) B D R := by
  refine ⟨h.rows.frame _,h.cols.frame _,?_,?_⟩
  · simp only [Boundary.plus,tag_add,← add_assoc,h.balance]
  intro w hw b hb
  obtain ⟨hy,ht⟩ := h.spread w hw b (fun x hx => hb x (Multiset.mem_add.mpr (.inl hx)))
  refine ⟨?_,ht⟩
  intro x hx
  rcases Multiset.mem_add.mp hx with hx|hx
  · exact hy x hx
  · exact hb x (Multiset.mem_add.mpr (.inr hx))
theorem one (q : Tile V F) (rx : Funds X.row Y.row B q.rows)
    (ry : Funds X.col Y.col D q.cols)
    (e : q.ports + tag false Y.keys = pairs R + tag false X.keys)
    (touch : ∃ x ∈ X.row, ∃ i j, q.edge i j = x.l ∨ q.edge i j = x.r)
    (cover : ∀ w b, EvenTone X.row w b → (∀ i j, w (q.edge i j) = b) → EvenTone Y.row w b) :
    Run [q] X Y B D R :=
  ⟨by simpa [bag] using rx,by simpa [bag] using ry,by simpa [bag] using e,
    flood_one q _ _ touch cover⟩

theorem closed (h : Run T X X.reflect B D R) (nd : R.Nodup) : Shut T :=
  shut_pairs T nd (add_right_cancel h.balance)
end Run
end flow
theorem Run.web {T : List (Tile V F)} {X : Boundary V F}
    {r : V → Edge V F} {s : F → Edge V F} {R : Multiset (Key V F)}
    {d : V → ℕ} {u : F → ℕ}
    (h : Run T X X.reflect (census d r) (census u s) R) (nd : R.Nodup)
    (rim : Rim X.row X.col) (hr : ∀ i, (r i).1.1.1 = i) (hs : ∀ j, (s j).1.1.2 = j) :
    Web T d u :=
  ⟨h.closed nd,close_flat T rim h.rows h.cols h.spread,⟨_,_,hr,h.rows⟩,⟨_,_,hs,h.cols⟩⟩
section localMoves
omit [Fintype V] [Fintype F]
theorem Funds.swapCorner {X Y : Front A E} {B : Born A E} {a : A} {u v : E}
    (h : Funds X Y B {⟨a,u,v⟩}) : Funds X Y B {⟨a,v,u⟩} := by
  constructor
  · intro i; simpa [Corner.bill] using h.pay i
  · intro w hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    simpa [Corner.cost,eq] using h.cost w (by simpa [Sync] using eq.symm)
  · intro w p hw
    have eq : w v = w u := hw _ (Multiset.mem_singleton_self _)
    exact h.gap w p (by simpa [Sync] using eq.symm)

omit [DecidableEq V] [DecidableEq F] in
theorem Tile.unroll (q : Tile V F) :
    q.ports = {q.port false false} + {q.port true false} +
      {q.port true true} + {q.port false true} := by
  rw [Tile.ports,asSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

omit [DecidableEq V] [DecidableEq F] in
theorem single_tag (b : Bool) (x : Key V F) : tag b {x} = {(x,b)} := by simp [tag]

def square (x y : V) (i j : F) (s t u v : ℕ × Bool) : Tile V F :=
  ⟨(fun b => if b then y else x,fun b => if b then j else i),
    fun b c => if b then if c then u else t else if c then v else s⟩

def side (x : V) (i : F) (k : ℕ) (dir : Bool) : Edge V F := (((x,i),k),dir)
theorem Run.black1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,true) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩},{⟨j,n3+1,(side x j v true),e3⟩},{(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,e0,(side x j v true)⟩,by simp,false,true,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black2 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨j,1,(side x j v true),(side y j u false)⟩},{(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩} + {⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,(side x i s true),(side y i t false)⟩},{(side x i s true).1} + {(side y i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,n2+1,(side y j u false),e2⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.black3 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F)  :
    Run [square x y i j (s,true) (t,false) (u,false) (v,false)]
      ⟨{⟨x,n0+1,e0,(side x j v true)⟩} + {⟨y,1,(side y j u false),(side y i t true)⟩},{⟨i,n1+1,(side y i t true),e1⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side y i t true).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,e0,(side x i s true)⟩},{⟨i,n1,(side x i s true),e1⟩},{(side x i s true).1}⟩
      (0) (0) ({(side x i s true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.right x n0 e0 (side x j v true) (side x i s true)).swapCorner.join (Funds.stop y (side y j u false) (side y i t true)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.left i n1 (side y i t true) e1 (side x i s true)).swapCorner.join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨y,1,(side y j u false),(side y i t true)⟩,by simp,true,false,.inr rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side y i t true) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+1,e0,(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,1,(side y j u false),(side y i t true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.blackDigon (x : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Run [square x x i j (s,true) (t,true) (u,false) (v,false)]
      ⟨{⟨x,n0+2,(side x j u false),(side x j v true)⟩},{⟨j,1,(side x j v true),(side x j u false)⟩},{(side x j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨x,n0,(side x i t false),(side x i s true)⟩},{⟨i,n1,(side x i s true),(side x i t false)⟩},{(side x i s true).1} + {(side x i t false).1}⟩
      (0) ({⟨i,n1+1,(side x i s true)⟩}) ({(side x i s true).1} + {(side x i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! ((Funds.right x (n0+1) (side x j u false) (side x j v true) (side x i s true)).swapCorner.append (Funds.left x n0 (side x j u false) (side x i s true) (side x i t false)).swapCorner)
  · simpa only [add_zero,zero_add] using! (Funds.start i n1 (side x i s true) (side x i t false)).join (Funds.stop j (side x j v true) (side x j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+2,(side x j u false),(side x j v true)⟩,by simp,true,true,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s true) = b := hq false false
    have p1 : w (side x i t false) = b := hq true false
    have p2 : w (side x j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,n0+2,(side x j u false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white1 (x y : V) (i j : F) (s t u v : ℕ) (n0 : ℕ) (e0 : Edge V F) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,true)]
      ⟨{⟨x,n0+1,(side x i s false),e0⟩},{⟨i,n1+1,e1,(side x i s false)⟩},{(side x i s false).1}⟩
      ⟨{⟨x,n0,(side x j v false),e0⟩} + {⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),(side x j v false)⟩},{(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) ({⟨j,n3+1,(side y j u true)⟩}) ({(side y i t false).1} + {(side y j u true).1} + {(side x j v false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.left x n0 (side x i s false) e0 (side x j v false)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.start j n3 (side y j u true) (side x j v false)).swapCorner
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,n0+1,(side x i s false),e0⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v false) = b := hq false true
    have u0 := he ⟨x,n0+1,(side x i s false),e0⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl|rfl <;> constructor <;> assumption
theorem Run.white2 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (n3 : ℕ) (e3 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,n3+1,(side x j v true),e3⟩},{(side x i s false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y j u true)⟩},{⟨i,n1,e1,(side y i t false)⟩} + {⟨j,n3,(side y j u true),e3⟩},{(side y i t false).1} + {(side y j u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y j u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.start y n2 (side y i t false) (side y j u true))
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.left j n3 (side x j v true) e3 (side y j u true))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u true) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.white3 (x y : V) (i j : F) (s t u v : ℕ) (n1 : ℕ) (e1 : Edge V F) (n2 : ℕ) (e2 : Edge V F)  :
    Run [square x y i j (s,false) (t,true) (u,false) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x j v true)⟩} + {⟨y,n2+1,(side y j u false),e2⟩},{⟨i,n1+1,e1,(side x i s false)⟩} + {⟨j,1,(side x j v true),(side y j u false)⟩},{(side x i s false).1} + {(side y j u false).1} + {(side x j v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),e2⟩},{⟨i,n1,e1,(side y i t false)⟩},{(side y i t false).1}⟩
      (0) (0) ({(side y i t false).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x j v true)).join (Funds.left y n2 (side y j u false) e2 (side y i t false)).swapCorner
  · simpa only [add_zero,zero_add] using! (Funds.right i n1 e1 (side x i s false) (side y i t false)).join (Funds.stop j (side x j v true) (side y j u false))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x j v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y j u false) = b := hq true true
    have p3 : w (side x j v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x j v true)⟩ (by simp)
    have u1 := he ⟨y,n2+1,(side y j u false),e2⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    obtain ⟨u1a,u1b⟩ := u1
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
theorem Run.whiteDigon (x y : V) (i : F) (s t u v : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Run [square x y i i (s,false) (t,true) (u,true) (v,false)]
      ⟨{⟨x,1,(side x i s false),(side x i v true)⟩},{⟨i,n1+2,(side x i v true),(side x i s false)⟩},{(side x i s false).1} + {(side x i v true).1}⟩
      ⟨{⟨y,n2,(side y i t false),(side y i u true)⟩},{⟨i,n1,(side y i u true),(side y i t false)⟩},{(side y i t false).1} + {(side y i u true).1}⟩
      ({⟨y,n2+1,(side y i t false)⟩}) (0) ({(side y i t false).1} + {(side y i u true).1}) := by
  apply Run.one
  · simpa only [add_zero,zero_add] using! (Funds.stop x (side x i s false) (side x i v true)).join (Funds.start y n2 (side y i t false) (side y i u true))
  · simpa only [add_zero,zero_add] using! ((Funds.right i (n1+1) (side x i v true) (side x i s false) (side y i t false)).append (Funds.left i n1 (side x i v true) (side y i t false) (side y i u true)))
  · rw [Tile.unroll]
    simp only [pairs,tag_add,single_tag,Tile.port,square,side,if_true,Bool.false_eq_true,if_false,Signed,Key]
    simp only [add_comm,add_left_comm,add_assoc]
  · exact ⟨⟨x,1,(side x i s false),(side x i v true)⟩,by simp,false,false,.inl rfl⟩
  · intro w b he hq
    have p0 : w (side x i s false) = b := hq false false
    have p1 : w (side y i t false) = b := hq true false
    have p2 : w (side y i u true) = b := hq true true
    have p3 : w (side x i v true) = b := hq false true
    have u0 := he ⟨x,1,(side x i s false),(side x i v true)⟩ (by simp)
    obtain ⟨u0a,u0b⟩ := u0
    simp only [EvenTone,Multiset.mem_singleton]
    intro z hz; rcases hz with rfl; constructor <;> assumption
end localMoves
namespace Band
section
omit [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Gate (V F : Type) where
  x : V
  y : F
  s : ℕ
  t : ℕ
def Gate.cut (a : Gate V F) : Boundary V F :=
  ⟨{⟨a.x,2,side a.x a.y a.t false,side a.x a.y a.s true⟩},
    {⟨a.y,2,side a.x a.y a.s true,side a.x a.y a.t false⟩},
    {((a.x,a.y),a.s)} + {((a.x,a.y),a.t)}⟩
def Gate.swap (a : Gate V F) : Gate V F := ⟨a.x,a.y,a.t,a.s⟩
theorem Gate.swap_cut (a : Gate V F) : a.swap.cut.reflect = a.cut := by
  simp [Boundary.reflect,Gate.swap,Gate.cut,Live.mirror,Edge.flip,side]
  exact Multiset.cons_swap _ _ 0
theorem Gate.rim (a : Gate V F) (h : a.s ≠ a.t) : Rim a.swap.cut.row a.swap.cut.col := by
  refine ⟨by simp [Separate,Gate.swap,Gate.cut,side,h],by simp [Separate,Gate.swap,Gate.cut,side,Ne.symm h],
    by simp [Gate.swap,Gate.cut],?_⟩
  intro w hx _
  have e := hx _ (Multiset.mem_singleton_self _)
  exact ⟨_,fun x h => by obtain rfl := Multiset.mem_singleton.mp h; exact ⟨rfl,e.symm⟩⟩
def anchor (d : A → ℕ) (r : A → E) (i : A) : Birth A E := ⟨i,d i,r i⟩
abbrev Demand := Set (ℕ × ℕ)
def Covers (T : List (Tile V F)) (d : V → ℕ) (t : F → ℕ) (Q : Demand) :=
  ∀ p ∈ Q, ∃ i j, d i = p.1 ∧ t j = p.2 ∧ Touch T i j

theorem Covers.append {T U : List (Tile V F)} {d : V → ℕ} {t : F → ℕ} {Q W : Demand}
    (h : Covers T d t Q) (k : Covers U d t W) : Covers (T++U) d t (Q ∪ W) := by
  intro p hp
  rcases hp with hp|hp
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := h p hp
    exact ⟨i,j,e,f,q,List.mem_append_left _ hq,a,b,r,s⟩
  · obtain ⟨i,j,e,f,q,hq,a,b,r,s⟩ := k p hp
    exact ⟨i,j,e,f,q,List.mem_append_right _ hq,a,b,r,s⟩

def Chunk (I J : Multiset ℕ) (Q : Demand) :=
  ∀ {V F : Type} [DecidableEq V] [DecidableEq F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ lo : ℕ, ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Gate V F, y.s ≠ y.t ∧
    ∀ x : Gate V F, ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T x.cut y.cut (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q
end
theorem splitMap (d : A → ℕ) {m : Multiset A} {I J : Multiset ℕ} (eq : m.map d = I+J) :
    ∃ u w : Multiset A, m = u+w ∧ u.map d = I ∧ w.map d = J := by
  induction I using Multiset.induction_on generalizing m with
  | empty => exact ⟨0,m,by simp,by simp,by simpa using eq⟩
  | cons a I ih =>
    rw [Multiset.cons_add] at eq
    obtain ⟨b,hb,eb,eq'⟩ := (Multiset.map_eq_cons ..).mpr eq
    obtain ⟨u,w,eu,hu,hw⟩ := ih eq'
    exact ⟨b ::ₘ u,w,by rw [Multiset.cons_add,← eu,Multiset.cons_erase hb],by simp [hu,eb],hw⟩

theorem splice {m n : Multiset A} (h : Disjoint m n)
    (d : A → ℕ) (r s : A → E) (P : A → E → Prop)
    (hr : ∀ a ∈ m, P a (r a)) (hs : ∀ a ∈ n, P a (s a)) :
    ∃ w, (m+n).map (anchor d w) = m.map (anchor d r) + n.map (anchor d s) ∧
      ∀ a ∈ m+n, P a (w a) := by
  let w := fun a => if a ∈ m then r a else s a
  have aux (a) (ha : a ∈ n) : a ∉ m := fun hm => Multiset.disjoint_left.mp h hm ha
  refine ⟨w,?_,?_⟩
  · rw [Multiset.map_add]
    apply congrArg₂ (· + ·)
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,ha])
    · exact Multiset.map_congr rfl (fun a ha => by simp [anchor,w,aux a ha])
  · intro a ha
    rcases Multiset.mem_add.mp ha with hm|hn
    · simpa [w,hm] using hr a hm
    · simpa [w,aux a hn] using hs a hn

namespace Chunk
variable {I J K L : Multiset ℕ} {Q W : Demand}
theorem append (h : Chunk I J Q) (k : Chunk K L W) :
    Chunk (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ d t M N hm hn ex ey lo
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨b,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,y,_,p⟩ := h d t a b ha hb ea eb lo
  obtain ⟨hi,mh,z,hz,q⟩ := k d t c e hc he ec ee mid
  refine ⟨hi,lm.trans mh,z,hz,?_⟩
  intro x
  obtain ⟨T,R,r,s,u,nd,bR,hr,hs,hT⟩ := p x
  obtain ⟨U,S,r',s',u',nd',bS,hr',hs',hU⟩ := q y
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem map_list (l : List ℕ) : univ.val.map l.get = (l : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  change ((List.map l.get (List.finRange l.length) : List ℕ) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem close {x y : ℕ} (h : Chunk (x ::ₘ I) (y ::ₘ J) Q) (hq : (x,y) ∈ Q) : P x y I J := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (map_list _).trans (Multiset.coe_toList _)
  obtain ⟨_,_,a,ha,g⟩ := h d t univ.val univ.val univ.nodup univ.nodup ed et 0
  obtain ⟨T,R,r,s,run,nd,_,hr,hs,c⟩ := g a.swap
  rw [← a.swap_cut] at run
  have web : Web T d t := Run.web (r:=r) (s:=s) run nd (a.rim ha)
    (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j))
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  have ex : univ.val.map d = d i ::ₘ I := ed.trans (by rw [ei])
  have ey : univ.val.map t = t j ::ₘ J := et.trans (by rw [ej])
  exact ei ▸ ej ▸ web.marked touch ex ey
end Chunk
end Band
namespace Tape
omit [Fintype V] [Fintype F]
section slots
omit [DecidableEq V] [DecidableEq F]
abbrev Pin := ℕ × ℕ
structure Slot where
  white : Bool
  name : ℕ
  due : ℕ
  l : Pin
  r : Pin
  deriving DecidableEq
def Slot.flip (x : Slot) : Slot := ⟨x.white,x.name,x.due,x.r,x.l⟩
variable (v : ℕ → V) (f : ℕ → F)
def atom (x : Slot) : Boundary V F :=
  if x.white then
    ⟨0,{⟨f x.name,x.due,side (v x.l.1) (f x.name) x.l.2 true,
             side (v x.r.1) (f x.name) x.r.2 false⟩},{((v x.r.1,f x.name),x.r.2)}⟩
  else
    ⟨{⟨v x.name,x.due,side (v x.name) (f x.l.1) x.l.2 false,
             side (v x.name) (f x.r.1) x.r.2 true⟩},0,{((v x.name,f x.r.1),x.r.2)}⟩

def read : List Slot → Boundary V F
  | [] => ⟨0,0,0⟩
  | x::xs => (atom v f x).plus (read xs)
theorem plus_assoc (X Y Z : Boundary V F) :
    (X.plus Y).plus Z = X.plus (Y.plus Z) := by simp [Boundary.plus,add_assoc]
theorem plus_comm (X Y : Boundary V F) :
    X.plus Y = Y.plus X := by simp [Boundary.plus,add_comm]
theorem read_append (l m : List Slot) :
    read v f (l++m) = (read v f l).plus (read v f m) := by
  induction l with
  | nil => simp [read,Boundary.plus]
  | cons x l ih => simp [read,ih,plus_assoc]
theorem read_perm {l m : List Slot} (h : List.Perm l m) : read v f l = read v f m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [read,ih]
  | swap a b l =>
    simp only [read,← plus_assoc]
    rw [plus_comm (atom v f b)]
  | trans _ _ i j => exact i.trans j

structure New where
  white : Bool
  name : ℕ
  deg : ℕ
  p : Pin
  deriving DecidableEq
def vr (x : New) : Born V (Edge V F) :=
  if x.white then 0 else {⟨v x.name,x.deg,side (v x.name) (f x.p.1) x.p.2 false⟩}
def fr (x : New) : Born F (Edge V F) :=
  if x.white then {⟨f x.name,x.deg,side (v x.p.1) (f x.name) x.p.2 true⟩} else 0
abbrev Ticket := ℕ × ℕ × ℕ
def entry (x : Ticket) : Key V F := ((v x.1,f x.2.1),x.2.2)

end slots
variable (v : ℕ → V) (f : ℕ → F)
section
def Realize (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∃ T, Run T (read v f l) (read v f m) (bag b (vr v f)) (bag b (fr v f))
    ((r.map (entry v f) : List (Key V F)) : Multiset _)
theorem Realize.nil (l : List Slot) : Realize v f l l [] [] :=
  ⟨[],by simpa [bag] using Run.idle (read v f l)⟩
variable {v f} {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Realize.append (h : Realize v f l m b r) (k : Realize v f m n d s) :
    Realize v f l n (b++d) (r++s) := by
  obtain ⟨T,h⟩ := h
  obtain ⟨U,k⟩ := k
  exact ⟨T++U,by simpa only [bag_append,List.map_append,Multiset.coe_add] using h.append k⟩
theorem Realize.frame (h : Realize v f l m b r) (z : List Slot) :
    Realize v f (l++z) (m++z) b r := by
  obtain ⟨T,h⟩ := h
  exact ⟨T,by rw [read_append,read_append]; exact h.frame _⟩
theorem Realize.perm {l' m' : List Slot} (h : Realize v f l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Realize v f l' m' b r := by
  unfold Realize at *
  rwa [← read_perm v f i,← read_perm v f j]
end
theorem coe_push {α : Type} (a : α) (l : List α) :
    ((a::l : List α) : Multiset α) = {a} + (l : Multiset α) := by simp
theorem coe_empty {α : Type} : (([] : List α) : Multiset α) = 0 := rfl
theorem Realize.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩] [(x,i,s),(y,i,t),(y,j,u)] := by
  have h := (Run.black1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(y,i,t)] := by
  have h := (Run.black2 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin)  :
    Realize v f [⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩]
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩]
      [] [(x,i,s)] := by
  have h := (Run.black3 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 false) n1 (side (v e1.1) (f i) e1.2 false)).frame ⟨0,0,{((v e1.1,f i),e1.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,true) (t,false) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ)  :
    Realize v f [⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩]
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩]
      [⟨true,i,n1 + 1,(x,s)⟩] [(x,i,s),(x,i,t)] := by
  have h := (Run.blackDigon (v x) (f i) (f j) s t u w n0 n1)
  refine ⟨[square (v x) (v x) (f i) (f j) (s,true) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩]
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩] [(y,i,t),(y,j,u),(x,j,w)] := by
  have h := (Run.white1 (v x) (v y) (f i) (f j) s t u w n0 (side (v x) (f e0.1) e0.2 true) n1 (side (v e1.1) (f i) e1.2 true) n2 n3).frame ⟨0,0,{((v x,f e0.1),e0.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,true)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,j,u)] := by
  have h := (Run.white2 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 n3 (side (v e3.1) (f j) e3.2 false)).frame ⟨0,0,{((v e3.1,f j),e3.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin)  :
    Realize v f [⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩]
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩]
      [] [(y,i,t)] := by
  have h := (Run.white3 (v x) (v y) (f i) (f j) s t u w n1 (side (v e1.1) (f i) e1.2 true) n2 (side (v y) (f e2.1) e2.2 true)).frame ⟨0,0,{((v y,f e2.1),e2.2)}⟩
  refine ⟨[square (v x) (v y) (f i) (f j) (s,false) (t,true) (u,false) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
theorem Realize.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ)  :
    Realize v f [⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩]
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩]
      [⟨false,y,n2 + 1,(i,t)⟩] [(y,i,t),(y,i,u)] := by
  have h := (Run.whiteDigon (v x) (v y) (f i) s t u w n1 n2)
  refine ⟨[square (v x) (v y) (f i) (f i) (s,false) (t,true) (u,true) (w,false)],?_⟩
  simpa only [read,atom,Boundary.plus,bag,vr,fr,entry,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,coe_push,coe_empty,if_true,Bool.false_eq_true,if_false,side,add_zero,zero_add,
    Key,add_comm,add_left_comm,add_assoc] using! h
section
omit [DecidableEq V] [DecidableEq F]
def Slot.rekey (σ : ℕ → ℕ) (a : Slot) : Slot :=
  ⟨a.white,a.name,a.due,(a.l.1,σ a.l.2),(a.r.1,σ a.r.2)⟩
def New.rekey (σ : ℕ → ℕ) (a : New) : New :=
  ⟨a.white,a.name,a.deg,(a.p.1,σ a.p.2)⟩
def reissue (σ : ℕ → ℕ) (a : Ticket) : Ticket := (a.1,a.2.1,σ a.2.2)
def Sound (l m : List Slot) (b : List New) (r : List Ticket) : Prop :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ),
    Realize v f (l.map (Slot.rekey σ)) (m.map (Slot.rekey σ)) (b.map (New.rekey σ)) (r.map (reissue σ))
variable {l m n : List Slot} {b d : List New} {r s : List Ticket}
theorem Sound.nil (l : List Slot) : Sound l l [] [] :=
  fun _ _ [_] [_] _ _ _ => Realize.nil _ _ _
theorem Sound.append (h : Sound l m b r) (k : Sound m n d s) :
    Sound l n (b++d) (r++s) := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).append (k V F v f σ)
theorem Sound.frame (h : Sound l m b r) (z : List Slot) :
    Sound (l++z) (m++z) b r := by
  intro V F _ _ v f σ
  rw [List.map_append,List.map_append]
  exact (h V F v f σ).frame _
theorem Sound.perm {l' m' : List Slot} (h : Sound l m b r)
    (i : List.Perm l l') (j : List.Perm m m') : Sound l' m' b r :=
  fun V F [_] [_] v f σ => (h V F v f σ).perm (i.map _) (j.map _)
end
abbrev Label := Bool × ℕ
abbrev Shift := Label → ℕ
def Slot.raiseBy (d : Shift) (s : Slot) : Slot :=
  ⟨s.white,s.name,d (s.white,s.name) + s.due,s.l,s.r⟩
def New.raiseBy (d : Shift) (b : New) : New :=
  ⟨b.white,b.name,d (b.white,b.name) + b.deg,b.p⟩
def CanRaise (l m : List Slot) (B : List New) (R : List Ticket) (closed : List Label) :=
  ∀ d : Shift, (∀ i ∈ closed, d i = 0) →
    Sound (l.map (Slot.raiseBy d)) (m.map (Slot.raiseBy d)) (B.map (New.raiseBy d)) R
structure Act where
  src : List Slot
  dst : List Slot
  add : List New
  emit : List Ticket
  legal : Sound src dst add emit
  done : List Label
  lift : CanRaise src dst add emit done
structure Result where
  dst : List Slot
  add : List New
  emit : List Ticket
  done : List Label
  deriving DecidableEq
def Act.black1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨true,i,n1 + 1,(x,s)⟩,⟨false,y,n2 + 1,(i,t)⟩], [(x,i,s),(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 n3 (e3.1,σ e3.2), [], by
     intro d _
     exact fun _ _ [_] [_] v f σ => Realize.black1 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (d (false,y) + n2) (d (true,j) + n3) (e3.1,σ e3.2)⟩
def Act.black2 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 n2 (e2.1,σ e2.2), [(true,j)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.black2 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (d (false,y) + n2) (e2.1,σ e2.2)⟩
def Act.black3 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) : Act :=
  ⟨[⟨false,x,n0 + 1,e0,(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,1,(j,u),(i,t)⟩,⟨true,i,n1 + 1,(y,t),e1⟩],
      [⟨false,x,n0,e0,(i,s)⟩,⟨true,i,n1,(x,s),e1⟩],
      [], [(x,i,s)],
   fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2), [(true,j), (false,y)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     have kill1 := hd (false,y) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,kill0,kill1]
     exact fun _ _ [_] [_] v f σ => Realize.black3 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (e1.1,σ e1.2)⟩
def Act.blackDigon (x i j s t u w : ℕ) (n0 : ℕ) (n1 : ℕ) : Act :=
  ⟨[⟨false,x,n0 + 2,(j,u),(j,w)⟩,⟨true,j,1,(x,w),(x,u)⟩],
      [⟨false,x,n0,(i,t),(i,s)⟩,⟨true,i,n1,(x,s),(x,t)⟩],
      [⟨true,i,n1 + 1,(x,s)⟩], [(x,i,s),(x,i,t)],
   fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) n0 n1, [(true,j)], by
     intro d hd
     have kill0 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.blackDigon v f x i j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (d (true,i) + n1)⟩
def Act.white1 (x i y j s t u w : ℕ) (n0 : ℕ) (e0 : Pin) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,n0 + 1,(i,s),e0⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),(x,w)⟩,⟨false,x,n0,(j,w),e0⟩],
      [⟨false,y,n2 + 1,(i,t)⟩,⟨true,j,n3 + 1,(y,u)⟩], [(y,i,t),(y,j,u),(x,j,w)],
   fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) n0 (e0.1,σ e0.2) n1 (e1.1,σ e1.2) n2 n3, [], by
     intro d _
     exact fun _ _ [_] [_] v f σ => Realize.white1 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (false,x) + n0) (e0.1,σ e0.2) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (d (true,j) + n3)⟩
def Act.white2 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (n3 : ℕ) (e3 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,n3 + 1,(x,w),e3⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),(j,u)⟩,⟨true,j,n3,(y,u),e3⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,j,u)],
   fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 n3 (e3.1,σ e3.2), [(false,x)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.white2 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (d (true,j) + n3) (e3.1,σ e3.2)⟩
def Act.white3 (x i y j s t u w : ℕ) (n1 : ℕ) (e1 : Pin) (n2 : ℕ) (e2 : Pin) : Act :=
  ⟨[⟨true,i,n1 + 1,e1,(x,s)⟩,⟨false,x,1,(i,s),(j,w)⟩,⟨true,j,1,(x,w),(y,u)⟩,⟨false,y,n2 + 1,(j,u),e2⟩],
      [⟨true,i,n1,e1,(y,t)⟩,⟨false,y,n2,(i,t),e2⟩],
      [], [(y,i,t)],
   fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) n1 (e1.1,σ e1.2) n2 (e2.1,σ e2.2), [(false,x), (true,j)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     have kill1 := hd (true,j) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,kill0,kill1]
     exact fun _ _ [_] [_] v f σ => Realize.white3 v f x i y j (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (e1.1,σ e1.2) (d (false,y) + n2) (e2.1,σ e2.2)⟩
def Act.whiteDigon (x i y s t u w : ℕ) (n1 : ℕ) (n2 : ℕ) : Act :=
  ⟨[⟨true,i,n1 + 2,(x,w),(x,s)⟩,⟨false,x,1,(i,s),(i,w)⟩],
      [⟨true,i,n1,(y,u),(y,t)⟩,⟨false,y,n2,(i,t),(i,u)⟩],
      [⟨false,y,n2 + 1,(i,t)⟩], [(y,i,t),(y,i,u)],
   fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) n1 n2, [(false,x)], by
     intro d hd
     have kill0 := hd (false,x) (by simp)
     simp only [List.map_cons,List.map_nil,Slot.raiseBy,New.raiseBy,kill0]
     exact fun _ _ [_] [_] v f σ => Realize.whiteDigon v f x i y (σ s) (σ t) (σ u) (σ w) (d (true,i) + n1) (d (false,y) + n2)⟩
end Tape
omit [Fintype V] [Fintype F] in
theorem Run.touch {T : List (Tile V F)} {X : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X X.reflect B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hb : bag T Tile.ports = pairs R := add_right_cancel h.balance
  have hm : (k,true) ∈ bag T Tile.ports := by
    rw [hb]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))
  obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
  obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
  exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
omit [Fintype V] [Fintype F] in
theorem Run.open_touch {T : List (Tile V F)} {X Y : Boundary V F} {B : Born V (Edge V F)}
    {D : Born F (Edge V F)} {R : Multiset (Key V F)}
    (h : Run T X Y B D R) {k : Key V F} (hk : k ∈ R) :
    Touch T k.1.1 k.1.2 := by
  have hm : (k,true) ∈ bag T Tile.ports + tag false Y.keys := by
    rw [h.balance]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨k,hk,rfl⟩))))
  rcases Multiset.mem_add.mp hm with hm|hm
  · obtain ⟨q,hq,he⟩ := (bag_mem ..).mp hm
    obtain ⟨p,_,e⟩ := Multiset.mem_map.mp he
    exact ⟨q,hq,p.1,p.2,congrArg (fun a => a.1.1.1) e,congrArg (fun a => a.1.1.2) e⟩
  · simp [tag] at hm
namespace Tape
open Band
omit [Fintype V] [Fintype F]
theorem allocate (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    (B : List New) (e : M.map d = (B.map New.deg : Multiset ℕ)) :
    ∃ g : A → New, M.map g = (B : Multiset New) ∧ ∀ a ∈ M, (g a).deg = d a := by
  induction B generalizing M with
  | nil =>
    have h := congrArg Multiset.card e
    simp at h
    subst M
    exact ⟨fun _ => ⟨false,0,0,(0,0)⟩,by simp,by simp⟩
  | cons x xs ih =>
    change M.map d = x.deg ::ₘ (xs.map New.deg : Multiset ℕ) at e
    obtain ⟨a,ha,ea,rest⟩ := (Multiset.map_eq_cons ..).mpr e
    obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.erase_cons_head] at rest
    obtain ⟨ne,nd⟩ := Multiset.nodup_cons.mp nd
    obtain ⟨f,ef,hf⟩ := ih nd rest
    let g := fun i => if i = a then x else f i
    have gl (i) (hi : i ∈ l) : g i = f i := by
      exact if_neg (by rintro rfl; contradiction)
    refine ⟨g,?_,?_⟩
    · rw [Multiset.map_cons,Multiset.map_congr (s:=l) rfl gl,ef]
      rw [show g a = x from if_pos rfl]; rfl
    · intro i hi
      rcases Multiset.mem_cons.mp hi with rfl|hi
      · simp [g,ea]
      · rw [gl _ hi]; exact hf _ hi

theorem choose_names (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    {B : List New} (e : M.map d = (B.map New.deg : Multiset ℕ))
    (nz : B ≠ []) (uniq : (B.map New.name).Nodup) (pos : 0 ∉ B.map New.name) :
    ∃ (g : A → New) (v : ℕ → A), M.map g = (B : Multiset New) ∧
      ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ v (g i).name = i := by
  classical
  obtain ⟨g,hg,hd⟩ := allocate d nd B e
  have ne : M ≠ 0 := by
    intro h
    rw [h,Multiset.map_zero] at hg
    exact nz (by simpa using hg.symm)
  obtain ⟨a,_⟩ := Multiset.exists_mem_of_ne_zero ne
  let u := fun i => (g i).name
  have ec : M.map u = (B.map New.name : Multiset ℕ) := by
    change M.map u = (B : Multiset New).map New.name
    rw [← hg,Multiset.map_map]; rfl
  have hn : (M.map u).Nodup := by rw [ec]; exact Multiset.coe_nodup.mpr uniq
  have ni : 0 ∉ M.map u := by rw [ec]; exact pos
  have inv (j : ℕ) : ∃ b, ∀ i ∈ M, u i = j → b = i := by
    by_cases h : ∃ i ∈ M, u i = j
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun k hk ek => (Multiset.nodup_map_iff_inj_on nd).mp hn _ hi _ hk ek.symm⟩
    · exact ⟨a,fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  choose v hv using inv
  exact ⟨g,v,hg,fun i hi => ⟨hd _ hi,fun e => ni (Multiset.mem_map.mpr ⟨i,hi,e⟩),hv _ i hi rfl⟩⟩
section
omit [DecidableEq V] [DecidableEq F]
def blacks (B : List New) := B.filter fun b => !b.white
def whites (B : List New) := B.filter New.white
def numbers (R : List Ticket) := R.map fun e => e.2.2
def cc (x y s t : ℕ) : List Slot :=
  [⟨false,x,2,(y,t),(y,s)⟩,⟨true,y,2,(x,s),(x,t)⟩]
variable (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ)
theorem read_cc (x y s t : ℕ) :
    read v f ((cc x y s t).map (Slot.rekey σ)) =
      (Gate.mk (v x) (f y) (σ s) (σ t)).cut := by
  simp [read,cc,Slot.rekey,atom,Boundary.plus,Gate.cut]
def stampV (a : New) : Birth V (Edge V F) :=
  ⟨v a.name,a.deg,side (v a.name) (f a.p.1) (σ a.p.2) false⟩
def stampF (a : New) : Birth F (Edge V F) :=
  ⟨f a.name,a.deg,side (v a.p.1) (f a.name) (σ a.p.2) true⟩
theorem hereV (B : List New) :
    bag (B.map (New.rekey σ)) (vr v f) = (blacks B : Multiset New).map (stampV v f σ) := by
  induction B with
  | nil => simp [bag,blacks]
  | cons a l ih =>
    simp only [bag,blacks] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,vr,h,coe_push,stampV,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampV]
theorem hereF (B : List New) :
    bag (B.map (New.rekey σ)) (fr v f) = (whites B : Multiset New).map (stampF v f σ) := by
  induction B with
  | nil => simp [bag,whites]
  | cons a l ih =>
    simp only [bag,whites] at ih ⊢
    cases h : a.white <;> simp only [List.filter_cons,New.rekey,fr,h,coe_push,stampF,List.map_cons, List.sum_cons, Multiset.map_add, Multiset.map_singleton, Bool.false_eq_true,if_false,if_true] <;>
      simp only [zero_add,ih,stampF]
end
omit [DecidableEq A] in
theorem dispatch {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i)
    (p : New → E) (id : E → A) (hp : ∀ a, id (p a) = u a.name) :
    ∃ r : A → E, (l : Multiset New).map (fun a => Birth.mk (u a.name) a.deg (p a)) =
      M.map (anchor d r) ∧ ∀ i ∈ M, id (r i) = i := by
  refine ⟨p ∘ g,?_,fun i hi => (hp _).trans (he i hi).2⟩
  rw [← hg,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i hi
  simp only [Function.comp_apply,anchor,(he i hi).1,(he i hi).2]
omit [DecidableEq A] in
theorem lookup {l : List New} {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (hg : M.map g = (l : Multiset New))
    (he : ∀ i ∈ M, (g i).deg = d i ∧ u (g i).name = i) (a : New) (ha : a ∈ l) :
    d (u a.name) = a.deg := by
  have h : a ∈ M.map g := hg.symm ▸ (show a ∈ (l : Multiset New) from ha)
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  rw [(he i hi).2,(he i hi).1]
omit [DecidableEq A] in
theorem refill {M : Multiset A} {g : A → New} {u : ℕ → A}
    {d : A → ℕ} (he : ∀ i ∈ M, (g i).deg = d i ∧ (g i).name ≠ 0 ∧ u (g i).name = i)
    (a : A) :
    ∀ i ∈ M, (g i).deg = d i ∧ (fun n => if n = 0 then a else u n) (g i).name = i :=
  fun i hi => ⟨(he i hi).1,by simp [(he i hi).2.1,(he i hi).2.2]⟩
section
omit [DecidableEq V] [DecidableEq F]
def rebase (lo s t i : ℕ) := if i = 0 then s else if i = 1 then t else lo + i

theorem issues (v : ℕ → V) (f : ℕ → F)
    (lo s t : ℕ) {R : List Ticket} (nd : (numbers R).Nodup) (nz : ∀ i ∈ numbers R, 2 ≤ i) :
    let S := (((R.map (reissue (rebase lo s t))).map (entry v f)) : Multiset (Key V F))
    S.Nodup ∧ ∀ k ∈ S, lo ≤ k.2 ∧ k.2 < lo + (numbers R).sum + 1 := by
  intro S
  have eq : S.map Prod.snd = ((numbers R).map (fun i => lo+i) : Multiset ℕ) := by
    change ((R.map (reissue (rebase lo s t))).map (entry v f) |>.map Prod.snd : Multiset ℕ) = _
    simp only [numbers,List.map_map]
    apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
    apply List.map_congr_left
    intro k hk
    have n := nz k.2.2 (List.mem_map.mpr ⟨k,hk,rfl⟩)
    simp [entry,reissue,rebase,show k.2.2 ≠ 0 by omega,show k.2.2 ≠ 1 by omega]
  constructor
  · apply Multiset.Nodup.of_map Prod.snd
    rw [eq]
    exact Multiset.coe_nodup.mpr (nd.map (fun _ _ h => Nat.add_left_cancel h))
  · intro k hk
    have := Multiset.mem_map.mpr (show ∃ a ∈ S, Prod.snd a = k.2 from ⟨k,hk,rfl⟩)
    rw [eq] at this
    obtain ⟨i,hi,e⟩ := List.mem_map.mp this
    have h : i ≤ (numbers R).sum := Multiset.le_sum_of_mem (show i ∈ (numbers R : Multiset ℕ) from hi)
    omega

def evidence (B : List New) (R : List Ticket) (p : ℕ × ℕ) :=
  ∃ a ∈ blacks B, ∃ b ∈ whites B, a.deg = p.1 ∧ b.deg = p.2 ∧
    ∃ e ∈ R, e.1 = a.name ∧ e.2.1 = b.name
end
def ready (B : List New) (R : List Ticket) :=
  blacks B ≠ [] ∧ whites B ≠ [] ∧
  ((blacks B).map New.name).Nodup ∧ 0 ∉ (blacks B).map New.name ∧
  ((whites B).map New.name).Nodup ∧ 0 ∉ (whites B).map New.name ∧
  (numbers R).Nodup ∧ ∀ i ∈ numbers R, 2 ≤ i

theorem realizeCC {B : List New} {R : List Ticket} {x y s t : ℕ} {Q : Demand}
    (h : Sound (cc 0 0 0 1) (cc x y s t) B R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : 2 ≤ s) (ht : 2 ≤ t) (st : s ≠ t)
    (valid : ready B R) (marks : ∀ p ∈ Q, evidence B R p) :
    Chunk ((blacks B).map New.deg : Multiset ℕ) ((whites B).map New.deg : Multiset ℕ) Q := by
  intro V F _ _ d u M N nm nn em en lo
  obtain ⟨b,w,bn,bp,wn,wp,rn,rp⟩ := valid
  obtain ⟨g,v,hg,eg⟩ := choose_names d nm em b bn bp
  obtain ⟨j,f,hj,ej⟩ := choose_names u nn en w wn wp
  let out : Gate V F := ⟨v x,f y,lo+s,lo+t⟩
  refine ⟨lo + (numbers R).sum + 1,by omega,out,fun eq => st (Nat.add_left_cancel eq),?_⟩
  intro a
  let V' := fun i => if i = 0 then a.x else v i
  let F' := fun i => if i = 0 then a.y else f i
  let σ := rebase lo a.s a.t
  obtain ⟨T,run⟩ := h V F V' F' σ
  rw [read_cc,read_cc,hereV,hereF] at run
  have ein : Gate.mk (V' 0) (F' 0) (σ 0) (σ 1) = a := rfl
  have eout : Gate.mk (V' x) (F' y) (σ s) (σ t) = out := by
    simp [V',F',hx,hy,σ,rebase,out,show s ≠ 0 by omega,show t ≠ 0 by omega,
      show s ≠ 1 by omega,show t ≠ 1 by omega]
  rw [ein,eout] at run
  have rv := refill eg a.x
  have sf := refill ej a.y
  obtain ⟨r,er,hr⟩ := dispatch (u:=V') hg rv (fun b => (stampV V' F' σ b).root)
    (fun e => e.1.1.1) (fun _ => rfl)
  obtain ⟨z,ez,hz⟩ := dispatch (u:=F') hj sf (fun b => (stampF V' F' σ b).root)
    (fun e => e.1.1.2) (fun _ => rfl)
  change (blacks B : Multiset New).map (stampV V' F' σ) = _ at er
  change (whites B : Multiset New).map (stampF V' F' σ) = _ at ez
  rw [er,ez] at run
  obtain ⟨nd,limit⟩ := issues V' F' lo a.s a.t rn rp
  refine ⟨T,_,r,z,run,nd,limit,hr,hz,?_⟩
  intro p hp
  obtain ⟨l,hl,m,hm,el,em',k,hk,kl,km⟩ := marks p hp
  refine ⟨V' l.name,F' m.name,(lookup (u:=V') hg rv l hl).trans el,(lookup (u:=F') hj sf m hm).trans em',?_⟩
  rw [← kl,← km]
  exact run.open_touch (k := entry V' F' (reissue σ k))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
def guess (n x y : ℕ) (a b : Slot) (rest : List Slot) : Option Act :=
  let s := 3*n
  let t := s+1
  let u := s+2
  if x ≠ 0 ∧ y ≠ 0 then
    if a.white then
      some (Act.white1 b.name a.name n n a.r.2 s t u (b.due-1) b.r (a.due-1) a.l (x-1) (y-1))
    else
      some (Act.black1 a.name n n b.name s t u a.r.2 (a.due-1) a.l (y-1) (x-1) (b.due-1) b.r)
  else if x = 0 ∧ y = 0 then
    match rest with
    | c::d::_ =>
      if a.white then
        some (Act.white3 b.name a.name d.name c.name a.r.2 s c.r.2 b.r.2
          (a.due-1) a.l (d.due-1) d.r)
      else
        some (Act.black3 a.name d.name c.name b.name s c.r.2 b.r.2 a.r.2
          (a.due-1) a.l (d.due-1) d.r)
    | _ => none
  else if a.white then
    match rest with
    | [] => some (Act.whiteDigon b.name a.name n a.r.2 s t b.r.2 (a.due-2) (x-1))
    | c::_ => some (Act.white2 b.name a.name n c.name a.r.2 s t b.r.2
        (a.due-1) a.l (x-1) (c.due-1) c.r)
  else
    match rest with
    | [] => some (Act.blackDigon a.name n b.name s t b.r.2 a.r.2 (a.due-2) (y-1))
    | c::_ => some (Act.black2 a.name n c.name b.name s t b.r.2 a.r.2
        (a.due-1) a.l (y-1) (c.due-1) c.r)

def decode (n i : ℕ) : List Slot → Option Act
  | a::b::l => guess n (i/32%32) (i/1024) a b l
  | _ => none
def normalize (l : List Slot) :=
  match l with
  | a::_ => if a.white then l.rotate 1 else l
  | [] => []
theorem normalize_perm (l : List Slot) : List.Perm (normalize l) l := by
  cases l with
  | nil => exact List.Perm.refl _
  | cons a l =>
    simp only [normalize]
    split
    · exact List.rotate_perm _ _
    · exact List.Perm.refl _

def replay : ℕ → List Slot → List ℕ → Option Result
  | _, l, [] => some ⟨l,[],[],[]⟩
  | n, l, i :: tail =>
    let h := l.rotate (i%32)
    match decode n i h with
    | none => none
    | some q =>
      if h.take q.src.length = q.src then
        (replay (n+1) (normalize (q.dst ++ h.drop q.src.length)) tail).map fun k =>
          ⟨k.dst,q.add ++ k.add,q.emit ++ k.emit,q.done ++ k.done⟩
      else none

theorem replay_sound {n : ℕ} {l : List Slot} {p : List ℕ} {a : Result}
    (h : replay n l p = some a) : Sound l a.dst a.add a.emit := by
  induction p generalizing n l a with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst a; exact Sound.nil _
  | cons i tail ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i q _
      split at h
      · rename_i he
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        have run : Sound (q.src ++ (l.rotate (i%32)).drop q.src.length)
            (q.dst ++ (l.rotate (i%32)).drop q.src.length) q.add q.emit := Sound.frame q.legal _
        have e := List.take_append_drop q.src.length (l.rotate (i%32))
        rw [he] at e
        rw [e] at run
        exact Sound.append (Sound.perm run (List.rotate_perm ..) (normalize_perm _).symm) (ih hb)
      · contradiction

def hits (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) :=
  ∀ p ∈ Q, evidence B R p
instance (B : List New) (R : List Ticket) : Decidable (ready B R) := by unfold ready; infer_instance
instance (B : List New) (R : List Ticket) (p : ℕ × ℕ) : Decidable (evidence B R p) := by
  unfold evidence; infer_instance
instance (Q : List (ℕ × ℕ)) (B : List New) (R : List Ticket) : Decidable (hits Q B R) := by
  unfold hits; infer_instance
def accepts (I J : List ℕ) (Q : List (ℕ × ℕ)) (a : Result) :=
  match a.dst with
  | [b,c] =>
    let s := b.r.2
    let t := b.l.2
    decide (b.name ≠ 0 ∧ c.name ≠ 0 ∧ 2 ≤ s ∧ 2 ≤ t ∧ s ≠ t ∧
      [b,c] = cc b.name c.name s t ∧ ready a.add a.emit ∧
      (blacks a.add).map New.deg = I ∧ (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
  | _ => false
def check (I J : List ℕ) (Q : List (ℕ × ℕ)) (p : List ℕ) :=
  (replay 1 (cc 0 0 0 1) p).any (accepts I J Q)
theorem check_sound {I J : List ℕ} {Q : List (ℕ × ℕ)} (p : List ℕ)
    (h : check I J Q p = true) : Chunk I J {q | q ∈ Q} := by
  unfold check at h
  cases e : replay 1 (cc 0 0 0 1) p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change accepts I J Q a = true at h
    unfold accepts at h
    split at h
    · rename_i b c l
      obtain ⟨hb,hc,hs,ht,st,eq,hv,hi,hj,hm⟩ := of_decide_eq_true h
      rw [l,eq] at run
      rw [← hi,← hj]
      intro V F _ _ d t
      exact realizeCC (Q:={q | q ∈ Q}) run hb hc hs ht st hv hm d t
    · contradiction
theorem boost {n : ℕ} {l : List Slot} {p : List ℕ} {a : Result}
    (h : replay n l p = some a) : CanRaise l a.dst a.add a.emit a.done := by
  induction p generalizing n l a with
  | nil =>
    simp only [replay,Option.some.injEq] at h
    subst a
    exact fun _ _ => Sound.nil _
  | cons i tail ih =>
    rw [replay] at h
    split at h
    · contradiction
    · rename_i q _
      split at h
      · rename_i he
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
        intro d hd
        have qh := q.lift d (fun j hj => hd j (List.mem_append_left _ hj))
        have bh := ih hb d (fun j hj => hd j (List.mem_append_right _ hj))
        let z := (l.rotate (i%32)).drop q.src.length
        have run := qh.frame (z.map (Slot.raiseBy d))
        rw [← List.map_append,← List.map_append] at run
        have e : q.src ++ z = l.rotate (i%32) := by
          rw [← he]
          exact List.take_append_drop ..
        rw [e] at run
        simp only [List.map_append]
        exact Sound.append (Sound.perm run ((List.rotate_perm ..).map _)
          ((normalize_perm _).symm.map _)) bh
      · contradiction
structure Env (V F : Type) where
  v : ℕ → V
  f : ℕ → F
  tag : ℕ → ℕ
def Env.cut (a : Env V F) (l : List Slot) :=
  read a.v a.f (l.map (Slot.rekey a.tag))

abbrev Distinct (t : ℕ → ℕ) := ∀ i < 8, ∀ j < 8, t i = t j → i = j

def Span (l m : List Slot) (strong : Bool) (I J : Multiset ℕ) (Q : Demand) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ lo : ℕ, ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Env V F,
    ∀ a : Env V F, ∃ z : Env V F, (strong → z = y ∧ Distinct z.tag) ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T (a.cut l) (z.cut m) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q

namespace Span
variable {l m n : List Slot} {I J K L : Multiset ℕ} {Q W : Demand} {strong b : Bool}

theorem append (h : Span l m b I J Q) (k : Span m n strong K L W) :
    Span l n strong (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ _ _ d t M N hm hn ex ey lo
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,_,s1⟩ := h V F d t a p ha hb ea eb lo
  obtain ⟨hi,mh,z,s2⟩ := k V F d t c e hc he ec ee mid
  refine ⟨hi,lm.trans mh,z,?_⟩
  intro x
  obtain ⟨y,_,T,R,r,s,u,nd,bR,hr,hs,hT⟩ := s1 x
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',hU⟩ := s2 y
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨w,hw,T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem empty (l : List Slot) : Span l l false 0 0 ∅ := by
  intro V F _ _ v f d t M N _ _ ex ey lo
  have cm := congrArg Multiset.card ex
  have cn := congrArg Multiset.card ey
  simp at cm cn
  subst M N
  let i := Classical.choice v
  let j := Classical.choice f
  exact ⟨lo,le_rfl,⟨fun _ => i,fun _ => j,id⟩,fun x =>
    ⟨x,by simp,[],0,fun _ => side i j lo true,fun _ => side i j lo true,
      by simpa using Run.idle (x.cut l),by simp,by simp,by simp,by simp,by simp [Covers]⟩⟩

def Closing (l m : List Slot) :=
  ∀ {V F : Type} (z : Env V F), Distinct z.tag →
    ∃ a : Env V F, (a.cut l).reflect = z.cut m ∧ Rim (a.cut l).row (a.cut l).col

theorem finish {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m) :
    ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (_ : DecidableEq V) (_ : DecidableEq F)
      (T : List (Tile V F)) (d : V → ℕ) (u : F → ℕ),
      Web T d u ∧ univ.val.map d = x ::ₘ I ∧ univ.val.map u = y ::ₘ J ∧ Covers T d u Q := by
  let d := (x ::ₘ I).toList.get
  let t := (y ::ₘ J).toList.get
  have ed : univ.val.map d = x ::ₘ I := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have et : univ.val.map t = y ::ₘ J := (Chunk.map_list _).trans (Multiset.coe_toList _)
  have vx : Nonempty (Fin (x ::ₘ I).toList.length) := ⟨⟨0,by simp⟩⟩
  have fy : Nonempty (Fin (y ::ₘ J).toList.length) := ⟨⟨0,by simp⟩⟩
  obtain ⟨_,_,z,g⟩ := h _ _ d t univ.val univ.val univ.nodup univ.nodup ed et 0
  obtain ⟨w,hw,_⟩ := g z
  obtain ⟨rfl,inj⟩ := hw rfl
  obtain ⟨a,ea,rim⟩ := hc w inj
  obtain ⟨u,hu,T,R,r,s,run,nd,_,hr,hs,c⟩ := g a
  rw [(hu rfl).1,← ea] at run
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,T,d,t,
    Run.web (r:=r) (s:=s) run nd rim (fun i => hr i (mem_univ i)) (fun j => hs j (mem_univ j)),ed,et,c⟩
end Span
namespace Span
variable {l m : List Slot} {I J : Multiset ℕ} {Q : Demand}
theorem marked {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m)
    (hq : (x,y) ∈ Q) : P x y I J := by
  obtain ⟨V,F,_,_,_,_,T,d,t,web,ed,et,c⟩ := h.finish hc
  obtain ⟨i,j,ei,ej,touch⟩ := c _ hq
  change d i = x at ei
  change t j = y at ej
  subst x y
  exact web.marked touch ed et

theorem uniform {x y : ℕ} (h : Span l m true (x ::ₘ I) (y ::ₘ J) Q) (hc : Closing l m)
    (hx : 0 < x) (hy : ∀ j ∈ J, j = y) : P x y I J := by
  obtain ⟨V,F,_,_,_,_,T,d,t,web,ed,et,_⟩ := h.finish hc
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (ed.symm ▸ Multiset.mem_cons_self x I :
    x ∈ univ.val.map d)
  have pos := web.degree.1 i
  have ex : ∃ q ∈ board T, ∃ b, q.1 b = i := by
    by_contra e
    have ze : ((board T).map fun q => wt q.1 i).sum = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact show wt q.1 i = 0 by
        simp [wt,show q.1 false ≠ i from fun a => e ⟨q,hq,false,a⟩,
          show q.1 true ≠ i from fun a => e ⟨q,hq,true,a⟩]
    omega
  obtain ⟨q,hq,b,hb⟩ := ex
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  let j := p.rect.2 false
  have e : t j = y := by
    have hj : t j ∈ univ.val.map t := Multiset.mem_map.mpr ⟨j,mem_univ _,rfl⟩
    rw [et] at hj
    exact (Multiset.mem_cons.mp hj).elim id (hy _)
  subst y
  exact web.marked ⟨p,hp,b,false,hb,rfl⟩ ed et
end Span
theorem reserve [Nonempty A] (d : A → ℕ) {M : Multiset A} (nd : M.Nodup)
    {B : List New} (e : M.map d = (B.map New.deg : Multiset ℕ))
    (uniq : (B.map New.name).Nodup) (pos : ∀ i ∈ B.map New.name, 32 ≤ i) :
    ∃ (g : A → New) (v : ℕ → A), M.map g = (B : Multiset New) ∧
      ∀ i ∈ M, (g i).deg = d i ∧ 32 ≤ (g i).name ∧ v (g i).name = i := by
  classical
  obtain ⟨g,hg,hd⟩ := allocate d nd B e
  obtain ⟨a⟩ := ‹Nonempty A›
  let u := fun i => (g i).name
  have ec : M.map u = (B.map New.name : Multiset ℕ) := by
    change M.map u = (B : Multiset New).map New.name
    rw [← hg,Multiset.map_map]; rfl
  have hn : (M.map u).Nodup := by rw [ec]; exact Multiset.coe_nodup.mpr uniq
  have ni : ∀ i ∈ M.map u, 32 ≤ i := by rw [ec]; exact pos
  have inv (j : ℕ) : ∃ b, ∀ i ∈ M, u i = j → b = i := by
    by_cases h : ∃ i ∈ M, u i = j
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨i,fun k hk ek => (Multiset.nodup_map_iff_inj_on nd).mp hn _ hi _ hk ek.symm⟩
    · exact ⟨a,fun i hi e => False.elim (h ⟨i,hi,e⟩)⟩
  choose v hv using inv
  exact ⟨g,v,hg,fun i hi => ⟨hd _ hi,ni _ (Multiset.mem_map.mpr ⟨i,hi,rfl⟩),hv _ i hi rfl⟩⟩
omit [DecidableEq V] [DecidableEq F] in
theorem batch (v : ℕ → V) (f : ℕ → F)
    (lo : ℕ) (σ : ℕ → ℕ) {R : List Ticket} (nd : (numbers R).Nodup) (nz : ∀ i ∈ numbers R, 32 ≤ i) :
    let S := (((R.map (reissue (fun i => if i < 32 then σ i else lo + i))).map (entry v f)) : Multiset (Key V F))
    S.Nodup ∧ ∀ k ∈ S, lo ≤ k.2 ∧ k.2 < lo + (numbers R).sum + 1 := by
  intro S
  have eq : S.map Prod.snd = ((numbers R).map (fun i => lo+i) : Multiset ℕ) := by
    change ((R.map (reissue (fun i => if i < 32 then σ i else lo + i))).map (entry v f) |>.map Prod.snd : Multiset ℕ) = _
    simp only [numbers,List.map_map]
    apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
    apply List.map_congr_left
    intro k hk
    have n := nz k.2.2 (List.mem_map.mpr ⟨k,hk,rfl⟩)
    simp [entry,reissue,show ¬k.2.2 < 32 by omega]
  constructor
  · apply Multiset.Nodup.of_map Prod.snd
    rw [eq]
    exact Multiset.coe_nodup.mpr (nd.map (fun _ _ h => Nat.add_left_cancel h))
  · intro k hk
    have := Multiset.mem_map.mpr (show ∃ a ∈ S, Prod.snd a = k.2 from ⟨k,hk,rfl⟩)
    rw [eq] at this
    obtain ⟨i,hi,e⟩ := List.mem_map.mp this
    have h : i ≤ (numbers R).sum := Multiset.le_sum_of_mem (show i ∈ (numbers R : Multiset ℕ) from hi)
    omega

section
omit [DecidableEq V] [DecidableEq F]
abbrev Change := Env ℕ ℕ
def Slot.sub (u : Change) (x : Slot) : Slot :=
  if x.white then
    ⟨true,u.f x.name,x.due,(u.v x.l.1,u.tag x.l.2),(u.v x.r.1,u.tag x.r.2)⟩
  else
    ⟨false,u.v x.name,x.due,(u.f x.l.1,u.tag x.l.2),(u.f x.r.1,u.tag x.r.2)⟩
def Env.comp (a : Env V F) (u : Change) : Env V F := ⟨a.v ∘ u.v,a.f ∘ u.f,a.tag ∘ u.tag⟩
theorem Env.sub (a : Env V F) (u : Change) (l : List Slot) :
    a.cut (l.map (Slot.sub u)) = (a.comp u).cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Env.cut at *
    cases e : x.white <;> simp only [List.map_cons,read,ih,Slot.sub,e,if_true,Bool.false_eq_true,if_false]
    all_goals congr 1; simp [atom,Slot.rekey,e,comp]

def Env.fill (a b : Env V F) : Env V F :=
  ⟨fun i => if i < 32 then a.v i else b.v i,fun i => if i < 32 then a.f i else b.f i,
    fun i => if i < 32 then a.tag i else b.tag i⟩

abbrev Below (x : Slot) := x.name < 32 ∧ x.l.1 < 32 ∧ x.l.2 < 32 ∧ x.r.1 < 32 ∧ x.r.2 < 32
abbrev Above (x : Slot) := 32 ≤ x.name ∧ 32 ≤ x.l.1 ∧ 32 ≤ x.l.2 ∧ 32 ≤ x.r.1 ∧ 32 ≤ x.r.2

theorem Env.below (a b : Env V F) {l : List Slot} (h : ∀ x ∈ l, Below x) :
    (a.fill b).cut l = a.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := h _ List.mem_cons_self
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases e : x.white <;> simp [atom,Slot.rekey,fill,e,hn,hl,hl',hr,hr']

theorem Env.above (a b : Env V F) {l : List Slot} (h : ∀ x ∈ l, Above x) :
    (a.fill b).cut l = b.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := h _ List.mem_cons_self
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases e : x.white <;> simp [atom,Slot.rekey,fill,e,not_lt_of_ge hn,not_lt_of_ge hl,not_lt_of_ge hl',
      not_lt_of_ge hr,not_lt_of_ge hr']
end
def ring2 (a b : ℕ) : List Slot :=
  [⟨false,0,a,(1,1),(1,0)⟩,⟨true,1,b,(0,0),(0,1)⟩]
def ring4 (a b c d : ℕ) : List Slot :=
  [⟨false,0,a,(3,3),(1,0)⟩,⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,⟨true,3,d,(2,2),(0,3)⟩]
theorem close2 (a b : ℕ) : Span.Closing (ring2 a b) (ring2 a b) := by
  intro V F z h
  let w : Env V F := ⟨z.v,z.f,fun i => z.tag (1-i)⟩
  have p : z.tag 0 ≠ z.tag 1 := fun e => Nat.zero_ne_one (h 0 (by decide) 1 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp [ring2,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,Edge.flip,side]
    exact Multiset.cons_swap _ _ 0
  · simp only [ring2,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub]
    refine ⟨by simp [Separate,side,p],by simp [Separate,side,Ne.symm p],by simp,?_⟩
    intro k hx _
    have e := hx _ (Multiset.mem_singleton_self _)
    exact ⟨_,fun x h => by obtain rfl := Multiset.mem_singleton.mp h; exact ⟨rfl,e.symm⟩⟩
theorem close4 (a b c d : ℕ) : Span.Closing (ring4 a b c d) (ring4 a d c b) := by
  intro V F z h
  let w : Env V F := ⟨z.v,fun i => z.f (4-i),fun i => z.tag (3-i)⟩
  have p : z.tag 0 ≠ z.tag 1 := fun e => Nat.zero_ne_one (h 0 (by decide) 1 (by decide) e)
  have q : z.tag 0 ≠ z.tag 3 := fun e => (by decide : (0:ℕ) ≠ 3) (h 0 (by decide) 3 (by decide) e)
  have r : z.tag 2 ≠ z.tag 1 := fun e => (by decide : (2:ℕ) ≠ 1) (h 2 (by decide) 1 (by decide) e)
  have s : z.tag 2 ≠ z.tag 3 := fun e => (by decide : (2:ℕ) ≠ 3) (h 2 (by decide) 3 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp only [ring4,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,
      zero_add,add_zero,Nat.reduceSub,Multiset.map_add,Multiset.map_singleton,Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [ring4,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p,q,r,s]
    · simp [Separate,side,Ne.symm p,Ne.symm q,Ne.symm r,Ne.symm s]
    · intro k hx hy
      simp [Agree] at hx hy
      obtain ⟨h₁,_⟩ := hx
      obtain ⟨h₃,h₄⟩ := hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x e
      rcases e with rfl|rfl
      · exact ⟨rfl,h₁.symm⟩
      · exact ⟨h₃.symm.trans h₁.symm,h₄⟩
abbrev Mask := List ℕ
def Fixed (p : Mask) (a b : Env V F) := ∀ i ∈ p,
  a.v i = b.v i ∧ a.f i = b.f i ∧ a.tag i = b.tag i
def Fit (p : Mask) (a : Env V F) (lo : ℕ) :=
  (∀ i ∈ p, a.tag i < lo) ∧ ∀ i ∈ p, ∀ j ∈ p, a.tag i = a.tag j → i = j

abbrev Own (p q : Mask) (u : Change) :=
  (∀ i ∈ q, (32 ≤ u.v i ∨ u.v i ∈ p) ∧ (32 ≤ u.f i ∨ u.f i ∈ p) ∧
    (32 ≤ u.tag i ∨ u.tag i ∈ p)) ∧ ∀ i ∈ q, ∀ j ∈ q, u.tag i = u.tag j → i = j

section
omit [DecidableEq V] [DecidableEq F]
theorem fixed_next {p q : Mask} {u : Change} {a c : Env V F}
    (b : Env V F) (h : Fixed p a c) (w : Own p q u) :
    Fixed q ((a.fill b).comp u) ((c.fill b).comp u) := by
  intro i hi
  obtain ⟨x,y,z⟩ := w.1 i hi
  simp only [Env.comp,Env.fill,Function.comp_apply]
  refine ⟨?_,?_,?_⟩
  · split
    · next k => exact (h _ (x.resolve_left (Nat.not_le.mpr k))).1
    · rfl
  · split
    · next k => exact (h _ (y.resolve_left (Nat.not_le.mpr k))).2.1
    · rfl
  · split
    · next k => exact (h _ (z.resolve_left (Nat.not_le.mpr k))).2.2
    · rfl

theorem fit_next {p q : Mask} {u : Change} {a : Env V F} {lo hi : ℕ}
    (b : Env V F) (g : ∀ i, b.tag i = lo+i) (h : Fit p a lo) (w : Own p q u)
    (limit : ∀ i ∈ q, lo + u.tag i < hi) :
    Fit q ((a.fill b).comp u) hi := by
  have old (i) (hi : i ∈ q) (k : u.tag i < 32) : u.tag i ∈ p :=
    (w.1 i hi).2.2.resolve_left (Nat.not_le.mpr k)
  simp only [Fit,Env.comp,Env.fill,Function.comp_apply,g]
  constructor
  · intro i hq
    split
    · next k => have := h.1 _ (old i hq k); have := limit i hq; omega
    · exact limit i hq
  · intro i hq j ht e
    apply w.2 _ hq _ ht
    split at e <;> split at e
    · next k l => exact h.2 _ (old i hq k) _ (old j ht l) e
    · next k _ => have := h.1 _ (old i hq k); omega
    · next _ l => have := h.1 _ (old j ht l); omega
    · omega
end
def Path (l m : List Slot) (p q : Mask) (I J : Multiset ℕ) (Q : Demand) :=
  ∀ (V F : Type) [DecidableEq V] [DecidableEq F] [Nonempty V] [Nonempty F]
    (d : V → ℕ) (t : F → ℕ) (M : Multiset V) (N : Multiset F),
    M.Nodup → N.Nodup → M.map d = I → N.map t = J →
    ∀ (lo : ℕ) (a₀ : Env V F), Fit p a₀ lo → ∃ hi : ℕ, lo ≤ hi ∧ ∃ y : Env V F, Fit q y hi ∧
    ∀ a : Env V F, Fixed p a a₀ → ∃ z : Env V F, Fixed q z y ∧
    ∃ (T : List (Tile V F)) (R : Multiset (Key V F)) (r : V → Edge V F) (s : F → Edge V F),
      Run T (a.cut l) (z.cut m) (M.map (anchor d r)) (N.map (anchor t s)) R ∧
      R.Nodup ∧ (∀ k ∈ R, lo ≤ k.2 ∧ k.2 < hi) ∧
      (∀ i ∈ M, (r i).1.1.1 = i) ∧ (∀ j ∈ N, (s j).1.1.2 = j) ∧ Covers T d t Q

namespace Path
variable {l m n : List Slot} {I J K L : Multiset ℕ} {Q W : Demand} {p₀ p₁ p₂ : Mask}

theorem append (h : Path l m p₀ p₁ I J Q) (k : Path m n p₁ p₂ K L W) :
    Path l n p₀ p₂ (I+K) (J+L) (Q ∪ W) := by
  intro V F _ _ _ _ d t M N hm hn ex ey lo a₀ hf₀
  obtain ⟨a,c,rfl,ea,ec⟩ := splitMap d ex
  obtain ⟨p,e,rfl,eb,ee⟩ := splitMap t ey
  obtain ⟨ha,hc,hac⟩ := Multiset.nodup_add.mp hm
  obtain ⟨hb,he,hbe⟩ := Multiset.nodup_add.mp hn
  obtain ⟨mid,lm,y₀,fy,s1⟩ := h V F d t a p ha hb ea eb lo a₀ hf₀
  obtain ⟨hi,mh,z,fz,s2⟩ := k V F d t c e hc he ec ee mid y₀ fy
  refine ⟨hi,lm.trans mh,z,fz,?_⟩
  intro x hx
  obtain ⟨y,hy,T,R,r,s,u,nd,bR,hr,hs,hT⟩ := s1 x hx
  obtain ⟨w,hw,U,S,r',s',u',nd',bS,hr',hs',hU⟩ := s2 y hy
  obtain ⟨v,ev,hv⟩ := splice hac d r r' (fun i x => x.1.1.1 = i) hr hr'
  obtain ⟨f,ef,hf⟩ := splice hbe t s s' (fun j x => x.1.1.2 = j) hs hs'
  refine ⟨w,hw,T++U,R+S,v,f,?_,?_,?_,hv,hf,hT.append hU⟩
  · rw [ev,ef]
    exact u.append u'
  · rw [Multiset.nodup_add]
    refine ⟨nd,nd',Multiset.disjoint_left.mpr ?_⟩
    intro i hr0 hs0
    exact (Nat.not_lt.mpr (bS i hs0).1) (bR i hr0).2
  · intro i hi
    rcases Multiset.mem_add.mp hi with hi|hi
    · exact ⟨(bR i hi).1,lt_of_lt_of_le (bR i hi).2 mh⟩
    · exact ⟨lm.trans (bS i hi).1,(bS i hi).2⟩

theorem empty (l : List Slot) (p : Mask) : Path l l p p 0 0 ∅ := by
  intro V F _ _ v f d t M N _ _ ex ey lo a₀ hf₀
  have cm := congrArg Multiset.card ex
  have cn := congrArg Multiset.card ey
  simp at cm cn
  subst M N
  let i := Classical.choice v
  let j := Classical.choice f
  exact ⟨lo,le_rfl,a₀,hf₀,fun x hx =>
    ⟨x,hx,[],0,fun _ => side i j lo true,fun _ => side i j lo true,
      by simpa using Run.idle (x.cut l),by simp,by simp,by simp,by simp,by simp [Covers]⟩⟩

end Path
abbrev Clear (B : List New) (R : List Ticket) :=
  ((blacks B).map New.name).Nodup ∧ (∀ i ∈ (blacks B).map New.name, 32 ≤ i) ∧
  ((whites B).map New.name).Nodup ∧ (∀ i ∈ (whites B).map New.name, 32 ≤ i) ∧
  (numbers R).Nodup ∧ ∀ i ∈ numbers R, 32 ≤ i

theorem offer {l m : List Slot} {u : Change} {B : List New} {R : List Ticket}
    {Q : Demand} {p q : Mask}
    (h : Sound l (m.map (Slot.sub u)) B R)
    (hl : ∀ x ∈ l, Below x)
    (hm : Own p q u)
    (vld : Clear B R) (marks : ∀ p ∈ Q, evidence B R p) :
    Path l m p q ((blacks B).map New.deg : Multiset ℕ) ((whites B).map New.deg : Multiset ℕ) Q := by
  intro V F _ _ _ _ d t M N nm nn em en lo a₀ ha₀
  obtain ⟨bn,bp,wn,wp,rn,rp⟩ := vld
  obtain ⟨g,v,hg,eg⟩ := reserve d nm em bn bp
  obtain ⟨j,f,hj,ej⟩ := reserve t nn en wn wp
  let b : Env V F := ⟨v,f,fun i => lo+i⟩
  let hi := lo + (numbers R).sum + (q.map u.tag).sum + 1
  have bound : ∀ i ∈ q, lo + u.tag i < hi := by
    intro i hi'
    have hle : u.tag i ≤ (q.map u.tag).sum := Multiset.le_sum_of_mem
      (show u.tag i ∈ (q.map u.tag : Multiset ℕ) from List.mem_map.mpr ⟨i,hi',rfl⟩)
    unfold hi; omega
  refine ⟨hi,by unfold hi; omega,(a₀.fill b).comp u,fit_next b (fun _ => rfl) ha₀ hm bound,?_⟩
  intro a ha
  let c := a.fill b
  have out := c.sub u m
  obtain ⟨T,run⟩ := h V F c.v c.f c.tag
  have ein : c.cut l = a.cut l := Env.below a b hl
  unfold Env.cut at ein out
  rw [ein,out,hereV,hereF] at run
  have rv : ∀ i ∈ M, (g i).deg = d i ∧ c.v (g i).name = i := by
    intro i hi
    obtain ⟨he,hn,hv⟩ := eg i hi
    exact ⟨he,(if_neg (not_lt_of_ge hn)).trans hv⟩
  have sf : ∀ i ∈ N, (j i).deg = t i ∧ c.f (j i).name = i := by
    intro i hi
    obtain ⟨he,hn,hv⟩ := ej i hi
    exact ⟨he,(if_neg (not_lt_of_ge hn)).trans hv⟩
  obtain ⟨r,er,hr⟩ := dispatch (u:=c.v) hg rv (fun b => (stampV c.v c.f c.tag b).root)
    (fun e => e.1.1.1) (fun _ => rfl)
  obtain ⟨s,es,hs⟩ := dispatch (u:=c.f) hj sf (fun b => (stampF c.v c.f c.tag b).root)
    (fun e => e.1.1.2) (fun _ => rfl)
  change (blacks B : Multiset New).map (stampV c.v c.f c.tag) = _ at er
  change (whites B : Multiset New).map (stampF c.v c.f c.tag) = _ at es
  rw [er,es] at run
  obtain ⟨nd,limit⟩ := batch c.v c.f lo a.tag rn rp
  refine ⟨c.comp u,fixed_next b ha hm,T,_,r,s,run,nd,?_,hr,hs,?_⟩
  · intro k hk
    obtain ⟨h₁,h₂⟩ := limit k hk
    unfold hi; omega
  intro p hp
  obtain ⟨l,hl,m,hm,el,em',k,hk,kl,km⟩ := marks p hp
  refine ⟨c.v l.name,c.f m.name,(lookup (u:=c.v) hg rv l hl).trans el,(lookup (u:=c.f) hj sf m hm).trans em',?_⟩
  rw [← kl,← km]
  exact run.open_touch (k := entry c.v c.f (reissue c.tag k))
    (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
abbrev all8 := List.range 8
abbrev Inside (p : Mask) (x : Slot) :=
  x.name ∈ p ∧ x.l.1 ∈ p ∧ x.l.2 ∈ p ∧ x.r.1 ∈ p ∧ x.r.2 ∈ p
omit [DecidableEq V] [DecidableEq F] in
theorem Fixed.eq {p : Mask} {a b : Env V F} {l : List Slot}
    (h : Fixed p a b) (ok : ∀ x ∈ l, Inside p x) : a.cut l = b.cut l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hl,hl',hr,hr'⟩ := ok _ List.mem_cons_self
    have e := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    unfold Env.cut at *
    simp only [List.map_cons,read,e]
    congr 1
    cases eq : x.white <;> simp [atom,Slot.rekey,eq,(h _ hn).1,(h _ hn).2.1,(h _ hl).1,
      (h _ hl).2.1,(h _ hl').2.2,(h _ hr).1,(h _ hr).2.1,(h _ hr').2.2]

theorem Path.harden {l m : List Slot} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m [] all8 I J Q) (ok : ∀ x ∈ m, Inside all8 x) :
    Span l m true I J Q := by
  intro V F _ _ v f d t M N hm hn ex ey lo
  let i := Classical.choice v
  let j := Classical.choice f
  let a₀ : Env V F := ⟨fun _ => i,fun _ => j,id⟩
  obtain ⟨hi,le,z,fz,s⟩ := h V F d t M N hm hn ex ey lo a₀ (by simp [Fit])
  refine ⟨hi,le,z,?_⟩
  intro a
  obtain ⟨b,hb,T,R,r,u,run,c⟩ := s a (by simp [Fixed])
  rw [hb.eq ok] at run
  exact ⟨z,fun _ => ⟨rfl,fun i hi j hj => fz.2 i (List.mem_range.mpr hi) j
    (List.mem_range.mpr hj)⟩,T,R,r,u,run,c⟩
def replacement (m t : List ℕ) : Change :=
  ⟨fun i => m.getD i 32,fun i => m.getD i 32,fun i => t.getD i (1000+i)⟩
def sufficient (m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (a : Result) :=
  decide (a.dst = m.map (Slot.sub u) ∧ Own p₀ p₁ u ∧
    Clear a.add a.emit ∧ (blacks a.add).map New.deg = I ∧
    (whites a.add).map New.deg = J ∧ hits Q a.add a.emit)
def frozen (l m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (p : List ℕ) :=
  decide (∀ x ∈ l, Below x) && (replay 32 l p).any (sufficient m p₀ p₁ u I J Q)
theorem frozen_sound {l m : List Slot} {p₀ p₁ : Mask} {I J : List ℕ} {Q : List (ℕ × ℕ)}
    (u : Change) (p : List ℕ) (h : frozen l m p₀ p₁ u I J Q p = true) :
    Path l m p₀ p₁ I J {q | q ∈ Q} := by
  obtain ⟨hl,h⟩ := Bool.and_eq_true_iff.mp h
  cases e : replay 32 l p with
  | none => simp [e] at h
  | some a =>
    have run := replay_sound e
    rw [e] at h
    change sufficient m p₀ p₁ u I J Q a = true at h
    obtain ⟨eq,hm,hv,hi,hj,ht⟩ := of_decide_eq_true h
    rw [eq] at run
    rw [← hi,← hj]
    intro V F _ _ _ _ d t
    exact offer (u:=u) (Q:={q | q ∈ Q}) run (of_decide_eq_true hl) hm hv ht V F d t
def dir := ring4 1 2 2 3
def revdir := ring4 1 3 2 2
def mid := ring4 3 3 1 2
theorem df1 : Path dir mid [] [0,1] ({5} : Multiset ℕ) {4} ∅ := by
  have h := @frozen_sound dir mid [] [0,1] [5] [4] []
    (replacement [32,33,2,3] [99,100,2,96]) [163,4096] (by decide)
  simpa using h
theorem df2 : Path mid revdir [0,1] all8 ({3} : Multiset ℕ) {4} ∅ := by
  have h := @frozen_sound mid revdir [0,1] all8 [3] [4] []
    (replacement [32,33,0,1] [99,100,0,96]) [97,4096] (by decide)
  simpa using h
theorem df : P 5 4 {3} {4} := by
  have h := (df1.append df2).harden (by decide)
  rw [Multiset.singleton_add,Multiset.singleton_add] at h
  exact h.uniform (close4 1 2 2 3) (by decide) (by simp)
theorem clear_raised {B : List New} {R : List Ticket} (d : Shift) (h : Clear B R) :
    Clear (B.map (New.raiseBy d)) R := by
  have e : (blacks (B.map (New.raiseBy d))).map New.name = (blacks B).map New.name ∧
      (whites (B.map (New.raiseBy d))).map New.name = (whites B).map New.name := by
    clear h
    induction B with
    | nil => exact ⟨rfl,rfl⟩
    | cons x B ih =>
      simp only [blacks,whites] at *
      cases eq : x.white <;> simp [New.raiseBy,eq,ih.1,ih.2]
  unfold Clear
  rw [e.1,e.2]
  exact h

def record (l : List Slot) (p : List ℕ) : Result :=
  (replay 32 l p).getD ⟨[],[],[],[]⟩
def inflate (x : Label) (n : ℕ) : Shift := fun y => if y = x then n else 0

theorem flex {l m : List Slot} {a b : Mask} {I J : List ℕ} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (checks : x ∉ (record L p).done ∧ (∀ z ∈ L, Below z) ∧
      Own a b u ∧ Clear (record L p).add (record L p).emit)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  obtain ⟨free,hl,own,valid⟩ := checks
  let d := inflate x n
  have run := boost h d (fun y hy => by unfold d inflate; exact if_neg (show y ≠ x from fun ey => free (ey ▸ hy)))
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) run low own (clear_raised d valid) (by simp)
def high (n : ℕ) := ring4 (n+3) 3 1 2
def payment (d k : ℕ) (n : ℕ) :=
  Path (high (n+k)) (high n) [0,1] [0,1] (Multiset.replicate (if d=2 then 2 else 6) d)
    (Multiset.replicate (if d=2 then 2 else 6) 4) ∅

theorem begin5 (n : ℕ) : Path dir (high n) [] [0,1] ({n+5} : Multiset ℕ) {4} ∅ := by
  exact flex (I:=[n+5]) (J:=[4]) (false,32) n dir [163,4096]
    (replacement [32,33,2,3] [99,100,2,96])
    rfl (by decide) rfl rfl rfl rfl
theorem cc5 (n : ℕ) : payment 2 4 n := by
  exact flex (l:=high (n+4)) (m:=high n) (a:=[0,1]) (b:=[0,1])
    (I:=[2,2]) (J:=[4,4]) (false,0) n (high 4) [65,3,4096,4160]
    (replacement [0,35,35,34] [105,106,107,103])
    rfl (by decide) rfl rfl rfl rfl
theorem six5 (n : ℕ) : payment 3 6 n := by
  exact flex (l:=high (n+6)) (m:=high n) (a:=[0,1]) (b:=[0,1])
    (I:=[3,3,3,3,3,3]) (J:=[4,4,4,4,4,4]) (false,0) n (high 6)
    [4192,4192,4192,4194,4098,97,4096,97,0,9,5,3]
    (replacement [0,34,34,35] [102,103,105,129])
    rfl (by decide) rfl rfl rfl rfl
abbrev twins (d : ℕ) := Multiset.replicate 2 d
abbrev sixes (d : ℕ) := Multiset.replicate 6 d
theorem Path.plus {l m r : List Slot} {a b c : Mask} {I J K L : Multiset ℕ}
    (h : Path l m a b I J ∅) (k : Path m r b c K L ∅) :
    Path l r a c (I+K) (J+L) ∅ := by
  simpa only [Set.empty_union] using h.append k

theorem Path.series {m : ℕ → List Slot} {a : Mask} {I J : Multiset ℕ}
    {k : ℕ} (h : ∀ n, Path (m (n+k)) (m n) a a I J ∅) (t n : ℕ) :
    Path (m (n+k*t)) (m n) a a (t • I) (t • J) ∅ := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,zero_nsmul,zero_nsmul]
    exact Path.empty _ _
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,succ_nsmul,succ_nsmul,add_comm (t • I),add_comm (t • J)]
    exact (h _).plus ih

theorem packets5 (a b : ℕ) : Path (high (6*b+4*a)) (high 0) [0,1] [0,1]
    (a • twins 2 + b • sixes 3) (a • twins 4 + b • sixes 4) ∅ := by
  have c := Path.series (m:=high) (k:=4) (I:=twins 2) (J:=twins 4) (a:=[0,1]) cc5 a (6*b)
  have d := Path.series (m:=high) (k:=6) (I:=sixes 3) (J:=sixes 4) (a:=[0,1]) six5 b 0
  rw [zero_add] at d
  exact c.plus d
theorem arbitrary5 (a b : ℕ) : P (6*b+4*a+5) 4
    (a • twins 2 + b • sixes 3 + {3}) (a • twins 4 + b • sixes 4 + {4}) := by
  have f := (begin5 (6*b+4*a)).plus ((packets5 a b).plus df2)
  rw [Multiset.singleton_add,Multiset.singleton_add] at f
  have h := f.harden (by decide)
  apply h.uniform (close4 1 2 2 3) (by omega)
  intro j hj
  simp [twins,sixes] at hj
  exact hj.elim (fun h => h.elim And.right And.right) id
theorem Path.restrict {l m : List Slot} {a b c d : Mask} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m a b I J Q) (ha : a ⊆ c) (hb : d ⊆ b) :
    Path l m c d I J Q := by
  intro V F _ _ _ _ f g M N hm hn ex ey lo x hx
  obtain ⟨hi,ge,y,hy,k⟩ := h V F f g M N hm hn ex ey lo x
    ⟨fun i hi => hx.1 i (ha hi), fun i hi j hj => hx.2 i (ha hi) j (ha hj)⟩
  refine ⟨hi,ge,y,⟨fun i hi => hy.1 i (hb hi),fun i hi j hj => hy.2 i (hb hi) j (hb hj)⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,q⟩ := k z (fun i hi => hz i (ha hi))
  exact ⟨w,fun i hi => hw i (hb hi),q⟩
theorem Path.turn {l m r : List Slot} {a b : Mask} {I J : Multiset ℕ} {Q : Demand}
    (h : Path l m a b I J Q) (eq : m.Perm r) :
    Path l r a b I J Q := by
  intro V F _ _ _ _ f g M N hm hn ex ey lo x hx
  obtain ⟨hi,ge,y,hy,k⟩ := h V F f g M N hm hn ex ey lo x hx
  refine ⟨hi,ge,y,hy,?_⟩
  intro z hz
  obtain ⟨w,hw,T,R,v,u,run,q⟩ := k z hz
  have e : w.cut m = w.cut r := read_perm w.v w.f (eq.map _)
  rw [e] at run
  exact ⟨w,hw,T,R,v,u,run,q⟩

def Piece (l m : List Slot) (a b : Mask) (I : Multiset ℕ) :=
  Path l m a b I (Multiset.replicate I.card 4) ∅

namespace Piece
variable {l m r : List Slot} {a b c d : Mask} {I J : Multiset ℕ}
theorem seq (h : Piece l m a b I) (k : Piece m r b c J) :
    Piece l r a c (I+J) := by
  unfold Piece at *
  rw [Multiset.card_add,Multiset.replicate_add]
  exact h.plus k
theorem weaken (h : Piece l m a b I) (ha : a ⊆ c) (hb : d ⊆ b) :
    Piece l m c d I := Path.restrict h ha hb
theorem nil (l : List Slot) (a : Mask) : Piece l l a a 0 :=
  Path.empty _ _
end Piece
def state (o : Bool) (n : ℕ) := if o then ring4 1 3 (n+2) 2 else ring4 1 2 (n+2) 3
def active (o : Bool) : Mask := if o then [1,2] else [2,3]

theorem load (o : Bool) (n : ℕ) : Piece (state o 0) (state o n) [] (active o) {n+4} := by
  cases o
  · have h := flex (l:=dir) (m:=(state false n).rotate 2) (a:=[]) (b:=[2,3])
      (I:=[n+4]) (J:=[4]) (false,32) n dir [4225,3]
      (replacement [2,3,32,32] [2,99,97,98])
      rfl (by decide) rfl rfl rfl rfl
    exact h.turn (List.rotate_perm _ _)
  · have h := flex (l:=revdir) (m:=(state true n).rotate 2) (a:=[]) (b:=[1,2])
      (I:=[n+4]) (J:=[4]) (false,32) n revdir [4226,2]
      (replacement [2,32,32,1] [96,97,99,1])
      rfl (by decide) rfl rfl rfl rfl
    exact h.turn (List.rotate_perm _ _)
theorem tick (o : Bool) (n : ℕ) : Piece (state o (n+1)) (state (!o) n) (active o) all8 {3} := by
  cases o
  · exact flex (l:=state false (n+1)) (m:=state true n) (a:=[2,3]) (b:=all8)
      (I:=[3]) (J:=[4]) (false,2) n (state false 1) [4193,3]
      (replacement [32,32,2,3] [97,98,2,99])
      rfl (by decide) rfl rfl rfl rfl
  · exact flex (l:=state true (n+1)) (m:=state false n) (a:=[1,2]) (b:=all8)
      (I:=[3]) (J:=[4]) (false,2) n (state true 1) [4194,2]
      (replacement [32,1,2,32] [99,1,96,97])
      rfl (by decide) rfl rfl rfl rfl
def spin : ℕ → Bool → Bool
  | 0,o => o
  | n+1,o => spin n (!o)
theorem spin_add (m n : ℕ) (o : Bool) : spin (m+n) o = spin m (spin n o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => exact ih (!o)
theorem spin_odd (n : ℕ) : spin (2*n+1) false = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
    exact ih

theorem sweep (n : ℕ) (o : Bool) :
    Piece (state o (n+1)) (state (spin (n+1) o) 0) (active o) all8 (Multiset.replicate (n+1) 3) := by
  induction n generalizing o with
  | zero => exact tick o 0
  | succ n ih =>
    rw [Multiset.replicate_succ,← Multiset.singleton_add]
    have a : active (!o) ⊆ all8 := by cases o <;> decide
    exact (tick o (n+1)).seq ((ih (!o)).weaken a (fun _ h => h))

def inputs (A : Multiset ℕ) := A.map (fun n => n+4) + Multiset.replicate A.sum 3
def lastMask (k : ℕ) := if k = 0 then ([] : Mask) else all8

theorem block (A : Multiset ℕ) (o : Bool) :
    Piece (state o 0) (state (spin A.sum o) 0) [] (lastMask A.sum) (inputs A) := by
  induction A using Multiset.induction_on generalizing o with
  | empty => simpa [inputs,lastMask,spin] using Piece.nil (state o 0) []
  | @cons n A ih =>
    cases n with
    | zero =>
      have a : Piece (state o 0) (state o 0) [] [] {4} :=
        (load o 0).weaken (fun _ h => h) (List.nil_subset _)
      simpa [inputs] using a.seq (ih o)
    | succ n =>
      have a := (ih o).weaken (fun _ h => h) (List.nil_subset _)
      have b := (load (spin A.sum o) (n+1)).seq (sweep n (spin A.sum o))
      rw [Multiset.sum_cons,spin_add,lastMask,if_neg (by omega : n+1+A.sum ≠ 0)]
      have eq : inputs ((n+1) ::ₘ A) = inputs A + ({n+1+4} + Multiset.replicate (n+1) 3) := by
        unfold inputs
        rw [Multiset.map_cons,Multiset.sum_cons,Multiset.replicate_add,← Multiset.singleton_add]
        ac_rfl
      rw [eq]
      exact a.seq b
theorem sort3 (M : Multiset ℕ) (h : ∀ a ∈ M, 3 ≤ a) :
    ∃ A : Multiset ℕ, M = A.map (fun n => n+4) + Multiset.replicate (M.count 3) 3 ∧
      M.sum + M.count 3 = 4*M.card + A.sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons x M ih =>
    obtain ⟨A,e,t⟩ := ih (fun i hi => h _ (Multiset.mem_cons_of_mem hi))
    have k := h x (Multiset.mem_cons_self _ _)
    rw [Multiset.count_cons,Multiset.sum_cons,Multiset.card_cons]
    by_cases eq : 3 = x
    · subst x
      refine ⟨A,?_,by split <;> omega⟩
      rw [if_pos rfl,Multiset.replicate_succ,Multiset.add_cons,← e]
    · rw [if_neg eq,Nat.add_zero]
      refine ⟨(x-4) ::ₘ A,?_,by rw [Multiset.sum_cons]; omega⟩
      rw [Multiset.map_cons,Multiset.cons_add,← e,show x-4+4 = x by omega]

theorem odd_three {x : ℕ} {I J : Multiset ℕ}
    (good : ∀ a ∈ x ::ₘ I, 3 ≤ a) (hodd : Odd ((x ::ₘ I).count 3))
    (four : ∀ b ∈ J, b = 4)
    (hx : x + I.sum = 2*(I.card + J.card + 2)) (hy : 4 + J.sum = x + I.sum) :
    P x 4 I J := by
  have ej := Multiset.eq_replicate_of_mem four
  have sj : J.sum = J.card*4 := by
    conv_lhs => rw [ej]
    simp
  obtain ⟨A,e,t⟩ := sort3 _ good
  have bal : (x ::ₘ I).count 3 = A.sum := by
    rw [Multiset.sum_cons,Multiset.card_cons] at t
    omega
  rw [bal] at e hodd
  obtain ⟨m,hm⟩ := hodd
  have w := block A false
  rw [hm,spin_odd,lastMask,if_neg (by omega : 2*m+1 ≠ 0)] at w
  have h : inputs A = x ::ₘ I := e.symm
  rw [h] at w
  unfold Piece at w
  have len : (x ::ₘ I).card = J.card+1 := by rw [Multiset.card_cons]; omega
  rw [len,Multiset.replicate_succ,← ej] at w
  have pos := good x (Multiset.mem_cons_self _ _)
  exact (w.harden (by decide)).uniform (close4 1 2 2 3) (by omega) four
def ring6 (a b c d e f : ℕ) : List Slot :=
  [⟨false,0,a,(5,5),(1,0)⟩,⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,⟨true,3,d,(2,2),(4,3)⟩,
   ⟨false,4,e,(3,3),(5,4)⟩,⟨true,5,f,(4,4),(0,5)⟩]

def fat (n k : ℕ) := 6*n + k
theorem head_inputs (n k : ℕ) (A : Multiset ℕ) : inputs (fat n k ::ₘ A) =
    {6*n+(k+4)} + (Multiset.replicate (6*n) 3 + Multiset.replicate k 3) + inputs A := by
  unfold inputs fat
  rw [Multiset.map_cons,Multiset.sum_cons,Multiset.replicate_add,
    Multiset.replicate_add,← Multiset.singleton_add,Nat.add_assoc (6*n) k 4]
  ac_rfl
theorem inputs_empty : inputs 0 = 0 := by simp [inputs]
namespace Path
theorem rotated {l r : List Slot} {a b : Mask} {I J : List ℕ} (i : ℕ)
    (h : Path l (r.rotate i) a b I J ∅) :
    Path l r a b I J ∅ := h.turn (List.rotate_perm _ _)

theorem repeat6 {l : ℕ → List Slot} {a : Mask}
    (h : ∀ n, Path (l (n+6)) (l n) a a (Multiset.replicate 6 3) (Multiset.replicate 6 4) ∅)
    (t : ℕ) : Path (l (6*t)) (l 0) a a (Multiset.replicate (6*t) 3) (Multiset.replicate (6*t) 4) ∅ := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Multiset.replicate_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    rw [Nat.mul_succ,Multiset.replicate_add,Multiset.replicate_add,
      add_comm (Multiset.replicate (6*t) 3),add_comm (Multiset.replicate (6*t) 4)]
    exact (h _).plus ih
theorem wrap {l r : List Slot} {a b : Mask} {I J K : Multiset ℕ}
    (h : Path l r a b I J ∅) (e : K = I) (f : Multiset.replicate I.card 4 = J) :
    Piece l r a b K := by
  unfold Piece
  rw [e,f]
  exact h
end Path
theorem inputs_add (A B : Multiset ℕ) : inputs (A+B) = inputs A + inputs B := by
  simp only [inputs, Multiset.map_add, Multiset.sum_add, Multiset.replicate_add]
  ac_rfl
def Done (A : Multiset ℕ) :=
  ∀ x I, inputs A = x ::ₘ I → P x 4 I (Multiset.replicate I.card 4)
theorem Piece.endgame {A : Multiset ℕ} {l r : List Slot}
    (h : Piece l r [] all8 (inputs A)) (hc : Span.Closing l r)
    (ok : ∀ x ∈ r, Inside all8 x) : Done A := by
  intro x I eq
  have pos : 0 < x := by
    have mem : x ∈ inputs A := eq.symm ▸ Multiset.mem_cons_self x I
    rcases Multiset.mem_add.mp mem with h|h
    · obtain ⟨n,_,rfl⟩ := Multiset.mem_map.mp h
      omega
    · have : x = 3 := (Multiset.mem_replicate.mp h).2
      omega
  unfold Piece at h
  rw [eq,Multiset.card_cons,Multiset.replicate_succ] at h
  exact (h.harden ok).uniform hc pos (fun _ hj => (Multiset.mem_replicate.mp hj).2)

def Gold (A : Multiset ℕ) := ∀ B, Done (A+B)

theorem spin_even (n : ℕ) : spin (2*n) false = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact ih
theorem Done.odd {A : Multiset ℕ} (n : ℕ) (e : A.sum = 2*n+1) : Done A := by
  have h := block A false
  rw [e,spin_odd,lastMask,if_neg (by omega : 2*n+1 ≠ 0)] at h
  exact h.endgame (close4 1 2 2 3) (by decide)

theorem Gold.even {A : Multiset ℕ} (n : ℕ) (e : A.sum = 2*n)
    (s : Piece dir revdir [] all8 (inputs A)) : Gold A := by
  intro B
  by_cases p : B.sum%2 = 0
  · have h := block B false
    have k := h.weaken (fun _ h => h) (List.nil_subset _)
    rw [show B.sum = 2*(B.sum/2) by omega,spin_even] at k
    rw [add_comm]
    have t := k.seq s
    rw [← inputs_add] at t
    exact t.endgame (close4 1 2 2 3) (by decide)
  · exact Done.odd (n+B.sum/2) (by rw [Multiset.sum_add]; omega)
theorem Gold.odd {A : Multiset ℕ} (n : ℕ) (e : A.sum = 2*n+1)
    (s : Piece dir dir [] all8 (inputs A)) : Gold A := by
  intro B
  by_cases p : B.sum%2 = 0
  · exact Done.odd (n+B.sum/2) (by rw [Multiset.sum_add]; omega)
  · have h := block B false
    have k := s.weaken (fun _ h => h) (List.nil_subset _)
    rw [show B.sum = 2*(B.sum/2)+1 by omega,spin_odd,lastMask,if_neg (by omega : 2*(B.sum/2)+1 ≠ 0)] at h
    have t := k.seq h
    rw [← inputs_add] at t
    exact t.endgame (close4 1 2 2 3) (by decide)
def Pure (A : Multiset ℕ) := ∀ x ∈ A, x%6 = 0
def One (k : ℕ) (M : Multiset ℕ) := M=0 ∨ ∃ i, M = {fat i k}
def Excludes (k : ℕ) (A : Multiset ℕ) := ∀ x ∈ A, x%6 ≠ k

theorem Gold.add {A : Multiset ℕ} (h : Gold A) (B : Multiset ℕ) : Gold (A+B) := by
  intro C
  rw [add_assoc]
  exact h _
theorem Gold.two {x y : ℕ} (h : Gold (x ::ₘ y ::ₘ 0)) (A : Multiset ℕ) :
    Gold (x ::ₘ y ::ₘ A) := by
  simpa using h.add A
theorem peel {A : Multiset ℕ} (k : ℕ) (ng : ¬ Gold A)
    (g : ∀ a b, Gold (fat a k ::ₘ fat b k ::ₘ 0)) :
    ∃ B C, A = B+C ∧ One k B ∧ Excludes k C := by
  by_cases h : ∃ x ∈ A, x%6=k
  · obtain ⟨x,hx,ex⟩ := h
    obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem hx
    have eq : x = fat (x/6) k := by unfold fat; omega
    refine ⟨{x},M,(Multiset.singleton_add _ _).symm,.inr ⟨x/6,congrArg (fun n => ({n}:Multiset ℕ)) eq⟩,?_⟩
    intro y hy ey
    obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem hy
    have eq' : y = fat (y/6) k := by unfold fat; omega
    apply ng
    have e := (g (x/6) (y/6)).two N
    rwa [← eq,← eq'] at e
  · exact ⟨0,A,(zero_add A).symm,.inl rfl,fun y hy ey => h ⟨y,hy,ey⟩⟩

theorem Pure.even {A : Multiset ℕ} (h : Pure A) : A.sum % 2 = 0 := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons x A ih =>
    have p := h x (Multiset.mem_cons_self _ _)
    have q := ih (fun y hy => h _ (Multiset.mem_cons_of_mem hy))
    rw [Multiset.sum_cons]; omega

theorem Pure.cons {x : ℕ} {A : Multiset ℕ} (h : Pure (x ::ₘ A)) :
    x = fat (x/6) 0 ∧ Pure A := by
  have p := h x (Multiset.mem_cons_self _ _)
  exact ⟨by unfold fat; omega,fun y hy => h _ (Multiset.mem_cons_of_mem hy)⟩
theorem shape {A : Multiset ℕ} (ng : ¬ Gold A)
    (g2 : ∀ a, Gold (fat a 2 ::ₘ 0))
    (g11 : ∀ a b, Gold (fat a 1 ::ₘ fat b 1 ::ₘ 0))
    (g33 : ∀ a b, Gold (fat a 3 ::ₘ fat b 3 ::ₘ 0))
    (g44 : ∀ a b, Gold (fat a 4 ::ₘ fat b 4 ::ₘ 0))
    (g55 : ∀ a b, Gold (fat a 5 ::ₘ fat b 5 ::ₘ 0)) :
    ∃ U V W T Z : Multiset ℕ, A = U+(V+(W+(T+Z))) ∧
      One 1 U ∧ One 3 V ∧ One 4 W ∧ One 5 T ∧ Pure Z := by
  have two : Excludes 2 A := by
    intro x hx e
    obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem hx
    have eq : x = fat (x/6) 2 := by unfold fat; omega
    have h := (g2 (x/6)).add N
    rw [← eq,Multiset.cons_add,zero_add] at h
    exact ng h
  obtain ⟨U,B,rfl,u,n1⟩ := peel 1 ng g11
  have nb : ¬ Gold B := fun h => ng (add_comm B U ▸ h.add U)
  obtain ⟨V,C,rfl,v,n3⟩ := peel 3 nb g33
  have nc : ¬ Gold C := fun h => nb (add_comm C V ▸ h.add V)
  obtain ⟨W,D,rfl,w,n4⟩ := peel 4 nc g44
  have nd : ¬ Gold D := fun h => nc (add_comm D W ▸ h.add W)
  obtain ⟨T,Z,rfl,t,n5⟩ := peel 5 nd g55
  refine ⟨U,V,W,T,Z,rfl,u,v,w,t,?_⟩
  intro x hx
  have hd : x ∈ T+Z := Multiset.mem_add.mpr (.inr hx)
  have hc : x ∈ W+(T+Z) := Multiset.mem_add.mpr (.inr hd)
  have hb : x ∈ V+(W+(T+Z)) := Multiset.mem_add.mpr (.inr hc)
  have := n1 x hb
  have := two x (Multiset.mem_add.mpr (.inr hb))
  have := n3 x hc
  have := n4 x hd
  have := n5 x hx
  omega
theorem kit0p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+6) 1 1 2) [] [0, 2, 3] ([3,n+7] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+7]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+6) 1 1 2).rotate 0) (I:=[3,n+7]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 225]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit0p0s (n : ℕ) : Path (ring4 (n+12) 1 1 2) (ring4 (n+6) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+12) 1 1 2)) (m:=(ring4 (n+6) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 12 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit0p1 (n : ℕ) : Path (ring4 6 1 1 2) (ring4 (n+5) 1 1 2) [0, 2, 3] [0, 1, 2, 3] ([3,3,n+8,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,n+8,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 6 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3,3,n+8,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,36) n (ring4 6 1 1 2) [0, 4096, 4192, 4192, 261, 4100, 101, 4100, 97, 4096, 99, 0]
    (replacement [36, 35, 42, 41] [109, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit0p1s (n : ℕ) : Path (ring4 (n+11) 1 1 2) (ring4 (n+5) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+11) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 11 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit0p2 : Path (ring4 5 1 1 2) (ring4 1 2 2 3) [0, 1, 2, 3] all8 ([3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[4, 4]) 2
  have h := @frozen_sound (ring4 5 1 1 2) ((ring4 1 2 2 3).rotate 2) [0, 1, 2, 3] all8 [3] [4, 4] []
    (replacement [0, 33, 34, 34] [99, 102, 103, 104]) [0, 4096, 4193] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit0 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 2 2 3) [] all8 (inputs (fat x0 3 ::ₘ fat x1 4 ::ₘ 0)) := by
  have h := (((((kit0p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+6) 1 1 2)) (a:=[0, 2, 3]) kit0p0s x0)).plus (kit0p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 1, 2, 3]) kit0p1s x1)).plus kit0p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit1p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+5) 1 1 2) [] [0, 2, 3] ([3,n+6] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+6]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+5) 1 1 2).rotate 0) (I:=[3,n+6]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 193]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit1p0s (n : ℕ) : Path (ring4 (n+11) 1 1 2) (ring4 (n+5) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+11) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 11 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit1p1 : Path (ring4 5 1 1 2) (ring4 1 3 2 2) [0, 2, 3] all8 ([3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring4 5 1 1 2) ((ring4 1 3 2 2).rotate 0) [0, 2, 3] all8 [3] [4, 4] []
    (replacement [0, 34, 34, 33] [102, 103, 104, 100]) [0, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit1 (x0 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 2 ::ₘ 0)) := by
  have h := (((kit1p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 2, 3]) kit1p0s x0)).plus kit1p1)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit2p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+8) 1 1 2) [] [0, 2, 3] ([3,n+9] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+9]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+8) 1 1 2).rotate 0) (I:=[3,n+9]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 289]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit2p0s (n : ℕ) : Path (ring4 (n+14) 1 1 2) (ring4 (n+8) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+14) 1 1 2)) (m:=(ring4 (n+8) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 14 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit2p1 (n : ℕ) : Path (ring4 8 1 1 2) (ring4 (n+6) 2 1 3) [0, 2, 3] [0, 1, 2, 3] ([3,3,3,3,3,n+9] : List ℕ) ([4, 4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,3,3,n+9]) (J:=[4, 4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 8 1 1 2)) (m:=(ring4 (n+6) 2 1 3).rotate 2) (I:=[3,3,3,3,3,n+9]) (J:=[4, 4, 4, 4, 4, 4, 4]) (false,42) n (ring4 8 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 291, 0, 4098]
    (replacement [42, 41, 0, 44] [129, 124, 132, 133]) rfl (by decide) rfl rfl rfl rfl
theorem kit2p1s (n : ℕ) : Path (ring4 (n+12) 2 1 3) (ring4 (n+6) 2 1 3) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+12) 2 1 3)) (m:=(ring4 (n+6) 2 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 12 2 1 3) [97, 4098, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97, 4096]
    (replacement [0, 41, 42, 43] [123, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit2p2 : Path (ring4 6 2 1 3) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3]) (J:=[4, 4, 4, 4]) 0
  have h := @frozen_sound (ring4 6 2 1 3) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [3, 3, 3, 3] [4, 4, 4, 4] []
    (replacement [38, 39, 0, 37] [117, 118, 111, 114]) [97, 4098, 97, 4096, 99, 4098, 97, 4096] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit2 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 5 ::ₘ fat x1 5 ::ₘ 0)) := by
  have h := (((((kit2p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+8) 1 1 2)) (a:=[0, 2, 3]) kit2p0s x0)).plus (kit2p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+6) 2 1 3)) (a:=[0, 1, 2, 3]) kit2p1s x1)).plus kit2p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit3p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+8) 1 1 2) [] [0, 2, 3] ([3,n+9] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+9]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+8) 1 1 2).rotate 0) (I:=[3,n+9]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 289]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit3p0s (n : ℕ) : Path (ring4 (n+14) 1 1 2) (ring4 (n+8) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+14) 1 1 2)) (m:=(ring4 (n+8) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 14 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit3p1 (n : ℕ) : Path (ring4 8 1 1 2) (ring4 (n+4) 2 1 3) [0, 2, 3] [0, 1, 2, 3] ([3,3,3,3,3,n+7] : List ℕ) ([4, 4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,3,3,n+7]) (J:=[4, 4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 8 1 1 2)) (m:=(ring4 (n+4) 2 1 3).rotate 2) (I:=[3,3,3,3,3,n+7]) (J:=[4, 4, 4, 4, 4, 4, 4]) (false,42) n (ring4 8 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 227, 0, 4098]
    (replacement [42, 41, 0, 44] [129, 124, 132, 133]) rfl (by decide) rfl rfl rfl rfl
theorem kit3p1s (n : ℕ) : Path (ring4 (n+10) 2 1 3) (ring4 (n+4) 2 1 3) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+10) 2 1 3)) (m:=(ring4 (n+4) 2 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 10 2 1 3) [97, 4098, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97, 4096]
    (replacement [0, 41, 42, 43] [123, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit3p2 : Path (ring4 4 2 1 3) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([3, 3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring4 4 2 1 3) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [3, 3] [4, 4] []
    (replacement [34, 35, 0, 33] [105, 106, 99, 102]) [97, 4098, 97, 4096] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit3 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 5 ::ₘ fat x1 3 ::ₘ 0)) := by
  have h := (((((kit3p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+8) 1 1 2)) (a:=[0, 2, 3]) kit3p0s x0)).plus (kit3p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+4) 2 1 3)) (a:=[0, 1, 2, 3]) kit3p1s x1)).plus kit3p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit4p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+7) 1 1 2) [] [0, 2, 3] ([3,n+8] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+7) 1 1 2).rotate 0) (I:=[3,n+8]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 257]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit4p0s (n : ℕ) : Path (ring4 (n+13) 1 1 2) (ring4 (n+7) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+13) 1 1 2)) (m:=(ring4 (n+7) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 13 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit4p1 (n : ℕ) : Path (ring4 7 1 1 2) (ring4 (n+5) 1 1 2) [0, 2, 3] [0, 1, 2, 3] ([3,3,3,n+8,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,n+8,3,3,3]) (J:=[4, 4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 7 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3,3,3,n+8,3,3,3]) (J:=[4, 4, 4, 4, 4, 4, 4]) (false,38) n (ring4 7 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 261, 4100, 101, 4100, 97, 4096, 99, 0]
    (replacement [38, 37, 44, 43] [115, 132, 135, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit4p1s (n : ℕ) : Path (ring4 (n+11) 1 1 2) (ring4 (n+5) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+11) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 11 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit4p2 : Path (ring4 5 1 1 2) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring4 5 1 1 2) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [3] [4, 4] []
    (replacement [0, 34, 34, 33] [102, 103, 104, 100]) [0, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit4 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 4 ::ₘ fat x1 4 ::ₘ 0)) := by
  have h := (((((kit4p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+7) 1 1 2)) (a:=[0, 2, 3]) kit4p0s x0)).plus (kit4p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 1, 2, 3]) kit4p1s x1)).plus kit4p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit5p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+8) 1 1 2) [] [0, 2, 3] ([3,n+9] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+9]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+8) 1 1 2).rotate 0) (I:=[3,n+9]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 289]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit5p0s (n : ℕ) : Path (ring4 (n+14) 1 1 2) (ring4 (n+8) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+14) 1 1 2)) (m:=(ring4 (n+8) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 14 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit5p1 (n : ℕ) : Path (ring4 8 1 1 2) (ring4 (n+2) 2 1 3) [0, 2, 3] [0, 1, 2, 3] ([3,3,3,3,3,n+5] : List ℕ) ([4, 4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,3,3,n+5]) (J:=[4, 4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 8 1 1 2)) (m:=(ring4 (n+2) 2 1 3).rotate 2) (I:=[3,3,3,3,3,n+5]) (J:=[4, 4, 4, 4, 4, 4, 4]) (false,42) n (ring4 8 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 163, 0, 4098]
    (replacement [42, 41, 0, 44] [129, 124, 132, 133]) rfl (by decide) rfl rfl rfl rfl
theorem kit5p1s (n : ℕ) : Path (ring4 (n+8) 2 1 3) (ring4 (n+2) 2 1 3) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+8) 2 1 3)) (m:=(ring4 (n+2) 2 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 8 2 1 3) [97, 4098, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97, 4096]
    (replacement [0, 41, 42, 43] [123, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit5p2 : Path (ring4 2 2 1 3) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 2
  have h := @frozen_sound (ring4 2 2 1 3) ((ring4 1 3 2 2).rotate 2) [0, 1, 2, 3] all8 [] [] []
    (replacement [2, 3, 0, 1] [2, 3, 0, 1]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit5 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 5 ::ₘ fat x1 1 ::ₘ 0)) := by
  have h := (((((kit5p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+8) 1 1 2)) (a:=[0, 2, 3]) kit5p0s x0)).plus (kit5p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+2) 2 1 3)) (a:=[0, 1, 2, 3]) kit5p1s x1)).plus kit5p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit6p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+6) 1 1 2) [] [0, 2, 3] ([3,n+7] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+7]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+6) 1 1 2).rotate 0) (I:=[3,n+7]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 225]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit6p0s (n : ℕ) : Path (ring4 (n+12) 1 1 2) (ring4 (n+6) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+12) 1 1 2)) (m:=(ring4 (n+6) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 12 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit6p1 (n : ℕ) : Path (ring4 6 1 1 2) (ring4 (n+5) 1 1 2) [0, 2, 3] [0, 1, 2, 3] ([3,3,3,3,n+7] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,3,n+7]) (J:=[4, 4, 4, 4, 4]) 0
  exact flex (a:=[0, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 6 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 0) (I:=[3,3,3,3,n+7]) (J:=[4, 4, 4, 4, 4]) (false,40) n (ring4 6 1 1 2) [0, 4096, 4192, 4192, 101, 4100, 97, 4096, 225, 0]
    (replacement [40, 37, 38, 39] [123, 114, 117, 120]) rfl (by decide) rfl rfl rfl rfl
theorem kit6p1s (n : ℕ) : Path (ring4 (n+11) 1 1 2) (ring4 (n+5) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+11) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 11 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit6p2 : Path (ring4 5 1 1 2) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring4 5 1 1 2) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [3] [4, 4] []
    (replacement [0, 34, 34, 33] [102, 103, 104, 100]) [0, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit6 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 3 ::ₘ fat x1 3 ::ₘ 0)) := by
  have h := (((((kit6p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+6) 1 1 2)) (a:=[0, 2, 3]) kit6p0s x0)).plus (kit6p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 1, 2, 3]) kit6p1s x1)).plus kit6p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit7p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+4) 1 1 2) [] [0, 2, 3] ([3,n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+5]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 2, 3]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+4) 1 1 2).rotate 0) (I:=[3,n+5]) (J:=[4]) (false,34) n (ring4 1 2 2 3) [99, 4096, 161]
    (replacement [34, 3, 32, 33] [103, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit7p0s (n : ℕ) : Path (ring4 (n+10) 1 1 2) (ring4 (n+4) 1 1 2) [0, 2, 3] [0, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 2, 3]) (b:=[0, 2, 3]) (l:=(ring4 (n+10) 1 1 2)) (m:=(ring4 (n+4) 1 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 10 1 1 2) [0, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096, 99, 0]
    (replacement [0, 34, 42, 41] [102, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit7p1 (n : ℕ) : Path (ring4 4 1 1 2) (ring2 (n+4) 1) [0, 2, 3] [0, 1] ([n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+5]) (J:=[4]) 0
  exact flex (a:=[0, 2, 3]) (b:=[0, 1]) (l:=(ring4 4 1 1 2)) (m:=(ring2 (n+4) 1).rotate 0) (I:=[n+5]) (J:=[4]) (false,34) n (ring4 4 1 1 2) [0, 4096, 161]
    (replacement [34, 33] [103, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit7p1s (n : ℕ) : Path (ring2 (n+10) 1) (ring2 (n+4) 1) [0, 1] [0, 1] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1]) (l:=(ring2 (n+10) 1)) (m:=(ring2 (n+4) 1).rotate 0) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring2 10 1) [4096, 4192, 4192, 4193, 97, 4096, 97, 4096, 101, 0, 4, 3]
    (replacement [0, 34] [102, 129]) rfl (by decide) rfl rfl rfl rfl
theorem kit7p2 : Path (ring2 4 1) (ring4 1 3 2 2) [0, 1] all8 ([3] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring2 4 1) ((ring4 1 3 2 2).rotate 0) [0, 1] all8 [3] [4, 4] []
    (replacement [0, 33, 33, 32] [99, 100, 101, 97]) [4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit7 (x0 x1 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 1 ::ₘ fat x1 1 ::ₘ 0)) := by
  have h := (((((kit7p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+4) 1 1 2)) (a:=[0, 2, 3]) kit7p0s x0)).plus (kit7p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring2 (n+4) 1)) (a:=[0, 1]) kit7p1s x1)).plus kit7p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit8p0 (n : ℕ) : Path (ring2 2 2) (ring4 (n+3) 1 1 3) [] [0, 3] ([n+4] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[4]) 2
  exact flex (a:=[]) (b:=[0, 3]) (l:=(ring2 2 2)) (m:=(ring4 (n+3) 1 1 3).rotate 2) (I:=[n+4]) (J:=[4]) (false,32) n (ring2 2 2) [4224]
    (replacement [32, 1, 0, 32] [98, 1, 96, 97]) rfl (by decide) rfl rfl rfl rfl
theorem kit8p0s (n : ℕ) : Path (ring4 (n+9) 1 1 3) (ring4 (n+3) 1 1 3) [0, 3] [0, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+9) 1 1 3)) (m:=(ring4 (n+3) 1 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 9 1 1 3) [0, 4192, 4098, 99, 4192, 4098, 99, 97, 4098, 1, 99, 4096]
    (replacement [0, 40, 42, 43] [120, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit8p1 : Path (ring4 3 1 1 3) (ring2 2 2) [0, 3] all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 0
  have h := @frozen_sound (ring4 3 1 1 3) ((ring2 2 2).rotate 0) [0, 3] all8 [] [] []
    (replacement [0, 3] [96, 3]) [0] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit8 (x0 : ℕ) : Piece (ring2 2 2) (ring2 2 2) [] all8 (inputs (fat x0 0 ::ₘ 0)) := by
  have h := (((kit8p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+3) 1 1 3)) (a:=[0, 3]) kit8p0s x0)).plus kit8p1)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty,Nat.reduceAdd,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
theorem kit10p0 (n : ℕ) : Path (ring4 2 2 2 2) (ring6 (n+3) 1 2 2 1 3) [] [0, 5] ([n+4] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[4]) 4
  exact flex (a:=[]) (b:=[0, 5]) (l:=(ring4 2 2 2 2)) (m:=(ring6 (n+3) 1 2 2 1 3).rotate 4) (I:=[n+4]) (J:=[4]) (false,32) n (ring4 2 2 2 2) [4224]
    (replacement [32, 1, 2, 3, 0, 32] [98, 1, 2, 3, 96, 97]) rfl (by decide) rfl rfl rfl rfl
theorem kit10p0s (n : ℕ) : Path (ring6 (n+9) 1 2 2 1 3) (ring6 (n+3) 1 2 2 1 3) [0, 5] [0, 5] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 5]) (b:=[0, 5]) (l:=(ring6 (n+9) 1 2 2 1 3)) (m:=(ring6 (n+3) 1 2 2 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 9 1 2 2 1 3) [4096, 97, 0, 99, 4096, 2, 4192, 4098, 99, 4192, 4098, 99]
    (replacement [0, 38, 43, 41, 41, 42] [114, 129, 130, 124, 126, 127]) rfl (by decide) rfl rfl rfl rfl
theorem kit10p1 (n : ℕ) : Path (ring6 3 1 2 2 1 3) (ring6 (n+3) 1 1 3 2 2) [0, 5] [0, 3, 4, 5] ([n+4] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[4]) 0
  exact flex (a:=[0, 5]) (b:=[0, 3, 4, 5]) (l:=(ring6 3 1 2 2 1 3)) (m:=(ring6 (n+3) 1 1 3 2 2).rotate 0) (I:=[n+4]) (J:=[4]) (false,33) n (ring6 3 1 2 2 1 3) [4096, 129]
    (replacement [33, 3, 4, 5, 0, 32] [100, 3, 4, 5, 96, 99]) rfl (by decide) rfl rfl rfl rfl
theorem kit10p1s (n : ℕ) : Path (ring6 (n+9) 1 1 3 2 2) (ring6 (n+3) 1 1 3 2 2) [0, 3, 4, 5] [0, 3, 4, 5] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 3, 4, 5]) (b:=[0, 3, 4, 5]) (l:=(ring6 (n+9) 1 1 3 2 2)) (m:=(ring6 (n+3) 1 1 3 2 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 9 1 1 3 2 2) [0, 4192, 4098, 97, 4096, 99, 0, 99, 4096, 2, 4193, 4192]
    (replacement [0, 40, 42, 43, 43, 42] [123, 126, 129, 130, 131, 128]) rfl (by decide) rfl rfl rfl rfl
theorem kit10p2 : Path (ring6 3 1 1 3 2 2) (ring4 2 2 2 2) [0, 3, 4, 5] all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 0
  have h := @frozen_sound (ring6 3 1 1 3 2 2) ((ring4 2 2 2 2).rotate 0) [0, 3, 4, 5] all8 [] [] []
    (replacement [0, 3, 4, 5] [96, 3, 4, 5]) [0] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit10 (x0 x1 : ℕ) : Piece (ring4 2 2 2 2) (ring4 2 2 2 2) [] all8 (inputs (fat x0 0 ::ₘ fat x1 0 ::ₘ 0)) := by
  have h := (((((kit10p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring6 (n+3) 1 2 2 1 3)) (a:=[0, 5]) kit10p0s x0)).plus (kit10p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring6 (n+3) 1 1 3 2 2)) (a:=[0, 3, 4, 5]) kit10p1s x1)).plus kit10p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit11p0 (n : ℕ) : Path (ring4 2 2 2 2) (ring6 (n+7) 1 1 3 1 2) [] [0, 3, 4, 5] ([3,n+8] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+8]) (J:=[4, 4]) 0
  exact flex (a:=[]) (b:=[0, 3, 4, 5]) (l:=(ring4 2 2 2 2)) (m:=(ring6 (n+7) 1 1 3 1 2).rotate 0) (I:=[3,n+8]) (J:=[4, 4]) (false,34) n (ring4 2 2 2 2) [4192, 4098, 257]
    (replacement [34, 3, 0, 32, 32, 33] [103, 3, 96, 97, 99, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit11p0s (n : ℕ) : Path (ring6 (n+13) 1 1 3 1 2) (ring6 (n+7) 1 1 3 1 2) [0, 3, 4, 5] [0, 3, 4, 5] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 3, 4, 5]) (b:=[0, 3, 4, 5]) (l:=(ring6 (n+13) 1 1 3 1 2)) (m:=(ring6 (n+7) 1 1 3 1 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 13 1 1 3 1 2) [0, 97, 4096, 2, 4192, 4098, 99, 4192, 4098, 99, 97, 4100]
    (replacement [0, 36, 41, 43, 42, 40] [108, 123, 129, 130, 127, 121]) rfl (by decide) rfl rfl rfl rfl
theorem kit11p1 : Path (ring6 7 1 1 3 1 2) (ring4 2 2 2 2) [0, 3, 4, 5] all8 ([3, 3, 3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3]) (J:=[4, 4, 4]) 0
  have h := @frozen_sound (ring6 7 1 1 3 1 2) ((ring4 2 2 2 2).rotate 0) [0, 3, 4, 5] all8 [3, 3, 3] [4, 4, 4] []
    (replacement [38, 37, 0, 36] [115, 112, 108, 114]) [0, 97, 4096, 2, 4192, 4098, 99] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit11 (x0 : ℕ) : Piece (ring4 2 2 2 2) (ring4 2 2 2 2) [] all8 (inputs (fat x0 4 ::ₘ 0)) := by
  have h := (((kit11p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring6 (n+7) 1 1 3 1 2)) (a:=[0, 3, 4, 5]) kit11p0s x0)).plus kit11p1)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit12p0 (n : ℕ) : Path (ring2 3 3) (ring6 (n+3) 2 2 2 2 1) [] [0, 1, 2, 3, 4] ([3,3,n+4] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,n+4]) (J:=[4, 4]) 0
  exact flex (a:=[]) (b:=[0, 1, 2, 3, 4]) (l:=(ring2 3 3)) (m:=(ring6 (n+3) 2 2 2 2 1).rotate 0) (I:=[3,3,n+4]) (J:=[4, 4]) (false,34) n (ring2 3 3) [4192, 4192, 133]
    (replacement [34, 33, 33, 32, 32, 1] [103, 100, 101, 97, 98, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit12p0s (n : ℕ) : Path (ring6 (n+9) 2 2 2 2 1) (ring6 (n+3) 2 2 2 2 1) [0, 1, 2, 3, 4] [0, 1, 2, 3, 4] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 4
  exact flex (a:=[0, 1, 2, 3, 4]) (b:=[0, 1, 2, 3, 4]) (l:=(ring6 (n+9) 2 2 2 2 1)) (m:=(ring6 (n+3) 2 2 2 2 1).rotate 4) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 9 2 2 2 2 1) [4100, 101, 4100, 101, 4100, 99, 3, 3, 4096, 4192, 4193, 97]
    (replacement [0, 41, 42, 42, 43, 40] [123, 126, 127, 129, 130, 121]) rfl (by decide) rfl rfl rfl rfl
theorem kit12p1 (n : ℕ) : Path (ring6 3 2 2 2 2 1) (ring6 (n+7) 1 1 2 1 2) [0, 1, 2, 3, 4] [0, 1, 2, 3, 4, 5] ([3,3,n+8] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,n+8]) (J:=[4, 4, 4]) 0
  exact flex (a:=[0, 1, 2, 3, 4]) (b:=[0, 1, 2, 3, 4, 5]) (l:=(ring6 3 2 2 2 2 1)) (m:=(ring6 (n+7) 1 1 2 1 2).rotate 0) (I:=[3,3,n+8]) (J:=[4, 4, 4]) (false,37) n (ring6 3 2 2 2 2 1) [4100, 101, 4100, 97, 4096, 257]
    (replacement [37, 1, 2, 34, 35, 36] [112, 1, 102, 105, 108, 111]) rfl (by decide) rfl rfl rfl rfl
theorem kit12p1s (n : ℕ) : Path (ring6 (n+13) 1 1 2 1 2) (ring6 (n+7) 1 1 2 1 2) [0, 1, 2, 3, 4, 5] [0, 1, 2, 3, 4, 5] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 4
  exact flex (a:=[0, 1, 2, 3, 4, 5]) (b:=[0, 1, 2, 3, 4, 5]) (l:=(ring6 (n+13) 1 1 2 1 2)) (m:=(ring6 (n+7) 1 1 2 1 2).rotate 4) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 13 1 1 2 1 2) [0, 0, 4096, 4193, 4192, 101, 4192, 4098, 97, 4096, 101, 0]
    (replacement [0, 34, 37, 38, 42, 41] [102, 111, 114, 126, 129, 124]) rfl (by decide) rfl rfl rfl rfl
theorem kit12p2 : Path (ring6 7 1 1 2 1 2) (ring2 3 3) [0, 1, 2, 3, 4, 5] all8 ([] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[4]) 0
  have h := @frozen_sound (ring6 7 1 1 2 1 2) ((ring2 3 3).rotate 0) [0, 1, 2, 3, 4, 5] all8 [] [4] []
    (replacement [0, 34] [102, 103]) [0, 0, 4096] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit12 (x0 x1 : ℕ) : Piece (ring2 3 3) (ring2 3 3) [] all8 (inputs (fat x0 0 ::ₘ fat x1 4 ::ₘ 0)) := by
  have h := (((((kit12p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring6 (n+3) 2 2 2 2 1)) (a:=[0, 1, 2, 3, 4]) kit12p0s x0)).plus (kit12p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring6 (n+7) 1 1 2 1 2)) (a:=[0, 1, 2, 3, 4, 5]) kit12p1s x1)).plus kit12p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit13p0 (n : ℕ) : Path (ring2 2 2) (ring4 (n+4) 1 1 3) [] [0, 3] ([n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+5]) (J:=[4]) 2
  exact flex (a:=[]) (b:=[0, 3]) (l:=(ring2 2 2)) (m:=(ring4 (n+4) 1 1 3).rotate 2) (I:=[n+5]) (J:=[4]) (false,32) n (ring2 2 2) [4256]
    (replacement [32, 1, 0, 32] [98, 1, 96, 97]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p0s (n : ℕ) : Path (ring4 (n+10) 1 1 3) (ring4 (n+4) 1 1 3) [0, 3] [0, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+10) 1 1 3)) (m:=(ring4 (n+4) 1 1 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 10 1 1 3) [0, 4192, 4098, 99, 4192, 4098, 99, 97, 4098, 1, 99, 4096]
    (replacement [0, 40, 42, 43] [120, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p1 (n : ℕ) : Path (ring4 4 1 1 3) (ring4 (n+3) 1 2 3) [0, 3] [0, 1, 2, 3] ([n+4] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[4]) 2
  exact flex (a:=[0, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 4 1 1 3)) (m:=(ring4 (n+3) 1 2 3).rotate 2) (I:=[n+4]) (J:=[4]) (false,33) n (ring4 4 1 1 3) [0, 4224]
    (replacement [33, 3, 0, 33] [101, 3, 99, 100]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p1s (n : ℕ) : Path (ring4 (n+9) 1 2 3) (ring4 (n+3) 1 2 3) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+9) 1 2 3)) (m:=(ring4 (n+3) 1 2 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 9 1 2 3) [4096, 97, 4192, 4098, 99, 97, 4098, 1, 99, 4096, 2, 4193]
    (replacement [0, 41, 43, 43] [126, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p2 (n : ℕ) : Path (ring4 3 1 2 3) (ring4 (n+6) 2 2 2) [0, 1, 2, 3] [0, 1, 2, 3] ([n+7] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[4]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 3 1 2 3)) (m:=(ring4 (n+6) 2 2 2).rotate 0) (I:=[n+7]) (J:=[4]) (false,33) n (ring4 3 1 2 3) [4096, 225]
    (replacement [33, 3, 0, 32] [100, 3, 96, 99]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p2s (n : ℕ) : Path (ring4 (n+12) 2 2 2) (ring4 (n+6) 2 2 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+12) 2 2 2)) (m:=(ring4 (n+6) 2 2 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 12 2 2 2) [4192, 4098, 97, 4096, 99, 0, 99, 4096, 2, 4192, 4098, 99]
    (replacement [0, 41, 43, 42] [123, 129, 130, 127]) rfl (by decide) rfl rfl rfl rfl
theorem kit13p3 : Path (ring4 6 2 2 2) (ring2 2 2) [0, 1, 2, 3] all8 ([3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3]) (J:=[4, 4, 4, 4]) 0
  have h := @frozen_sound (ring4 6 2 2 2) ((ring2 2 2).rotate 0) [0, 1, 2, 3] all8 [3, 3, 3, 3] [4, 4, 4, 4] []
    (replacement [0, 39] [120, 118]) [4192, 4098, 97, 4096, 99, 0, 99, 4096, 2] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit13 (x0 x1 x2 : ℕ) : Piece (ring2 2 2) (ring2 2 2) [] all8 (inputs (fat x0 1 ::ₘ fat x1 0 ::ₘ fat x2 3 ::ₘ 0)) := by
  have h := (((((((kit13p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+4) 1 1 3)) (a:=[0, 3]) kit13p0s x0)).plus (kit13p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+3) 1 2 3)) (a:=[0, 1, 2, 3]) kit13p1s x1)).plus (kit13p2 (6*x2))).plus (Path.repeat6 (l:=fun n => (ring4 (n+6) 2 2 2)) (a:=[0, 1, 2, 3]) kit13p2s x2)).plus kit13p3)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit15p0 (n : ℕ) : Path (ring2 4 2) (ring4 (n+4) 2 2 2) [] [0, 1, 3] ([3,n+5] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,n+5]) (J:=[4, 4]) 0
  exact flex (a:=[]) (b:=[0, 1, 3]) (l:=(ring2 4 2)) (m:=(ring4 (n+4) 2 2 2).rotate 0) (I:=[3,n+5]) (J:=[4, 4]) (false,34) n (ring2 4 2) [4192, 4098, 163]
    (replacement [34, 33, 0, 32] [103, 100, 96, 102]) rfl (by decide) rfl rfl rfl rfl
theorem kit15p0s (n : ℕ) : Path (ring4 (n+10) 2 2 2) (ring4 (n+4) 2 2 2) [0, 1, 3] [0, 1, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 3]) (b:=[0, 1, 3]) (l:=(ring4 (n+10) 2 2 2)) (m:=(ring4 (n+4) 2 2 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 10 2 2 2) [4192, 4098, 97, 4096, 99, 0, 99, 4096, 2, 4192, 4098, 99]
    (replacement [0, 41, 43, 42] [123, 129, 130, 127]) rfl (by decide) rfl rfl rfl rfl
theorem kit15p1 (n : ℕ) : Path (ring4 4 2 2 2) (ring4 (n+6) 1 2 1) [0, 1, 3] [0, 1, 2, 3] ([3,3,3,n+7] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,n+7]) (J:=[4, 4, 4]) 0
  exact flex (a:=[0, 1, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 4 2 2 2)) (m:=(ring4 (n+6) 1 2 1).rotate 0) (I:=[3,3,3,n+7]) (J:=[4, 4, 4]) (false,38) n (ring4 4 2 2 2) [4192, 4098, 97, 4096, 99, 0, 227]
    (replacement [38, 35, 0, 32] [115, 106, 96, 114]) rfl (by decide) rfl rfl rfl rfl
theorem kit15p1s (n : ℕ) : Path (ring4 (n+12) 1 2 1) (ring4 (n+6) 1 2 1) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+12) 1 2 1)) (m:=(ring4 (n+6) 1 2 1).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 12 1 2 1) [4096, 1, 4192, 4098, 99, 4192, 4098, 99, 97, 4098, 1, 99]
    (replacement [0, 41, 43, 38] [123, 129, 130, 115]) rfl (by decide) rfl rfl rfl rfl
theorem kit15p2 : Path (ring4 6 1 2 1) (ring2 4 2) [0, 1, 2, 3] all8 ([] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[4]) 0
  have h := @frozen_sound (ring4 6 1 2 1) ((ring2 4 2).rotate 0) [0, 1, 2, 3] all8 [] [4] []
    (replacement [0, 32] [96, 99]) [4096, 1] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit15 (x0 x1 : ℕ) : Piece (ring2 4 2) (ring2 4 2) [] all8 (inputs (fat x0 1 ::ₘ fat x1 3 ::ₘ 0)) := by
  have h := (((((kit15p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+4) 2 2 2)) (a:=[0, 1, 3]) kit15p0s x0)).plus (kit15p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring4 (n+6) 1 2 1)) (a:=[0, 1, 2, 3]) kit15p1s x1)).plus kit15p2)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem kit16p0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+3) 1 2 2) [] [0] ([n+4] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[]) 0
  exact flex (a:=[]) (b:=[0]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+3) 1 2 2).rotate 0) (I:=[n+4]) (J:=[]) (false,32) n (ring4 1 2 2 3) [131]
    (replacement [32, 1, 2, 3] [97, 1, 2, 96]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p0s (n : ℕ) : Path (ring4 (n+9) 1 2 2) (ring4 (n+3) 1 2 2) [0] [0] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0]) (b:=[0]) (l:=(ring4 (n+9) 1 2 2)) (m:=(ring4 (n+3) 1 2 2).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 9 1 2 2) [4096, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97, 4096, 99]
    (replacement [0, 40, 43, 42] [120, 129, 130, 127]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p1 (n : ℕ) : Path (ring4 3 1 2 2) (ring6 (n+3) 2 1 2 1 3) [0] [0, 1, 4, 5] ([n+4] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4]) (J:=[4, 4]) 4
  exact flex (a:=[0]) (b:=[0, 1, 4, 5]) (l:=(ring4 3 1 2 2)) (m:=(ring6 (n+3) 2 1 2 1 3).rotate 4) (I:=[n+4]) (J:=[4, 4]) (false,33) n (ring4 3 1 2 2) [4096, 4224]
    (replacement [33, 32, 2, 3, 0, 33] [101, 97, 2, 3, 99, 100]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p1s (n : ℕ) : Path (ring6 (n+9) 2 1 2 1 3) (ring6 (n+3) 2 1 2 1 3) [0, 1, 4, 5] [0, 1, 4, 5] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 4
  exact flex (a:=[0, 1, 4, 5]) (b:=[0, 1, 4, 5]) (l:=(ring6 (n+9) 2 1 2 1 3)) (m:=(ring6 (n+3) 2 1 2 1 3).rotate 4) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 9 2 1 2 1 3) [97, 0, 2, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096]
    (replacement [0, 36, 37, 41, 42, 43] [108, 111, 123, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p2 (n : ℕ) : Path (ring6 3 2 1 2 1 3) (ring4 (n+5) 2 2 3) [0, 1, 4, 5] [0, 1, 2, 3] ([n+8] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+8]) (J:=[4]) 2
  exact flex (a:=[0, 1, 4, 5]) (b:=[0, 1, 2, 3]) (l:=(ring6 3 2 1 2 1 3)) (m:=(ring4 (n+5) 2 2 3).rotate 2) (I:=[n+8]) (J:=[4]) (false,32) n (ring6 3 2 1 2 1 3) [257, 0, 4098]
    (replacement [32, 5, 0, 34] [99, 5, 102, 103]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p2s (n : ℕ) : Path (ring4 (n+11) 2 2 3) (ring4 (n+5) 2 2 3) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+11) 2 2 3)) (m:=(ring4 (n+5) 2 2 3).rotate 2) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 11 2 2 3) [4192, 4098, 97, 99, 4096, 97, 4096, 99, 0, 2, 4096, 4193]
    (replacement [0, 42, 43, 43] [126, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p3 (n : ℕ) : Path (ring4 5 2 2 3) (ring4 (n+1) 3 2 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3,3,3,n+4,3] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3,3,3,n+4,3]) (J:=[4, 4, 4, 4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 5 2 2 3)) (m:=(ring4 (n+1) 3 2 2).rotate 2) (I:=[3,3,3,n+4,3]) (J:=[4, 4, 4, 4, 4]) (false,37) n (ring4 5 2 2 3) [4194, 101, 4100, 97, 4096, 129, 4096, 99, 4096, 4]
    (replacement [37, 38, 0, 40] [114, 115, 123, 121]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p3s (n : ℕ) : Path (ring4 (n+7) 3 2 2) (ring4 (n+1) 3 2 2) [0, 1, 2, 3] [0, 1, 2, 3] ([3, 3, 3, 3, 3, 3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+7) 3 2 2)) (m:=(ring4 (n+1) 3 2 2).rotate 0) (I:=[3, 3, 3, 3, 3, 3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 3 2 2) [4195, 4100, 101, 97, 4100, 101, 4100, 99, 3, 3, 4096, 4192]
    (replacement [0, 43, 43, 42] [129, 130, 131, 127]) rfl (by decide) rfl rfl rfl rfl
theorem kit16p4 : Path (ring4 1 3 2 2) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[]) 0
  have h := @frozen_sound (ring4 1 3 2 2) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [] [] []
    (replacement [0, 1, 2, 3] [0, 1, 2, 3]) [] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem kit16 (x0 x1 x2 x3 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (inputs (fat x0 0 ::ₘ fat x1 0 ::ₘ fat x2 4 ::ₘ fat x3 0 ::ₘ 0)) := by
  have h := (((((((((kit16p0 (6*x0)).plus (Path.repeat6 (l:=fun n => (ring4 (n+3) 1 2 2)) (a:=[0]) kit16p0s x0)).plus (kit16p1 (6*x1))).plus (Path.repeat6 (l:=fun n => (ring6 (n+3) 2 1 2 1 3)) (a:=[0, 1, 4, 5]) kit16p1s x1)).plus (kit16p2 (6*x2))).plus (Path.repeat6 (l:=fun n => (ring4 (n+5) 2 2 3)) (a:=[0, 1, 2, 3]) kit16p2s x2)).plus (kit16p3 (6*x3))).plus (Path.repeat6 (l:=fun n => (ring4 (n+1) 3 2 2)) (a:=[0, 1, 2, 3]) kit16p3s x3)).plus kit16p4)
  apply Path.wrap h
  · simp only [head_inputs,inputs_empty]
    simp only [Nat.reduceAdd,← Multiset.singleton_add,Multiset.replicate_succ,Multiset.replicate_zero,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem Piece.merge {l m n : List Slot} {A B : Multiset ℕ}
    (h : Piece l m [] all8 (inputs A)) (k : Piece m n [] all8 (inputs B)) :
    Piece l n [] all8 (inputs (A+B)) := by
  rw [inputs_add]
  exact (h.weaken (fun _ h => h) (List.nil_subset _)).seq k
theorem Pure.extras {Z : Multiset ℕ} (h : Pure Z) :
    Piece (ring2 2 2) (ring2 2 2) [] [] (inputs Z) := by
  induction Z using Multiset.induction_on with
  | empty => rw [inputs_empty]; exact Piece.nil _ _
  | cons x Z ih =>
    obtain ⟨e,hz⟩ := h.cons
    have g := (kit8 (x/6)).weaken (fun _ h => h) (List.nil_subset _)
    have m := g.seq (ih hz)
    rw [← inputs_add,Multiset.cons_add,zero_add,← e] at m
    exact m
theorem just_zero {Z : Multiset ℕ} (h : Pure Z) : Done Z := by
  induction Z using Multiset.induction_on with
  | empty =>
    intro x I e
    rw [inputs_empty] at e
    simp at e
  | cons x Z _ =>
    obtain ⟨e,hz⟩ := h.cons
    have m := hz.extras.seq (kit8 (x/6))
    rw [← inputs_add,add_comm,Multiset.cons_add,zero_add,← e] at m
    exact m.endgame (close2 2 2) (by decide)

theorem one_three (x y : ℕ) {Z : Multiset ℕ} (h : Pure Z) :
    Done (fat x 1 ::ₘ fat y 3 ::ₘ Z) := by
  induction Z using Multiset.induction_on with
  | empty => exact (kit15 x y).endgame (close2 4 2) (by decide)
  | cons z Z _ =>
    obtain ⟨e,hz⟩ := h.cons
    have m := hz.extras.seq (kit13 x (z/6) y)
    rw [← inputs_add,add_comm,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,zero_add,← e,
      Multiset.cons_swap z] at m
    exact m.endgame (close2 2 2) (by decide)

theorem only_four (x : ℕ) {Z : Multiset ℕ} (h : Pure Z) :
    Done (fat x 4 ::ₘ Z) := by
  induction Z using Multiset.induction_on with
  | empty => exact (kit11 x).endgame (close4 2 2 2 2) (by decide)
  | cons a U _ =>
    obtain ⟨ea,hu⟩ := h.cons
    induction U using Multiset.induction_on with
    | empty => rw [Multiset.cons_swap,ea]; exact (kit12 _ x).endgame (close2 3 3) (by decide)
    | cons b V _ =>
      obtain ⟨eb,hv⟩ := hu.cons
      induction V using Multiset.induction_on with
      | empty =>
        have m := (kit11 x).merge (kit10 (a/6) (b/6))
        rw [Multiset.cons_add,zero_add,← ea,← eb] at m
        exact m.endgame (close4 2 2 2 2) (by decide)
      | cons c W _ =>
        have ec := hv.cons.1
        have g := Gold.even (3*(a/6+b/6+x+c/6)+2)
          (by simp only [Multiset.sum_cons,Multiset.sum_zero,fat]; omega)
          (kit16 (a/6) (b/6) x (c/6))
        have t := g W
        rw [Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,Multiset.cons_add,zero_add,
          ← ea,← eb,← ec,Multiset.cons_swap b,Multiset.cons_swap a] at t
        exact t
theorem g34 (a b : ℕ) : Gold (fat a 3 ::ₘ fat b 4 ::ₘ 0) := by
  apply Gold.odd (3*(a+b)+3) _ (kit0 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g2 (a : ℕ) : Gold (fat a 2 ::ₘ 0) := by
  apply Gold.even (3*(a)+1) _ (kit1 a)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g55 (a b : ℕ) : Gold (fat a 5 ::ₘ fat b 5 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+5) _ (kit2 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g53 (a b : ℕ) : Gold (fat a 5 ::ₘ fat b 3 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+4) _ (kit3 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g44 (a b : ℕ) : Gold (fat a 4 ::ₘ fat b 4 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+4) _ (kit4 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g51 (a b : ℕ) : Gold (fat a 5 ::ₘ fat b 1 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+3) _ (kit5 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g33 (a b : ℕ) : Gold (fat a 3 ::ₘ fat b 3 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+3) _ (kit6 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega
theorem g11 (a b : ℕ) : Gold (fat a 1 ::ₘ fat b 1 ::ₘ 0) := by
  apply Gold.even (3*(a+b)+1) _ (kit7 a b)
  simp only [Multiset.sum_cons,Multiset.sum_zero,fat]
  omega

theorem every (A : Multiset ℕ) : Done A := by
  by_cases g : Gold A
  · simpa using g 0
  obtain ⟨U,V,W,T,Z,rfl,u,v,w,t,z⟩ := shape g g2 g11 g33 g44 g55
  have hz := z.even
  rcases u with rfl|⟨a,rfl⟩ <;> rcases v with rfl|⟨b,rfl⟩ <;>
    rcases w with rfl|⟨c,rfl⟩ <;> rcases t with rfl|⟨d,rfl⟩ <;>
    simp only [zero_add,Multiset.singleton_add] at g ⊢
  · exact just_zero z
  · exact Done.odd (3*d+2+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · exact only_four c z
  · exact Done.odd (3*c+3*d+4+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · exact Done.odd (3*b+1+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · rw [Multiset.cons_swap] at g; exact (g ((g53 d b).two Z)).elim
  · exact (g ((g34 b c).two Z)).elim
  · exact (g ((g34 b c).two _)).elim
  · exact Done.odd (3*a+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · rw [Multiset.cons_swap] at g; exact (g ((g51 d a).two Z)).elim
  · exact Done.odd (3*a+3*c+2+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · exfalso
    apply g
    rw [Multiset.cons_swap (fat c 4),Multiset.cons_swap (fat a 1)]
    exact (g51 d a).two _
  · exact one_three a b z
  · exact Done.odd (3*a+3*b+3*d+4+Z.sum/2) (by simp only [Multiset.sum_cons,fat]; omega)
  · exfalso
    apply g
    rw [← Multiset.singleton_add,add_comm]
    exact ((g34 b c).two Z).add ({fat a 1} : Multiset ℕ)
  · exfalso
    apply g
    rw [← Multiset.singleton_add,add_comm]
    exact ((g34 b c).two (fat d 5 ::ₘ Z)).add ({fat a 1} : Multiset ℕ)

theorem minimum_three {x : ℕ} {I J : Multiset ℕ}
    (good : ∀ a ∈ x ::ₘ I, 3 ≤ a) (four : ∀ b ∈ J, b = 4)
    (hx : x + I.sum = 2*(I.card + J.card + 2)) (hy : 4 + J.sum = x + I.sum) :
    P x 4 I J := by
  have ej := Multiset.eq_replicate_of_mem four
  have sj : J.sum = J.card*4 := by
    conv_lhs => rw [ej]
    simp
  obtain ⟨A,e,t⟩ := sort3 _ good
  have bal : (x ::ₘ I).count 3 = A.sum := by
    rw [Multiset.sum_cons,Multiset.card_cons] at t
    omega
  rw [bal] at e
  rw [ej,show J.card = I.card by omega]
  exact every A x I e.symm
namespace Mix
abbrev Axis := Option Bool
def lane (s : Axis) (n : ℕ) :=
  match s with
  | none => ring2 (n+1) 3
  | some o => state o n
def known (s : Axis) : Mask :=
  match s with
  | none => [0,1]
  | some o => active o
theorem known_sub (s : Axis) : known s ⊆ all8 := by
  rcases s with _|(_|_) <;> decide

theorem charge (s : Axis) (n : ℕ) : Piece (lane s 0) (lane s n) [] (known s) {n+4} := by
  cases s with
  | some o => exact load o n
  | none =>
    exact flex (l:=lane none 0) (m:=lane none n) (a:=[]) (b:=[0,1])
      (I:=[n+4]) (J:=[4]) (false,32) n (lane none 0) [129,4096]
      (replacement [32,33] [99,100])
      rfl (by decide) rfl rfl rfl rfl
theorem dropIn (o : Bool) (n : ℕ) :
    Piece (state o (n+2)) (lane none n) (active o) all8 {2} := by
  cases o
  · exact flex (l:=state false (n+2)) (m:=lane none n) (a:=[2,3]) (b:=all8)
      (I:=[2]) (J:=[4]) (false,2) n (state false 2) [67,3,4096]
      (replacement [2,34] [102,103])
      rfl (by decide) rfl rfl rfl rfl
  · exact flex (l:=state true (n+2)) (m:=lane none n) (a:=[1,2]) (b:=all8)
      (I:=[2]) (J:=[4]) (false,2) n (state true 2) [67,2,4096]
      (replacement [2,34] [102,103])
      rfl (by decide) rfl rfl rfl rfl

theorem leave (o : Bool) (n : ℕ) :
    Piece (lane none (n+2)) (state o n) [0,1] all8 {2} := by
  cases o
  · have h := flex (l:=lane none (n+2)) (m:=(state false n).rotate 2) (a:=[0,1]) (b:=all8)
      (I:=[2]) (J:=[4]) (false,0) n (lane none 2) [4160]
      (replacement [32,1,0,32] [98,1,96,97])
      rfl (by decide) rfl rfl rfl rfl
    exact h.turn (List.rotate_perm _ _)
  · exact flex (l:=lane none (n+2)) (m:=state true n) (a:=[0,1]) (b:=all8)
      (I:=[2]) (J:=[4]) (false,0) n (lane none 2) [4161]
      (replacement [32,32,0,1] [97,98,0,96])
      rfl (by decide) rfl rfl rfl rfl
theorem depart (o : Bool) : Piece (lane none 1) (state o 0) [0,1] all8 {3} := by
  cases o
  · have h := @frozen_sound (lane none 1) ((state false 0).rotate 2) [0,1] all8 [3] [4] []
      (replacement [0,1,32,32] [0,96,97,98]) [4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h.turn (List.rotate_perm _ _)
  · have h := @frozen_sound (lane none 1) (state true 0) [0,1] all8 [3] [4] []
      (replacement [0,32,32,1] [96,97,98,1]) [4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
theorem crossing (s : Axis) (n : ℕ) :
    Piece (lane s 1) (lane s n) (known s) all8 ({2}+{n+5}) := by
  rcases s with _|(_|_)
  · exact flex (l:=lane none 1) (m:=lane none n) (a:=[0,1]) (b:=all8)
      (I:=[2,n+5]) (J:=[4,4]) (false,33) n (lane none 1) [4160,161,0,4096]
      (replacement [33,35] [105,106])
      rfl (by decide) rfl rfl rfl rfl
  · have h := flex (l:=state false 1) (m:=(state false n).rotate 2) (a:=[2,3]) (b:=all8)
      (I:=[n+5,2]) (J:=[4,4]) (false,32) n (state false 1) [4257,4162,3,3]
      (replacement [2,33,32,32] [99,105,97,98])
      rfl (by decide) rfl rfl rfl rfl
    rw [add_comm]
    exact h.turn (List.rotate_perm _ _)
  · have h := flex (l:=state true 1) (m:=(state true n).rotate 2) (a:=[1,2]) (b:=all8)
      (I:=[2,n+5]) (J:=[4,4]) (false,33) n (state true 1) [4161,4258,2,0]
      (replacement [2,33,33,32] [99,100,105,98])
      rfl (by decide) rfl rfl rfl rfl
    exact h.turn (List.rotate_perm _ _)
abbrev Bag := Multiset ℕ
abbrev low (n d : ℕ) := Multiset.replicate n d
def pile (A : Bag) (c d : ℕ) : Bag := A.map (fun n => n+4) + low c 2 + low d 3
theorem pile_more (x : ℕ) (A : Bag) (c d : ℕ) :
    pile (x ::ₘ A) c d = {x+4} + pile A c d := by
  unfold pile
  rw [Multiset.map_cons,Multiset.cons_add,Multiset.cons_add,Multiset.singleton_add]
theorem pile_two (A : Bag) (c d : ℕ) : pile A (c+1) d = {2} + pile A c d := by
  unfold pile low
  rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.cons_add,Multiset.singleton_add]
theorem pile_three (A : Bag) (c d : ℕ) : pile A c (d+1) = {3} + pile A c d := by
  unfold pile low
  rw [Multiset.replicate_succ,Multiset.add_cons,Multiset.singleton_add]
theorem pile_join (A B : Bag) (c d e f : ℕ) :
    pile (A+B) (c+e) (d+f) = pile A c d + pile B e f := by
  simp only [pile,low,Multiset.map_add,Multiset.replicate_add]
  ac_rfl
theorem some_pos {A : Bag} (h : 0 < A.sum) :
    ∃ n B, A = (n+1) ::ₘ B := by
  induction A using Multiset.induction_on with
  | empty => simp at h
  | cons x A ih =>
    cases x with
    | zero =>
      rw [Multiset.sum_cons,zero_add] at h
      obtain ⟨n,B,rfl⟩ := ih h
      exact ⟨n,0 ::ₘ B,Multiset.cons_swap ..⟩
    | succ x => exact ⟨x,A,rfl⟩

def start (s : Axis) (n : ℕ) : Mask := if n=0 then [] else known s
theorem start_le (s : Axis) (n : ℕ) : start s n ⊆ known s := by
  unfold start
  split
  · exact List.nil_subset _
  · exact fun _ h => h
theorem start_all (s : Axis) (n : ℕ) : start s n ⊆ all8 :=
  fun _ h => known_sub s (start_le s n h)
theorem connect {a : Mask} {l r u : List Slot} {I J : Bag} {s : Axis} {n : ℕ}
    (h : Piece l r a all8 I) (k : Piece r u (start s n) [] J) :
    Piece l u a [] (I+J) := (h.weaken (fun _ h => h) (start_all s n)).seq k

theorem route (A : Bag) (c d n : ℕ) (s : Axis) (balance : A.sum + n = 2*c + d)
    (ready : d ≠ 0 → s ≠ none) :
    ∃ t : Axis, (d = 0 → s ≠ some true → t ≠ some true) ∧
      Piece (lane s n) (lane t 0) (start s n) [] (pile A c d) := by
  cases n with
  | zero =>
    by_cases z : A = 0
    · subst A
      simp only [Multiset.sum_zero] at balance
      obtain ⟨rfl,rfl⟩ : c = 0 ∧ d = 0 := by omega
      exact ⟨s,fun _ h => h,by simpa [pile,low,start] using Piece.nil (lane s 0) []⟩
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero z
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.sum_cons] at balance
    obtain ⟨t,ht,p⟩ := route B c d x s (by omega) ready
    rw [pile_more]
    exact ⟨t,ht,((charge s x).weaken (fun _ h => h) (start_le s x)).seq p⟩
  | succ n =>
    cases d with
    | succ d =>
      cases s with
      | none => exact (ready (by omega) rfl).elim
      | some o =>
        obtain ⟨t,_,p⟩ := route A c d n (some (!o)) (by omega) (by simp)
        rw [pile_three]
        exact ⟨t,by simp,connect (tick o n) p⟩
    | zero =>
      cases c with
      | zero => omega
      | succ c =>
        cases n with
        | zero =>
          obtain ⟨k,B,rfl⟩ := some_pos (A:=A) (by omega)
          rw [Multiset.sum_cons] at balance
          obtain ⟨t,ht,p⟩ := route B c 0 k s (by omega) (by simp)
          rw [pile_two,pile_more,← add_assoc]
          exact ⟨t,ht,connect (crossing s k) p⟩
        | succ n =>
          cases s with
          | none =>
            obtain ⟨t,ht,p⟩ := route A c 0 n (some false) (by omega) (by simp)
            rw [pile_two]
            exact ⟨t,fun _ _ => ht rfl (by decide),
              connect (leave false n) p⟩
          | some o =>
            obtain ⟨t,ht,p⟩ := route A c 0 n none (by omega) (by simp)
            rw [pile_two]
            exact ⟨t,fun _ _ => ht rfl (by decide),connect (dropIn o n) p⟩
termination_by A.card + c + d
decreasing_by
  all_goals subst_vars
  all_goals first | omega | (rw [Multiset.card_cons]; omega)
theorem bind {a : Mask} {l r u : List Slot} {I J : Bag} {b : Mask}
    (h : Piece l r a all8 I) (k : Piece r u b all8 J) (hb : b ⊆ all8) :
    Piece l u a all8 (I+J) := (h.weaken (fun _ h => h) hb).seq k

theorem finalP (o p : Bool) (d : ℕ) :
    Piece (state o (d+3)) (state p 0) (active o) all8
      ({2} + low (d+1) 3) := by
  induction d generalizing o with
  | zero =>
    exact bind (dropIn o 1) (depart p) (by decide)
  | succ d ih =>
    have k := bind (tick o (d+3)) (ih (!o)) (known_sub (some (!o)))
    rw [← add_assoc,add_comm ({3}:Bag),add_assoc,Multiset.singleton_add] at k
    exact k

theorem undo (n : ℕ) (o : Bool) : ∃ p, spin n p = o := by
  induction n with
  | zero => exact ⟨o,rfl⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨!p,by rw [spin,Bool.not_not]; exact hp⟩

theorem finishCD (s : Axis) (p : Bool) (c d : ℕ) :
    Piece (lane s (2*(c+1)+(d+1))) (state p 0) (known s) all8
      (low (c+1) 2 + low (d+1) 3) := by
  induction c generalizing s with
  | zero =>
    rw [show 2*(0+1)+(d+1) = d+3 by omega]
    cases s with
    | some o => exact finalP o p d
    | none =>
      obtain ⟨o,h⟩ := undo (d+1) p
      subst p
      exact bind (leave o (d+1)) (sweep d o) (known_sub (some o))
  | succ c ih =>
    let n := 2*(c+1)+(d+1)
    rw [show 2*(c+1+1)+(d+1)=n+2 by unfold n; omega]
    rw [show low (c+1+1) 2 = {2} + low (c+1) 2 by rw [Multiset.singleton_add]; rfl,add_assoc ({2}:Bag)]
    cases s with
    | none => exact bind (leave false n) (ih (some false)) (known_sub (some false))
    | some o => exact bind (dropIn o n) (ih none) (known_sub none)

theorem finale (s : Axis) (c d : ℕ) :
    Piece (lane s 0) revdir [] all8 (pile {2*(c+1)+(d+1)} (c+1) (d+1)) := by
  have k := (charge s _).seq (finishCD s true c d)
  unfold pile
  rw [Multiset.map_singleton,add_assoc]
  exact k
theorem endDF0 : Piece (lane none 0) revdir [] all8 (pile {1} 0 1) := by
  have h := @frozen_sound (lane none 0) (revdir.rotate 0) [] all8 [5, 3] [4, 4] []
    (replacement [32, 34, 34, 33] [102, 103, 104, 100]) [161, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
  · rfl
theorem endDF1 : Piece (lane (some false) 0) revdir [] all8 (pile {1} 0 1) := by
  have h := @frozen_sound (lane (some false) 0) (revdir.rotate 0) [] all8 [5, 3] [4, 4] []
    (replacement [33, 35, 32, 32] [105, 106, 97, 99]) [4257, 97, 1, 4098] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
  · rfl
theorem endFF0 : Piece (lane none 0) revdir [] all8 (pile ({1}+{1}) 0 2) := by
  have h := @frozen_sound (lane none 0) (revdir.rotate 0) [] all8 [5, 5, 3, 3] [4, 4, 4, 4] []
    (replacement [35, 35, 34, 36] [106, 107, 108, 114]) [161, 4096, 4256, 4193, 4194, 2, 5] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem endFF1 : Piece (lane (some false) 0) revdir [] all8 (pile ({1}+{1}) 0 2) := by
  have h := @frozen_sound (lane (some false) 0) (revdir.rotate 0) [] all8 [3, 5, 5, 3] [4, 4, 4, 4] []
    (replacement [37, 39, 39, 38] [117, 118, 119, 115]) [4193, 161, 1, 2, 4096, 161, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem endFF2 : Piece (lane (some true) 0) revdir [] all8 (pile ({1}+{1}) 0 2) := by
  have h := @frozen_sound (lane (some true) 0) (revdir.rotate 0) [] all8 [3, 5, 3, 5] [4, 4, 4, 4] []
    (replacement [34, 34, 33, 35] [103, 104, 105, 117]) [4193, 4256, 4193, 4258, 2, 0, 0, 5] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem endGG0 : Piece (lane none 0) revdir [] all8 (pile ({2}+{2}) 1 2) := by
  have h := @frozen_sound (lane none 0) (revdir.rotate 0) [] all8 [6, 2, 6, 3, 3] [4, 4, 4, 4, 4] []
    (replacement [35, 40, 40, 39] [120, 121, 122, 118]) [193, 4096, 4160, 4288, 99, 0, 2, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem endGG1 : Piece (lane (some false) 0) revdir [] all8 (pile ({2}+{2}) 1 2) := by
  have h := @frozen_sound (lane (some false) 0) (revdir.rotate 0) [] all8 [3, 6, 2, 6, 3] [4, 4, 4, 4, 4] []
    (replacement [38, 41, 41, 40] [123, 124, 125, 121]) [4193, 193, 1, 2, 4096, 4160, 193, 0, 4096, 4192] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem endGG2 : Piece (lane (some true) 0) revdir [] all8 (pile ({2}+{2}) 1 2) := by
  have h := @frozen_sound (lane (some true) 0) (revdir.rotate 0) [] all8 [3, 6, 2, 3, 6] [4, 4, 4, 4, 4] []
    (replacement [35, 35, 33, 36] [106, 107, 108, 123]) [4193, 4288, 4161, 4193, 4290, 2, 0, 0, 0, 5] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  apply Path.wrap (h.turn (List.rotate_perm _ _))
  · simp only [pile,low,Multiset.map_singleton,Multiset.map_add,Multiset.replicate_succ,
      Multiset.replicate_zero,← Multiset.singleton_add,coe_push,coe_empty,add_zero,Nat.reduceAdd]
    ac_rfl
  · rfl
theorem attach {A B : Bag} {c d i j : ℕ} (bal : A.sum = 2*c+d)
    (h : ∀ s, (d = 0 → s ≠ some true) → Piece (lane s 0) revdir [] all8 (pile B i j)) :
    Piece dir revdir [] all8 (pile (A+B) (c+i) (d+j)) := by
  obtain ⟨s,f,p⟩ := route A c d 0 (some false) (by omega) (by simp)
  rw [pile_join]
  exact p.seq (h s (fun e => f e (by decide)))

theorem takeHigh {A : Bag} {c d i j : ℕ}
    (bal : A.sum + (2*(i+1)+(j+1)) = 2*c+d)
    (hc : i+1 ≤ c) (hd : j+1 ≤ d) :
    Piece dir revdir [] all8 (pile ((2*(i+1)+(j+1)) ::ₘ A) c d) := by
  have t := attach (A:=A) (c:=c-(i+1)) (d:=d-(j+1)) (B:={2*(i+1)+(j+1)})
    (i:=i+1) (j:=j+1) (by omega) (fun s _ => finale s i j)
  rw [Nat.sub_add_cancel hc,Nat.sub_add_cancel hd,add_comm A,Multiset.singleton_add] at t
  exact t

theorem takeOdd {A : Bag} (h : A.sum % 2 = 1) : ∃ i B, A = (2*i+1) ::ₘ B := by
  induction A using Multiset.induction_on with
  | empty => simp at h
  | cons x A ih =>
    rw [Multiset.sum_cons] at h
    by_cases p : x%2 = 0
    · obtain ⟨i,B,rfl⟩ := ih (by omega)
      exact ⟨i,x ::ₘ B,Multiset.cons_swap ..⟩
    · exact ⟨x/2,A,congrArg (fun n => n ::ₘ A) (by omega : x = 2*(x/2)+1)⟩

theorem only_small {A : Bag} (h : 4 ≤ A.sum) (k : ∀ i ∈ A, i ≤ 2) :
    ∃ x B, (x = 1 ∨ x = 2) ∧ A = x ::ₘ x ::ₘ B := by
  obtain ⟨a,B,rfl⟩ := some_pos (A:=A) (by omega)
  rw [Multiset.sum_cons] at h
  have ha := k _ (Multiset.mem_cons_self _ _)
  obtain ⟨b,C,rfl⟩ := some_pos (A:=B) (by omega)
  rw [Multiset.sum_cons] at h
  have hb := k _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  by_cases ab : a=b
  · subst b; exact ⟨a+1,C,by omega,rfl⟩
  obtain ⟨c,D,rfl⟩ := some_pos (A:=C) (by omega)
  have hc := k _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  rcases (by omega : c=a ∨ c=b) with rfl|rfl
  · exact ⟨c+1,(b+1) ::ₘ D,by omega,by rw [Multiset.cons_swap (b+1)]⟩
  · exact ⟨c+1,(a+1) ::ₘ D,by omega,by rw [Multiset.cons_swap (a+1),Multiset.cons_swap (a+1)]⟩

theorem mixed (A : Bag) (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : A.sum = 2*c+d) :
    Piece dir revdir [] all8 (pile A c d) := by
  by_cases one : d = 1
  · subst d
    obtain ⟨i,B,rfl⟩ := takeOdd (A:=A) (by omega)
    rw [Multiset.sum_cons] at h
    cases i with
    | zero =>
      have t := attach (A:=B) (c:=c) (d:=0) (B:={1}) (i:=0) (j:=1) (by omega)
        (fun s e => by
          rcases s with _|(_|_)
          · exact endDF0
          · exact endDF1
          · exact (e rfl rfl).elim)
      rw [add_comm B,Multiset.singleton_add] at t
      exact t
    | succ i => exact takeHigh (i:=i) (j:=0) (by omega) (by omega) (by omega)
  by_cases k : ∃ x ∈ A, 3 ≤ x
  · obtain ⟨x,hx,v⟩ := k
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.sum_cons] at h
    let i := min ((x-1)/2) c - 1
    let j := x-2*(i+1)-1
    have ex : x = 2*(i+1)+(j+1) := by unfold j i; omega
    have u := takeHigh (A:=B) (i:=i) (j:=j) (c:=c) (d:=d)
      (by omega) (by unfold i; omega) (by unfold j i; omega)
    rwa [← ex] at u
  obtain ⟨x,B,hx,rfl⟩ := only_small (A:=A) (by omega)
    (fun i hi => by by_contra e; exact k ⟨i,hi,by omega⟩)
  rw [Multiset.sum_cons,Multiset.sum_cons] at h
  rcases hx with rfl|rfl
  · have v := attach (A:=B) (c:=c) (d:=d-2) (B:={1}+{1}) (i:=0) (j:=2) (by omega)
      (fun s _ => by rcases s with _|(_|_); exact endFF0; exact endFF1; exact endFF2)
    rw [show d-2+2=d by omega,add_comm B,add_assoc ({1}:Bag),Multiset.singleton_add,Multiset.singleton_add] at v
    exact v
  · have v := attach (A:=B) (c:=c-1) (d:=d-2) (B:={2}+{2}) (i:=1) (j:=2) (by omega)
      (fun s _ => by rcases s with _|(_|_); exact endGG0; exact endGG1; exact endGG2)
    rw [show c-1+1=c by omega,show d-2+2=d by omega,add_comm B,add_assoc ({2}:Bag),Multiset.singleton_add,
      Multiset.singleton_add] at v
    exact v
theorem sort2 (M : Bag) (good : ∀ x ∈ M, 2 ≤ x) :
    ∃ A : Bag, M = pile A (M.count 2) (M.count 3) ∧
    M.sum + 2*M.count 2 + M.count 3 = 4*M.card + A.sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0,by simp [pile,low]⟩
  | @cons x M ih =>
    have k := good x (Multiset.mem_cons_self _ _)
    obtain ⟨A,e,t⟩ := ih (fun i hi => good _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.count_cons,Multiset.count_cons,Multiset.sum_cons,Multiset.card_cons]
    by_cases q : 2 = x
    · subst x
      refine ⟨A,?_,by split_ifs <;> omega⟩
      simp only [if_true,if_neg (by decide : (3:ℕ) ≠ 2),Nat.add_zero]
      rw [pile_two,
        Multiset.singleton_add,← e]
    by_cases r : 3 = x
    · subst x
      refine ⟨A,?_,by split_ifs <;> omega⟩
      rw [if_pos rfl,if_neg (by decide : (2:ℕ) ≠ 3),Nat.add_zero,pile_three,
        Multiset.singleton_add,← e]
    rw [if_neg q,if_neg r,Nat.add_zero,Nat.add_zero]
    refine ⟨(x-4) ::ₘ A,?_,by rw [Multiset.sum_cons]; omega⟩
    rw [pile_more,Multiset.singleton_add,← e,show x-4+4=x by omega]

theorem closePiece {x : ℕ} {I J : Bag} {l m : List Slot} (p : Piece l m [] all8 (x ::ₘ I))
    (hc : Span.Closing l m) (hm : ∀ z ∈ m, Inside all8 z) (hx : 0 < x)
    (four : ∀ j ∈ J, j=4) (len : I.card = J.card) : P x 4 I J := by
  unfold Piece at p
  rw [Multiset.card_cons,len,Multiset.replicate_succ,← Multiset.eq_replicate_of_mem four] at p
  exact (p.harden hm).uniform hc hx four

theorem mixed_quad {x : ℕ} {I J : Multiset ℕ}
    (good : ∀ a ∈ x ::ₘ I, 2 ≤ a) (two : 2 ∈ x ::ₘ I) (three : 3 ∈ x ::ₘ I)
    (four : ∀ b ∈ J, b = 4)
    (hx : x + I.sum = 2*(I.card + J.card + 2)) (hy : 4 + J.sum = x + I.sum) :
    P x 4 I J := by
  have sj : J.sum = J.card*4 := by
    conv_lhs => rw [Multiset.eq_replicate_of_mem four]
    simp
  obtain ⟨A,e,t⟩ := sort2 _ good
  rw [Multiset.sum_cons,Multiset.card_cons] at t
  have h := mixed A _ _ (Multiset.count_pos.mpr two) (Multiset.count_pos.mpr three) (by omega)
  rw [← e] at h
  have := good x (Multiset.mem_cons_self _ _)
  exact closePiece h (close4 1 2 2 3) (by decide) (by omega) four (by omega)
theorem all_with_three {x : ℕ} {I J : Multiset ℕ}
    (hx : 2 ≤ x) (hi : ∀ a ∈ I, 2 ≤ a)
    (sx : x + I.sum = 2*(I.card + J.card + 2)) (sy : 4 + J.sum = x + I.sum)
    (three : 3 ∈ x ::ₘ I) (four : ∀ b ∈ J, b = 4) : P x 4 I J := by
  have good (a) (ha : a ∈ x ::ₘ I) : 2 ≤ a := by
    rcases Multiset.mem_cons.mp ha with rfl|ha
    · exact hx
    · exact hi _ ha
  by_cases two : 2 ∈ x ::ₘ I
  · exact mixed_quad good two three four sx sy
  · refine minimum_three (fun a ha => ?_) four sx sy
    have := good a ha
    have ne : a ≠ 2 := fun h => two (h ▸ ha)
    omega
namespace Dry
def p (n : ℕ) := state false n
def r (n : ℕ) := state true n
def s (n : ℕ) := lane none n

def Stay (I : Bag) := Piece (p 0) (p 0) [] [] I ∧ Piece (s 0) (s 0) [] all8 I
def Switch (I : Bag) := Piece (p 0) (s 0) [] all8 I ∧ Piece (s 0) (p 0) [] all8 I
def Red (I : Bag) := Piece (p 0) (r 0) [] all8 I

abbrev weak {l m : List Slot} {I : Bag} (h : Piece l m [] all8 I) : Piece l m [] [] I :=
  h.weaken (fun _ h => h) (List.nil_subset _)
theorem Stay.stay {I J : Bag} (h : Stay I) (g : Stay J) : Stay (I+J) :=
  ⟨h.1.seq g.1,(weak h.2).seq g.2⟩
theorem Stay.switch {I J : Bag} (h : Stay I) (g : Switch J) : Switch (I+J) :=
  ⟨h.1.seq g.1,(weak h.2).seq g.2⟩
theorem Switch.switch {I J : Bag} (h : Switch I) (g : Switch J) : Stay (I+J) :=
  ⟨(weak h.1).seq (weak g.2),(weak h.2).seq g.1⟩

def U (k a : ℕ) : Bag := {4*a+(k+4)} + low (2*a) 2
def EE (a : ℕ) := U 0 a
def G (a : ℕ) := U 2 a + {2}
def FF (a b : ℕ) := U 1 a + U 1 b + {2}
def FH (a b : ℕ) := U 1 a + U 3 b + low 2 2
def HH (a b : ℕ) := U 3 a + U 3 b + low 3 2

theorem pay (u : Axis) (k a : ℕ) (b : Mask) (e : known u ⊆ b) (f : b ⊆ all8) :
    Piece (lane u (4*a+k)) (lane u k) b b (low (2*a) 2) := by
  induction a with
  | zero =>
    rw [Nat.mul_zero,zero_add]
    exact Piece.nil _ _
  | succ a ih =>
    let n := 4*a+k
    have q : Piece (lane u (n+4)) (lane u n) (known u) all8 ({2}+{2}) := by
      cases u with
      | none => exact bind (leave false (n+2)) (dropIn false n) (known_sub (some false))
      | some o => exact bind (dropIn o (n+2)) (leave o n) (known_sub none)
    rw [show 4*(a+1)+k = n+4 by unfold n; omega,show 2*(a+1)=2+2*a by omega]
    unfold low
    rw [Multiset.replicate_add]
    exact (q.weaken e f).seq ih

theorem beginU (u : Axis) (k a : ℕ) :
    Piece (lane u 0) (lane u k) [] (known u) (U k a) := by
  have q := (charge u (4*a+k)).seq (pay u k a (known u) (fun _ h => h) (known_sub u))
  rw [Nat.add_assoc (4*a) k 4] at q
  exact q
theorem hop (u : Axis) (k a : ℕ) :
    Piece (lane u 1) (lane u k) (known u) all8 (U (k+1) a + {2}) := by
  have q := (crossing u (4*a+k)).seq (pay u k a all8 (known_sub u) (fun _ h => h))
  unfold U
  rw [add_comm _ ({2}:Bag),← add_assoc,show 4*a+(k+1+4)=4*a+k+5 by omega]
  exact q
theorem stayE (a : ℕ) : Stay (EE a) := by
  refine ⟨(beginU (some false) 0 a).weaken (fun _ h => h) (List.nil_subset _),?_⟩
  have init : Piece (s 0) (s (4*a)) [] all8 {4*a+4} :=
    flex (l:=s 0) (m:=s (4*a)) (a:=[]) (b:=all8)
      (I:=[4*a+4]) (J:=[4]) (false,32) (4*a) (s 0) [129,4096]
      (replacement [32,33] [99,100])
      rfl (by decide) rfl rfl rfl rfl
  exact init.seq (pay none 0 a all8 (known_sub none) (fun _ h => h))

theorem switchG (a : ℕ) : Switch (G a) :=
  ⟨(beginU (some false) 2 a).seq (dropIn false 0),
   (beginU none 2 a).seq (leave false 0)⟩
theorem stayFF (a b : ℕ) : Stay (FF a b) := by
  unfold FF
  rw [add_assoc]
  exact ⟨weak ((beginU (some false) 1 a).seq (hop (some false) 0 b)),
    (beginU none 1 a).seq (hop none 0 b)⟩

theorem switchFH (a b : ℕ) : Switch (FH a b) := by
  have eq : FH a b = U 1 a + (U 3 b + {2}) + {2} := by
    change U 1 a + U 3 b + ({2}+{2}) = _
    ac_rfl
  rw [eq]
  exact ⟨bind ((beginU (some false) 1 a).seq (hop (some false) 2 b))
      (dropIn false 0) (known_sub (some false)),
    bind ((beginU none 1 a).seq (hop none 2 b)) (leave false 0) (known_sub none)⟩
theorem stayHH (a b : ℕ) : Stay (HH a b) := by
  have eq : HH a b = U 3 a + {2} + (U 3 b + {2}) + {2} := by
    change U 3 a + U 3 b + ({2}+{2}+{2}) = _
    ac_rfl
  rw [eq]
  have h := bind ((beginU (some false) 3 a).seq (dropIn false 1)) (hop none 2 b) (known_sub none)
  have k := bind ((beginU none 3 a).seq (leave false 1)) (hop (some false) 2 b) (known_sub (some false))
  exact ⟨weak (bind h (leave false 0) (known_sub none)),
    bind k (dropIn false 0) (known_sub (some false))⟩
def both (x y : Label) (n k : ℕ) : Shift := fun z => if z=x then n else if z=y then k else 0
theorem double {l m : List Slot} {a b : Mask} {I J : List ℕ} (x y : Label) (n k : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (free : x ∉ (record L p).done) (free2 : y ∉ (record L p).done)
    (hl : ∀ z ∈ L, Below z)
    (e : L.map (Slot.raiseBy (both x y n k)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (both x y n k)) = m.map (Slot.sub u))
    (own : Own a b u)
    (valid : Clear (record L p).add (record L p).emit)
    (i : (blacks ((record L p).add.map (New.raiseBy (both x y n k)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (both x y n k)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  let d := both x y n k
  have run := boost h d (fun z hy => by unfold d both; simp only [if_neg (show z ≠ x from fun ez => free (ez ▸ hy)),if_neg (show z ≠ y from fun ez => free2 (ez ▸ hy))])
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  exact offer (u:=u) run low own (clear_raised d valid) (by simp)
def duo (n k : ℕ) := ring4 (n+5) 2 (k+4) 1
abbrev mask : Mask := [0,1,2]
theorem first (n k : ℕ) : Path dir (duo n k) [] mask ({n+7}+{k+5}) {4} ∅ :=
  double (a:=[]) (b:=mask) (l:=dir) (m:=duo n k) (I:=[n+7,k+5]) (J:=[4])
    (false,32) (false,33) n k dir [4321,161,1] (replacement [32,32,33,3] [97,99,100,102])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl

theorem twice (n k : ℕ) :
    Path (duo (n+2) (k+2)) (duo n k) mask mask (low 2 2) (low 2 4) ∅ := by
  have h := double (a:=mask) (b:=mask) (l:=duo (n+2) (k+2)) (m:=(duo n k).rotate 2)
    (I:=[2,2]) (J:=[4,4]) (false,0) (false,2) n k (duo 2 2) [4160,1,4162,1]
    (replacement [0,34,2,3] [102,105,2,3])
    rfl (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) rfl rfl
  exact h.turn (List.rotate_perm _ _)

theorem landing (n : ℕ) :
    Path (duo n 0) (r n) mask all8 (low 2 2) (low 3 4) ∅ :=
  flex (a:=mask) (b:=all8) (l:=duo n 0) (m:=r n) (I:=[2,2]) (J:=[4,4,4]) (false,0) n
    (duo 0 0) [4160,1,4096,4162,1] (replacement [2,34,0,35] [102,103,105,108])
    rfl (by decide) rfl rfl rfl rfl
theorem stack (n i : ℕ) :
    Path (duo (n+2*i) (2*i)) (duo n 0) mask mask (low (2*i) 2) (low (2*i) 4) ∅ := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact Path.empty _ _
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have h := (twice (n+2*i) (2*i)).plus ih
    unfold low at *
    rw [add_comm (Multiset.replicate 2 2),add_comm (Multiset.replicate 2 4),
      ← Multiset.replicate_add,← Multiset.replicate_add] at h
    exact h

theorem alternate (i j : ℕ) :
    Red ({4*j+2*i+7}+{2*i+5}+low (2*i) 2 + low 2 2 + low (2*j) 2) := by
  have h := ((first (4*j+2*i) (2*i)).plus (stack (4*j) i)).plus (landing (4*j))
  have w : Piece dir (r (4*j)) [] all8 ({4*j+2*i+7}+{2*i+5}+low (2*i) 2 + low 2 2) := by
    apply h.wrap rfl
    simp only [low,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate]
    rw [Multiset.replicate_add,Multiset.replicate_add]
    change ({4}+{4} : Bag) + Multiset.replicate (2*i) 4 + ({4}+{4}) =
      {4} + Multiset.replicate (2*i) 4 + ({4}+{4}+{4})
    ac_rfl
  exact w.seq (pay (some true) 0 j all8 (known_sub _) (fun _ h => h))

theorem redFH (a b : ℕ) : Red (FH a b) := by
  by_cases h : a ≤ b
  · have g := alternate (2*a) (b-a)
    rw [show 4*(b-a)+2*(2*a)+7=4*b+7 by omega,show 2*(2*a)+5=4*a+5 by omega,
      show 2*(2*a)=2*a+2*a by omega,low,Multiset.replicate_add] at g
    unfold FH U low
    rw [show 2*b = 2*a+2*(b-a) by omega,Multiset.replicate_add]
    unfold low at g
    convert g using 1
    simp only [Nat.reduceAdd]
    ac_rfl
  · have g := alternate (2*b+1) (a-b-1)
    rw [show 4*(a-b-1)+2*(2*b+1)+7=4*a+5 by omega,show 2*(2*b+1)+5=4*b+7 by omega,
      show 2*(2*b+1)=2*b+(2*b+2) by omega] at g
    unfold FH U low
    rw [show 2*a=2*b+2+2*(a-b-1) by omega,Multiset.replicate_add,Multiset.replicate_add]
    unfold low at g
    rw [Multiset.replicate_add,Multiset.replicate_add] at g
    convert g using 1
    simp only [Nat.reduceAdd]
    ac_rfl
theorem repeat4 {l : ℕ → List Slot} {a : Mask}
    (h : ∀ n, Path (l (n+4)) (l n) a a (Multiset.replicate 2 2) (Multiset.replicate 2 4) ∅)
    (t : ℕ) : Path (l (4*t)) (l 0) a a (Multiset.replicate (2*t) 2) (Multiset.replicate (2*t) 4) ∅ := by
  induction t with
  | zero =>
    rw [Nat.mul_zero,Multiset.replicate_zero,Multiset.replicate_zero]
    exact Path.empty _ _
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Multiset.replicate_add,Multiset.replicate_add,
      add_comm (Multiset.replicate (2*t) 2),add_comm (Multiset.replicate (2*t) 4)]
    exact (h _).plus ih
theorem redCCCCghhp0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+5) 3 1 2) [] [0, 1] ([n+7] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+7]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 1]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+5) 3 1 2).rotate 0) (I:=[n+7]) (J:=[4]) (false,32) n (ring4 1 2 2 3) [227, 4096]
    (replacement [32, 33, 2, 3] [99, 100, 2, 96]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp0s (n : ℕ) : Path (ring4 (n+9) 3 1 2) (ring4 (n+5) 3 1 2) [0, 1] [0, 1] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1]) (l:=(ring4 (n+9) 3 1 2)) (m:=(ring4 (n+5) 3 1 2).rotate 0) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 9 3 1 2) [65, 3, 4096, 4160]
    (replacement [0, 35, 35, 34] [105, 106, 107, 103]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp1 (n : ℕ) : Path (ring4 5 3 1 2) (ring4 (n+5) 1 1 2) [0, 1] [0, 1, 2, 3] ([2,2,n+6] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2,2,n+6]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1, 2, 3]) (l:=(ring4 5 3 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 0) (I:=[2,2,n+6]) (J:=[4, 4]) (false,36) n (ring4 5 3 1 2) [65, 3, 4096, 4160, 193]
    (replacement [36, 34, 0, 35] [109, 103, 105, 108]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp1s (n : ℕ) : Path (ring4 (n+9) 1 1 2) (ring4 (n+5) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+9) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 9 1 1 2) [0, 4096, 4161, 67]
    (replacement [0, 33, 35, 34] [99, 105, 106, 104]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp2 (n : ℕ) : Path (ring4 5 1 1 2) (ring4 (n+6) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([2,n+7] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2,n+7]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 5 1 1 2)) (m:=(ring4 (n+6) 1 1 2).rotate 0) (I:=[2,n+7]) (J:=[4, 4]) (false,35) n (ring4 5 1 1 2) [0, 4096, 4160, 225]
    (replacement [35, 33, 0, 34] [106, 100, 102, 105]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp2s (n : ℕ) : Path (ring4 (n+10) 1 1 2) (ring4 (n+6) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+10) 1 1 2)) (m:=(ring4 (n+6) 1 1 2).rotate 2) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 10 1 1 2) [0, 4096, 4161, 67]
    (replacement [0, 33, 35, 34] [99, 105, 106, 104]) rfl (by decide) rfl rfl rfl rfl
theorem redCCCCghhp3 : Path (ring4 6 1 1 2) (ring4 1 3 2 2) [0, 1, 2, 3] all8 ([2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring4 6 1 1 2) ((ring4 1 3 2 2).rotate 0) [0, 1, 2, 3] all8 [2] [4, 4] []
    (replacement [34, 34, 0, 33] [103, 104, 99, 102]) [0, 4096, 4161] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem redCCCCghh (x0 x1 x2 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (G x1 + HH x0 x2) := by
  have h := (((((((redCCCCghhp0 (4*x0)).plus (repeat4 (l:=fun n => (ring4 (n+5) 3 1 2)) (a:=[0, 1]) redCCCCghhp0s x0)).plus (redCCCCghhp1 (4*x1))).plus (repeat4 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 1, 2, 3]) redCCCCghhp1s x1)).plus (redCCCCghhp2 (4*x2))).plus (repeat4 (l:=fun n => (ring4 (n+6) 1 1 2)) (a:=[0, 1, 2, 3]) redCCCCghhp2s x2)).plus redCCCCghhp3)
  apply Path.wrap h
  · simp only [G,HH,show low 3 2 = (([2,2,2]:List ℕ):Bag) from rfl,U,low,Nat.reduceAdd,coe_push,coe_empty,add_zero]
    apply Multiset.ext.mpr
    intro i
    simp only [Multiset.count_add]
    omega
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem redCCeffgp0 (n : ℕ) : Path (ring4 1 2 2 3) (ring4 (n+3) 3 1 2) [] [0, 1] ([n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+5]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 1]) (l:=(ring4 1 2 2 3)) (m:=(ring4 (n+3) 3 1 2).rotate 0) (I:=[n+5]) (J:=[4]) (false,32) n (ring4 1 2 2 3) [163, 4096]
    (replacement [32, 33, 2, 3] [99, 100, 2, 96]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp0s (n : ℕ) : Path (ring4 (n+7) 3 1 2) (ring4 (n+3) 3 1 2) [0, 1] [0, 1] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1]) (l:=(ring4 (n+7) 3 1 2)) (m:=(ring4 (n+3) 3 1 2).rotate 0) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 7 3 1 2) [65, 3, 4096, 4160]
    (replacement [0, 35, 35, 34] [105, 106, 107, 103]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp1 (n : ℕ) : Path (ring4 3 3 1 2) (ring4 (n+1) 3 1 2) [0, 1] [0, 1, 2, 3] ([n+4,2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+4,2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1, 2, 3]) (l:=(ring4 3 3 1 2)) (m:=(ring4 (n+1) 3 1 2).rotate 0) (I:=[n+4,2]) (J:=[4, 4]) (false,32) n (ring4 3 3 1 2) [129, 4096, 4162, 1]
    (replacement [32, 33, 0, 34] [99, 100, 102, 105]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp1s (n : ℕ) : Path (ring4 (n+5) 3 1 2) (ring4 (n+1) 3 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+5) 3 1 2)) (m:=(ring4 (n+1) 3 1 2).rotate 0) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 5 3 1 2) [65, 3, 4096, 4160]
    (replacement [0, 35, 35, 34] [105, 106, 107, 103]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp2 (n : ℕ) : Path (ring4 1 3 1 2) (ring4 (n+4) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([n+5] : List ℕ) ([] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+5]) (J:=[]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 1 3 1 2)) (m:=(ring4 (n+4) 1 1 2).rotate 0) (I:=[n+5]) (J:=[]) (false,32) n (ring4 1 3 1 2) [161]
    (replacement [32, 3, 0, 1] [97, 3, 0, 96]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp2s (n : ℕ) : Path (ring4 (n+8) 1 1 2) (ring4 (n+4) 1 1 2) [0, 1, 2, 3] [0, 1, 2, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 2
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1, 2, 3]) (l:=(ring4 (n+8) 1 1 2)) (m:=(ring4 (n+4) 1 1 2).rotate 2) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 8 1 1 2) [0, 4096, 4161, 67]
    (replacement [0, 33, 35, 34] [99, 105, 106, 104]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp3 (n : ℕ) : Path (ring4 4 1 1 2) (ring2 (n+5) 1) [0, 1, 2, 3] [0, 1] ([n+6] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+6]) (J:=[4]) 0
  exact flex (a:=[0, 1, 2, 3]) (b:=[0, 1]) (l:=(ring4 4 1 1 2)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[n+6]) (J:=[4]) (false,34) n (ring4 4 1 1 2) [0, 4096, 193]
    (replacement [34, 33] [103, 102]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp3s (n : ℕ) : Path (ring2 (n+9) 1) (ring2 (n+5) 1) [0, 1] [0, 1] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1]) (l:=(ring2 (n+9) 1)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring2 9 1) [4096, 4160, 65, 3]
    (replacement [0, 33] [99, 105]) rfl (by decide) rfl rfl rfl rfl
theorem redCCeffgp4 : Path (ring2 5 1) (ring4 1 3 2 2) [0, 1] all8 ([2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2]) (J:=[4, 4]) 0
  have h := @frozen_sound (ring2 5 1) ((ring4 1 3 2 2).rotate 0) [0, 1] all8 [2] [4, 4] []
    (replacement [33, 33, 0, 32] [100, 101, 96, 99]) [4096, 4161] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem redCCeffg (x0 x1 x2 x3 : ℕ) : Piece (ring4 1 2 2 3) (ring4 1 3 2 2) [] all8 (G x3 + EE x1 + FF x0 x2) := by
  have h := (((((((((redCCeffgp0 (4*x0)).plus (repeat4 (l:=fun n => (ring4 (n+3) 3 1 2)) (a:=[0, 1]) redCCeffgp0s x0)).plus (redCCeffgp1 (4*x1))).plus (repeat4 (l:=fun n => (ring4 (n+1) 3 1 2)) (a:=[0, 1, 2, 3]) redCCeffgp1s x1)).plus (redCCeffgp2 (4*x2))).plus (repeat4 (l:=fun n => (ring4 (n+4) 1 1 2)) (a:=[0, 1, 2, 3]) redCCeffgp2s x2)).plus (redCCeffgp3 (4*x3))).plus (repeat4 (l:=fun n => (ring2 (n+5) 1)) (a:=[0, 1]) redCCeffgp3s x3)).plus redCCeffgp4)
  apply Path.wrap h
  · simp only [G,EE,FF,U,low,Nat.reduceAdd,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem redCgp0 (n : ℕ) : Path (ring2 2 3) (ring4 (n+5) 1 1 2) [] [0, 3] ([2,n+6] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2,n+6]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 3]) (l:=(ring2 2 3)) (m:=(ring4 (n+5) 1 1 2).rotate 0) (I:=[2,n+6]) (J:=[4]) (false,33) n (ring2 2 3) [4160, 193]
    (replacement [33, 1, 0, 32] [100, 1, 96, 99]) rfl (by decide) rfl rfl rfl rfl
theorem redCgp0s (n : ℕ) : Path (ring4 (n+9) 1 1 2) (ring4 (n+5) 1 1 2) [0, 3] [0, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 2
  exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+9) 1 1 2)) (m:=(ring4 (n+5) 1 1 2).rotate 2) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 9 1 1 2) [0, 4096, 4161, 67]
    (replacement [0, 33, 35, 34] [99, 105, 106, 104]) rfl (by decide) rfl rfl rfl rfl
theorem redCgp1 : Path (ring4 5 1 1 2) (ring2 2 3) [0, 3] all8 ([] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[4]) 0
  have h := @frozen_sound (ring4 5 1 1 2) ((ring2 2 3).rotate 0) [0, 3] all8 [] [4] []
    (replacement [0, 33] [99, 100]) [0, 4096] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem redCg (x0 : ℕ) : Piece (ring2 2 3) (ring2 2 3) [] all8 (G x0) := by
  have h := (((redCgp0 (4*x0)).plus (repeat4 (l:=fun n => (ring4 (n+5) 1 1 2)) (a:=[0, 3]) redCgp0s x0)).plus redCgp1)
  apply Path.wrap h
  · simp only [G,U,low,Nat.reduceAdd,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
theorem redCffp0 (n : ℕ) : Path (ring2 2 3) (ring4 (n+4) 1 1 2) [] [0, 3] ([2,n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2,n+5]) (J:=[4]) 0
  exact flex (a:=[]) (b:=[0, 3]) (l:=(ring2 2 3)) (m:=(ring4 (n+4) 1 1 2).rotate 0) (I:=[2,n+5]) (J:=[4]) (false,33) n (ring2 2 3) [4160, 161]
    (replacement [33, 1, 0, 32] [100, 1, 96, 99]) rfl (by decide) rfl rfl rfl rfl
theorem redCffp0s (n : ℕ) : Path (ring4 (n+8) 1 1 2) (ring4 (n+4) 1 1 2) [0, 3] [0, 3] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 2
  exact flex (a:=[0, 3]) (b:=[0, 3]) (l:=(ring4 (n+8) 1 1 2)) (m:=(ring4 (n+4) 1 1 2).rotate 2) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring4 8 1 1 2) [0, 4096, 4161, 67]
    (replacement [0, 33, 35, 34] [99, 105, 106, 104]) rfl (by decide) rfl rfl rfl rfl
theorem redCffp1 (n : ℕ) : Path (ring4 4 1 1 2) (ring2 (n+4) 1) [0, 3] [0, 1] ([n+5] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[n+5]) (J:=[4]) 0
  exact flex (a:=[0, 3]) (b:=[0, 1]) (l:=(ring4 4 1 1 2)) (m:=(ring2 (n+4) 1).rotate 0) (I:=[n+5]) (J:=[4]) (false,34) n (ring4 4 1 1 2) [0, 4096, 161]
    (replacement [34, 33] [103, 102]) rfl (by decide) rfl rfl rfl rfl
theorem redCffp1s (n : ℕ) : Path (ring2 (n+8) 1) (ring2 (n+4) 1) [0, 1] [0, 1] ([2, 2] : List ℕ) ([4, 4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[2, 2]) (J:=[4, 4]) 0
  exact flex (a:=[0, 1]) (b:=[0, 1]) (l:=(ring2 (n+8) 1)) (m:=(ring2 (n+4) 1).rotate 0) (I:=[2, 2]) (J:=[4, 4]) (false,0) n (ring2 8 1) [4096, 4160, 65, 3]
    (replacement [0, 33] [99, 105]) rfl (by decide) rfl rfl rfl rfl
theorem redCffp2 : Path (ring2 4 1) (ring2 2 3) [0, 1] all8 ([] : List ℕ) ([4] : List ℕ) ∅ := by
  apply Path.rotated (I:=[]) (J:=[4]) 0
  have h := @frozen_sound (ring2 4 1) ((ring2 2 3).rotate 0) [0, 1] all8 [] [4] []
    (replacement [0, 32] [96, 97]) [4096] (by decide)
  rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
  exact h
theorem redCff (x0 x1 : ℕ) : Piece (ring2 2 3) (ring2 2 3) [] all8 (FF x0 x1) := by
  have h := (((((redCffp0 (4*x0)).plus (repeat4 (l:=fun n => (ring4 (n+4) 1 1 2)) (a:=[0, 3]) redCffp0s x0)).plus (redCffp1 (4*x1))).plus (repeat4 (l:=fun n => (ring2 (n+4) 1)) (a:=[0, 1]) redCffp1s x1)).plus redCffp2)
  apply Path.wrap h
  · simp only [FF,U,low,Nat.reduceAdd,coe_push,coe_empty,add_zero]
    ac_rfl
  · simp only [coe_push,coe_empty,add_zero,Multiset.card_add,Multiset.card_replicate,Multiset.card_singleton,Multiset.replicate_add,Multiset.replicate_succ,Multiset.replicate_zero,← Multiset.singleton_add]
    ac_rfl
inductive Family : Bag → Prop
  | nil : Family 0
  | e (a : ℕ) {I} : Family I → Family (EE a+I)
  | g (a : ℕ) {I} : Family I → Family (G a+I)
  | ff (a b : ℕ) {I} : Family I → Family (FF a b+I)
  | fh (a b : ℕ) {I} : Family I → Family (FH a b+I)
  | hh (a b : ℕ) {I} : Family I → Family (HH a b+I)

def Sealed (I : Bag) := Stay I ∨ Switch I
theorem Sealed.add {I J : Bag} (h : Sealed I) (k : Sealed J) : Sealed (I+J) := by
  rcases h with h|h <;> rcases k with k|k
  · exact .inl (h.stay k)
  · exact .inr (h.switch k)
  · rw [add_comm]; exact .inr (k.switch h)
  · exact .inl (h.switch k)

theorem Family.add {I J : Bag} (h : Family I) (k : Family J) : Family (I+J) := by
  induction h with
  | nil => simpa
  | e a _ ih => rw [add_assoc]; exact .e _ ih
  | g a _ ih => rw [add_assoc]; exact .g _ ih
  | ff a b _ ih => rw [add_assoc]; exact .ff _ _ ih
  | fh a b _ ih => rw [add_assoc]; exact .fh _ _ ih
  | hh a b _ ih => rw [add_assoc]; exact .hh _ _ ih

theorem Family.seal {I : Bag} (h : Family I) : I=0 ∨ Sealed I := by
  have useOne {I J : Bag} (hi : Sealed I) (hj : J=0 ∨ Sealed J) :
      I+J = 0 ∨ Sealed (I+J) := by
    right
    rcases hj with rfl|h
    · simpa
    · exact hi.add h
  induction h with
  | nil => exact .inl rfl
  | e a _ ih => exact useOne (.inl (stayE a)) ih
  | g a _ ih => exact useOne (.inr (switchG a)) ih
  | ff a b _ ih => exact useOne (.inl (stayFF a b)) ih
  | fh a b _ ih => exact useOne (.inr (switchFH a b)) ih
  | hh a b _ ih => exact useOne (.inl (stayHH a b)) ih
def ccState (n : ℕ) := ring2 (n+2) 2
theorem ccStart (n : ℕ) : Piece (ccState 0) (ccState n) [] all8 {n+4} :=
  flex (l:=ccState 0) (m:=ccState n) (a:=[]) (b:=all8)
    (I:=[n+4]) (J:=[4]) (false,32) n (ccState 0) [4224,2]
    (replacement [32,32] [99,97])
    rfl (by decide) rfl rfl rfl rfl
theorem ccTick (n : ℕ) : Piece (ccState (n+2)) (ccState n) all8 all8 {2} :=
  flex (l:=ccState (n+2)) (m:=ccState n) (a:=all8) (b:=all8)
    (I:=[2]) (J:=[4]) (false,0) n (ccState 2) [4160,1]
    (replacement [0,32] [96,99])
    rfl (by decide) rfl rfl rfl rfl
theorem ccHigh (n : ℕ) : Piece (ccState 0) (ccState 0) [] all8 ({2*n+4} + low n 2) := by
  have k : Piece (ccState (2*n)) (ccState 0) all8 all8 (low n 2) := by
    induction n with
    | zero => exact Piece.nil _ _
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (ccTick (2*n)).seq ih
  exact (ccStart _).seq k
theorem ccE (a : ℕ) : Piece (ccState 0) (ccState 0) [] all8 (EE a) := by
  have h := ccHigh (2*a)
  rw [show 2*(2*a)=4*a by omega] at h
  exact h
theorem ccG (a : ℕ) : Piece (ccState 0) (ccState 0) [] all8 (G a) := by
  have h := ccHigh (2*a+1)
  rw [show 2*(2*a+1)+4=4*a+6 by omega,low,Multiset.replicate_succ,
    ← Multiset.singleton_add] at h
  unfold G U low
  change Piece _ _ _ _ ({4*a+6} + Multiset.replicate (2*a) 2 + {2})
  rw [add_assoc,add_comm (Multiset.replicate (2*a) 2)]
  exact h
inductive Atom : Bag → Prop
  | e (a : ℕ) : Atom (EE a)
  | g (a : ℕ) : Atom (G a)
  | ff (a b : ℕ) : Atom (FF a b)
  | fh (a b : ℕ) : Atom (FH a b)
  | hh (a b : ℕ) : Atom (HH a b)
theorem Atom.into {I J : Bag} (a : Atom I) (g : Family J) : Family (I+J) := by
  cases a with
  | e => exact .e _ g
  | g => exact .g _ g
  | ff => exact .ff _ _ g
  | fh => exact .fh _ _ g
  | hh => exact .hh _ _ g

theorem Family.pick {I : Bag} (h : Family I) (f : Bag → Prop)
    (mul : ∀ {A B}, f A → f B → f (A+B)) :
    I = 0 ∨ f I ∨ ∃ A B, Atom A ∧ ¬f A ∧ Family B ∧ I = A+B := by
  let Q (I : Bag) := I = 0 ∨ f I ∨ ∃ A B, Atom A ∧ ¬f A ∧ Family B ∧ I = A+B
  have step {A B} (ha : Atom A) (hb : Family B) (g : Q B) : Q (A+B) := by
    by_cases p : f A
    · rcases g with rfl|t|⟨X,Y,x,n,y,rfl⟩
      · exact .inr (.inl (by simpa))
      · exact .inr (.inl (mul p t))
      · exact .inr (.inr ⟨X,A+Y,x,n,ha.into y,by ac_rfl⟩)
    · exact .inr (.inr ⟨A,B,ha,p,hb,rfl⟩)
  induction h with
  | nil => exact .inl rfl
  | e a g ih => exact step (.e a) g ih
  | g a g ih => exact step (.g a) g ih
  | ff a b g ih => exact step (.ff a b) g ih
  | fh a b g ih => exact step (.fh a b) g ih
  | hh a b g ih => exact step (.hh a b) g ih

def Real (M : Bag) := ∀ x I, M = x ::ₘ I → 0 < x → P x 4 I (Multiset.replicate I.card 4)
theorem solve {I : Bag} {l m : List Slot}
    (h : Piece l m [] all8 I) (c : Span.Closing l m) (ok : ∀ z ∈ m, Inside all8 z) :
    Real I := by
  intro x J e hx
  subst I
  exact closePiece h c ok hx (fun _ hj => (Multiset.mem_replicate.mp hj).2)
    (Multiset.card_replicate ..).symm

theorem special {I J : Bag} (h : Switch I) (k : Red I) (g : Family J) : Real (I+J) := by
  rcases g.seal with rfl|keep|flip
  · rw [add_zero]
    exact solve k (close4 1 2 2 3) (by decide)
  · rw [add_comm]
    exact solve (keep.1.seq k) (close4 1 2 2 3) (by decide)
  · exact solve (h.switch flip).2 (close2 1 3) (by decide)
def Loop (l : List Slot) (I : Bag) := Piece l l [] all8 I
theorem Loop.add {l : List Slot} {A B : Bag} (h : Loop l A) (k : Loop l B) : Loop l (A+B) :=
  (weak h).seq k
theorem finishCC {I : Bag} (h : Loop (ccState 0) I) : Real I :=
  solve h (close2 2 2) (by decide)
theorem finishCD {I : Bag} (h : Loop (s 1) I) : Real I :=
  solve h (close2 2 3) (by decide)

theorem pairGE (g e : ℕ) {I : Bag} (h : Family I) : Real (G g + (EE e + I)) := by
  have a : Loop (ccState 0) (G g) := ccG g
  have b : Loop (ccState 0) (EE e) := ccE e
  rcases h.pick (Loop (ccState 0)) Loop.add with rfl|w|⟨X,Y,hx,nx,y,rfl⟩
  · rw [add_zero]; exact finishCC (a.add b)
  · exact finishCC (a.add (b.add w))
  cases hx with
  | e i => exact (nx (ccE i)).elim
  | g i => exact (nx (ccG i)).elim
  | ff i j =>
    have u : Switch (G g + EE e + FF i j) := by
      rw [add_assoc,add_comm (G g)]
      exact ((stayE e).stay (stayFF i j)).switch (switchG g)
    rw [← add_assoc,← add_assoc]
    exact special u (redCCeffg i e j g) y
  | fh i j =>
    rw [show G g + (EE e + (FH i j + Y)) = FH i j + (G g + (EE e + Y)) by ac_rfl]
    exact special (switchFH i j) (redFH i j) (.g _ (.e _ y))
  | hh i j =>
    rw [show G g + (EE e + (HH i j + Y)) = G g + HH i j + (EE e + Y) by ac_rfl]
    exact special (by rw [add_comm]; exact (stayHH i j).switch (switchG g))
      (redCCCCghh i g j) (.e _ y)

theorem hasG (g : ℕ) {I : Bag} (h : Family I) : Real (G g + I) := by
  have a : Loop (s 1) (G g) := redCg g
  rcases h.pick (Loop (s 1)) Loop.add with rfl|w|⟨X,Y,hx,nx,y,rfl⟩
  · rw [add_zero]; exact finishCD a
  · exact finishCD (a.add w)
  cases hx with
  | e i => exact pairGE g i y
  | g i => exact (nx (redCg i)).elim
  | ff i j => exact (nx (redCff i j)).elim
  | fh i j =>
    rw [add_left_comm]
    exact special (switchFH i j) (redFH i j) (.g _ y)
  | hh i j =>
    rw [← add_assoc]
    exact special (by rw [add_comm]; exact (stayHH i j).switch (switchG g)) (redCCCCghh i g j) y

theorem Family.real {I : Bag} (h : Family I) : Real I := by
  rcases h.pick Stay Stay.stay with rfl|w|⟨X,Y,hx,nx,y,rfl⟩
  · intro x J e; simp at e
  · exact solve w.2 (close2 1 3) (by decide)
  cases hx with
  | e i => exact (nx (stayE i)).elim
  | g i => exact hasG i y
  | ff i j => exact (nx (stayFF i j)).elim
  | fh i j => exact special (switchFH i j) (redFH i j) y
  | hh i j => exact (nx (stayHH i j)).elim
theorem breakOne (A : Bag) (a k t : ℕ) :
    pile ((4*a+k) ::ₘ A) (2*a+t) 0 = U k a + pile A t 0 := by
  rw [pile_more,Nat.add_assoc (4*a) k 4]
  unfold pile U low
  rw [Multiset.replicate_add]
  ac_rfl

theorem breakTwo (A : Bag) (a k b l e t : ℕ) :
    pile ((4*a+k) ::ₘ (4*b+l) ::ₘ A) (2*a+(2*b+(e+t))) 0 =
      U k a + U l b + low e 2 + pile A t 0 := by
  rw [breakOne,breakOne]
  unfold pile low
  rw [Multiset.replicate_add]
  ac_rfl

theorem family (A : Bag) (c : ℕ) (eq : A.sum = 2*c) : Family (pile A c 0) := by
  by_cases ne : A = 0
  · subst A
    simp at eq
    subst c
    simpa [pile,low] using Family.nil
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.sum_cons] at eq
  by_cases u : x%4=0
  · have h := family B (c-2*(x/4)) (by omega)
    have g := breakOne B (x/4) 0 (c-2*(x/4))
    rw [show 4*(x/4)+0=x by omega,show 2*(x/4)+(c-2*(x/4))=c by omega] at g
    rw [g]
    exact .e _ h
  by_cases v : x%4=2
  · let t := c-2*(x/4)-1
    have h := family B t (by unfold t; omega)
    have g := breakOne B (x/4) 2 (t+1)
    rw [show 4*(x/4)+2=x by omega,show 2*(x/4)+(t+1)=c by unfold t; omega,
      pile_two,← add_assoc] at g
    rw [g]
    exact .g _ h
  obtain ⟨i,C,rfl⟩ := takeOdd (A:=B) (by omega)
  rw [Multiset.sum_cons] at eq
  let a := x/4
  let b := (2*i+1)/4
  rcases (by unfold a; omega : x=4*a+1 ∨ x=4*a+3) with ex|ex <;>
    rcases (by unfold b; omega : 2*i+1=4*b+1 ∨ 2*i+1=4*b+3) with ey|ey
  · let t := c-2*a-2*b-1
    have h := family C t (by unfold t; omega)
    rw [ex,ey,show c=2*a+(2*b+(1+t)) by unfold t; omega,breakTwo]
    exact .ff _ _ h
  · let t := c-2*a-2*b-2
    have h := family C t (by unfold t; omega)
    rw [ex,ey,show c=2*a+(2*b+(2+t)) by unfold t; omega,breakTwo]
    exact .fh _ _ h
  · let t := c-2*a-2*b-2
    have h := family C t (by unfold t; omega)
    rw [ex,ey,show c=2*a+(2*b+(2+t)) by unfold t; omega,breakTwo]
    rw [add_comm (U 3 a) (U 1 b)]
    exact .fh _ _ h
  · let t := c-2*a-2*b-3
    have h := family C t (by unfold t; omega)
    rw [ex,ey,show c=2*a+(2*b+(3+t)) by unfold t; omega,breakTwo]
    exact .hh _ _ h
termination_by A.card
decreasing_by
  all_goals subst_vars
  all_goals (simp only [Multiset.card_cons]; omega)
theorem no_three {x : ℕ} {I J : Multiset ℕ}
    (good : ∀ a ∈ x ::ₘ I, 2 ≤ a) (no : 3 ∉ x ::ₘ I)
    (four : ∀ b ∈ J, b = 4)
    (hx : x + I.sum = 2*(I.card + J.card + 2)) (hy : 4 + J.sum = x + I.sum) :
    P x 4 I J := by
  have ej := Multiset.eq_replicate_of_mem four
  have sj : J.sum = J.card*4 := by
    conv_lhs => rw [ej]
    simp
  obtain ⟨A,e,t⟩ := sort2 _ good
  have h0 : (x ::ₘ I).count 3 = 0 := Multiset.count_eq_zero.mpr no
  rw [Multiset.sum_cons,Multiset.card_cons,h0] at t
  rw [h0] at e
  rw [ej,show J.card=I.card by omega]
  have := good x (Multiset.mem_cons_self _ _)
  exact (family A ((x ::ₘ I).count 2) (by omega)).real x I e.symm (by omega)
end Dry
end Mix
end Tape

theorem quad : ∀ x (I J : Multiset ℕ), 2 ≤ x → (∀ a ∈ I, 2 ≤ a) → (∀ b ∈ J, b = 4) →
    x + I.sum = 2*(I.card + J.card + 2) → 4 + J.sum = x + I.sum → P x 4 I J := by
  intro x I J hx hi four sx sy
  by_cases h : 3 ∈ x ::ₘ I
  · exact Tape.Mix.all_with_three hx hi sx sy h four
  · refine Tape.Mix.Dry.no_three ?_ h four sx sy
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl|ha
    · exact hx
    · exact hi _ ha
end Flux

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1.H1 := Flux.quad
