import OMAReductions.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Mixed quadrangles and pentagons with a five marked

Allocate a weight of one per quadrangle and one per pair of
pentagons. Reserve the marked group before normalizing all other
weights modulo six. Reflection closes the two boundary states.
The paths use gp10's strip calculus and xa1's flag predicates.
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
section book
def tint (z : V → F → Bool) (e : Edge V F) := z e.1.1.1 e.1.1.2
structure Book (X Y : Front A (Edge V F)) (B : Born A (Edge V F)) (C : Spent A (Edge V F)) : Prop where
  pay : ∀ a, total Y (Live.bill a) + total C (Corner.bill a) =
    total X (Live.bill a) + total B (Birth.bill a)
  cost : ∀ z : V → F → Bool, Sync C (tint z) →
    total Y (Live.cost (tint z)) + total C (Corner.cost (tint z)) ≤
    total X (Live.cost (tint z)) + total B (Birth.cost (tint z))

namespace Book
variable {X Y Z : Front A (Edge V F)} {B D : Born A (Edge V F)} {C G : Spent A (Edge V F)}
theorem append (h : Book X Y B C) (k : Book Y Z D G) : Book X Z (B+D) (C+G) := by
  constructor
  · intro a; simp only [total_add]; have := h.pay a; have := k.pay a; omega
  · intro w hw
    simp only [total_add]
    have := h.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inl hx)))
    have := k.cost w (fun x hx => hw x (Multiset.mem_add.mpr (.inr hx)))
    omega
theorem ofFunds (h : Funds X Y B C) : Book X Y B C :=
  ⟨h.pay, fun z => h.cost (tint z)⟩
theorem closing [Fintype A] {d : A → ℕ} {r : A → Edge V F}
    (h : Book X (X.map (Live.mirror Edge.flip)) (census d r) C) (i : A) :
    total C (Corner.bill i) = d i := by
  have e := h.pay i
  rw [total_mirror,census_pay] at e
  omega
theorem reject [Fintype A] {d : A → ℕ} {r : A → Edge V F}
    (h : Book X (X.map (Live.mirror Edge.flip)) (census d r) C) (z : V → F → Bool)
    (hw : Sync C (tint z)) (hr : ∀ a, tint z (r a) = false) :
    ∀ x ∈ C, tint z x.l = false ∧ tint z x.r = false := by
  have e := h.cost z hw
  have ez : total (census d r) (Birth.cost (tint z)) = 0 := by
    rw [total_trivial]
    simp [census,Birth.cost,hr]
  rw [total_mirror_cost X Edge.flip (tint z) (fun _ => rfl),ez] at e
  have e' : total C (Corner.cost (tint z)) = 0 := by omega
  intro x hx
  have := (total_trivial _ _).mp e' x hx
  rw [← hw x hx]
  cases he : tint z x.l <;> simp [Corner.cost,he] at this ⊢
end Book
end book
def Touch (i : V) (j : F) : Prop := ∃ q ∈ T, ∃ b c, q.rect.1 b = i ∧ q.rect.2 c = j
def Solid : Prop := ∀ t z, (∀ q ∈ T, Tile.flat q (paint t z)) →
    t = false ∧ ∃ v, ∀ q ∈ T, ∀ b c, paint t z (Tile.edge q b c) = v
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
structure Web (d : V → ℕ) (u : F → ℕ) : Prop where
  shut : Shut T
  solid : Solid T
  rows : ∃ (X : Front V (Edge V F)) (r : V → Edge V F),
    (∀ i, (r i).1.1.1 = i) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census d r) (bag T Tile.rows)
  cols : ∃ (X : Front F (Edge V F)) (r : F → Edge V F),
    (∀ j, (r j).1.1.2 = j) ∧
    Book X (X.map (Live.mirror Edge.flip)) (census u r) (bag T Tile.cols)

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
  have he := hx.reject (fun i j => z i j != f i) hw (by intro a; simp [tint,hr,f])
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
  have he := hx.reject (fun i j => z i j != f j) hw (by intro a; simp [tint,hr,f])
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
  ⟨h.closed nd,close_flat T rim h.rows h.cols h.spread,⟨_,_,hr,Book.ofFunds h.rows⟩,⟨_,_,hs,Book.ofFunds h.cols⟩⟩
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
theorem map_list (l : List ℕ) : univ.val.map l.get = (l : Multiset ℕ) := by
  rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  change ((List.map l.get (List.finRange l.length) : List ℕ) : Multiset ℕ) = _
  rw [← List.ofFn_eq_map,List.ofFn_get]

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
variable (v : ℕ → V) (f : ℕ → F) (σ : ℕ → ℕ)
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

end
def ring2 (a b : ℕ) : List Slot :=
  [⟨false,0,a,(1,1),(1,0)⟩,⟨true,1,b,(0,0),(0,1)⟩]
def ring4 (a b c d : ℕ) : List Slot :=
  [⟨false,0,a,(3,3),(1,0)⟩,⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,⟨true,3,d,(2,2),(0,3)⟩]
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
def increasing : ℕ → List ℕ → Bool
  | _, [] => true
  | k, i :: l => decide (k ≤ i) && increasing (i+1) l
theorem increasing_ok {k : ℕ} {l : List ℕ} (h : increasing k l = true) :
    l.Nodup ∧ ∀ j ∈ l, k ≤ j := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have lo : k ≤ i := of_decide_eq_true u
    obtain ⟨nd,hb⟩ := ih v
    refine ⟨List.nodup_cons.mpr ⟨fun e => ?_,nd⟩,fun j hj => ?_⟩
    · have := hb i e
      omega
    rcases List.mem_cons.mp hj with rfl|e
    · exact lo
    have := hb j e
    omega
def fresh (B : List New) (R : List Ticket) :=
  increasing 32 ((blacks B).map New.name) &&
  (increasing 32 ((whites B).map New.name) && increasing 32 (numbers R))
theorem fresh_ok {B : List New} {R : List Ticket} (h : fresh B R = true) :
    Clear B R := by
  obtain ⟨hb,g⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨a,b⟩ := increasing_ok hb
  obtain ⟨c,d⟩ := increasing_ok hw
  exact ⟨a,b,c,d,increasing_ok hr⟩

def sufficient (m : List Slot) (p₀ p₁ : Mask) (u : Change) (I J : List ℕ) (Q : List (ℕ × ℕ))
    (a : Result) :=
  decide (a.dst = m.map (Slot.sub u) ∧ Own p₀ p₁ u ∧
    fresh a.add a.emit = true ∧ (blacks a.add).map New.deg = I ∧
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
    exact offer (u:=u) (Q:={q | q ∈ Q}) run (of_decide_eq_true hl) hm (fresh_ok hv) ht V F d t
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

def tracked (B : List New) (R : List Ticket) (i k : ℕ) (p : ℕ × ℕ) :=
  ∃ a ∈ blacks B, ∃ b ∈ whites B, a.deg = p.1 ∧ b.deg = p.2 ∧
    (a.name = i ↔ a.deg = k) ∧ ∃ e ∈ R, e.1 = a.name ∧ e.2.1 = b.name
instance (B : List New) (R : List Ticket) (i k : ℕ) (p : ℕ × ℕ) :
    Decidable (tracked B R i k p) := by unfold tracked; infer_instance
def raised (k n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (if p.1=k then n+p.1 else p.1,p.2)
theorem tracked.up {B : List New} {R : List Ticket} {i k : ℕ} {p : ℕ × ℕ}
    (h : tracked B R i k p) (n : ℕ) :
    evidence (B.map (New.raiseBy (inflate (false,i) n))) R (raised k n p) := by
  obtain ⟨a,ha,b,hb,ea,eb,m,ev⟩ := h
  obtain ⟨am,aw⟩ := List.mem_filter.mp ha
  obtain ⟨bm,bw⟩ := List.mem_filter.mp hb
  let d := inflate (false,i) n
  refine ⟨a.raiseBy d,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,am,rfl⟩,aw⟩,
    b.raiseBy d,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,bm,rfl⟩,bw⟩,?_,?_,ev⟩
  · have ah : a.white = false := by simpa using aw
    simp [New.raiseBy,d,inflate,ah,raised,m,ea,ite_add]
  · simp [New.raiseBy,d,inflate,bw,raised,eb]
theorem focus {Q : Demand} (S : List (ℕ × ℕ)) (k i0 : ℕ) {l m : List Slot} {a b : Mask} {I J : List ℕ} (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (checks : (false,i0) ∉ (record L p).done ∧ (∀ z ∈ L, Below z) ∧
      Own a b u ∧ fresh (record L p).add (record L p).emit = true)
    (e : L.map (Slot.raiseBy (inflate (false,i0) n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate (false,i0) n)) = m.map (Slot.sub u))
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate (false,i0) n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate (false,i0) n)))).map New.deg = J)
    (ht : ∀ t ∈ S, tracked (record L p).add (record L p).emit i0 k t)
    (eq : Q = raised k n '' {p | p ∈ S}) :
    Path l m a b I J Q := by
  obtain ⟨free,hl,own,checked⟩ := checks
  have valid := fresh_ok checked
  let d := inflate (false,i0) n
  have run := boost h d (fun y hy => by unfold d inflate; exact if_neg (show y ≠ (false,i0) from fun ey => free (ey ▸ hy)))
  have low : ∀ z ∈ L.map (Slot.raiseBy d), Below z := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact hl w hw
  unfold d at run low
  rw [e,f] at run
  rw [e] at low
  rw [← i,← j]
  apply offer (u:=u) run low own (clear_raised d valid)
  rw [eq]
  rintro _ ⟨p,hp,rfl⟩
  exact (ht p hp).up n
theorem flex {l m : List Slot} {a b : Mask} {I J : List ℕ} (x : Label) (n : ℕ)
    (L : List Slot) (p : List ℕ) (u : Change)
    (h : replay 32 L p = some (record L p))
    (checks : x ∉ (record L p).done ∧ (∀ z ∈ L, Below z) ∧
      Own a b u ∧ fresh (record L p).add (record L p).emit = true)
    (e : L.map (Slot.raiseBy (inflate x n)) = l)
    (f : (record L p).dst.map (Slot.raiseBy (inflate x n)) = m.map (Slot.sub u))
    (i : (blacks ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = I)
    (j : (whites ((record L p).add.map (New.raiseBy (inflate x n)))).map New.deg = J) :
    Path l m a b I J ∅ := by
  obtain ⟨free,hl,own,checked⟩ := checks
  have valid := fresh_ok checked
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
theorem Path.plus {l m r : List Slot} {a b c : Mask} {I J K L : Multiset ℕ}
    (h : Path l m a b I J ∅) (k : Path m r b c K L ∅) :
    Path l r a c (I+K) (J+L) ∅ := by
  simpa only [Set.empty_union] using h.append k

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
namespace Mixed
def ring6 (a b c d e f : ℕ) : List Slot :=
  [⟨false,0,a,(5,5),(1,0)⟩,
   ⟨true,1,b,(0,0),(2,1)⟩,
   ⟨false,2,c,(1,1),(3,2)⟩,
   ⟨true,3,d,(2,2),(4,3)⟩,
   ⟨false,4,e,(3,3),(5,4)⟩,
   ⟨true,5,f,(4,4),(0,5)⟩]
set_option maxHeartbeats 2500000 in
theorem close6 (a b c d e f : ℕ) : Span.Closing (ring6 a b c d e f) (ring6 a f e d c b) := by
  intro V F z h
  let w : Env V F := ⟨fun i => z.v ((6-i)%6),fun i => z.f (6-i),fun i => z.tag (5-i)⟩
  have p01 : z.tag 0 ≠ z.tag 1 := fun e => (by decide : (0:ℕ) ≠ 1) (h 0 (by decide) 1 (by decide) e)
  have p03 : z.tag 0 ≠ z.tag 3 := fun e => (by decide : (0:ℕ) ≠ 3) (h 0 (by decide) 3 (by decide) e)
  have p05 : z.tag 0 ≠ z.tag 5 := fun e => (by decide : (0:ℕ) ≠ 5) (h 0 (by decide) 5 (by decide) e)
  have p21 : z.tag 2 ≠ z.tag 1 := fun e => (by decide : (2:ℕ) ≠ 1) (h 2 (by decide) 1 (by decide) e)
  have p23 : z.tag 2 ≠ z.tag 3 := fun e => (by decide : (2:ℕ) ≠ 3) (h 2 (by decide) 3 (by decide) e)
  have p25 : z.tag 2 ≠ z.tag 5 := fun e => (by decide : (2:ℕ) ≠ 5) (h 2 (by decide) 5 (by decide) e)
  have p41 : z.tag 4 ≠ z.tag 1 := fun e => (by decide : (4:ℕ) ≠ 1) (h 4 (by decide) 1 (by decide) e)
  have p43 : z.tag 4 ≠ z.tag 3 := fun e => (by decide : (4:ℕ) ≠ 3) (h 4 (by decide) 3 (by decide) e)
  have p45 : z.tag 4 ≠ z.tag 5 := fun e => (by decide : (4:ℕ) ≠ 5) (h 4 (by decide) 5 (by decide) e)
  refine ⟨w,?_,?_⟩
  · simp only [ring6,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,Boundary.reflect,Live.mirror,
      Edge.flip,side,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false,zero_add,add_zero,
      Nat.reduceSub,Nat.reduceMod,Multiset.map_add,Multiset.map_singleton,Bool.not_true,Bool.not_false]
    congr 1 <;> ac_rfl
  · simp only [ring6,w,Env.cut,read,atom,Slot.rekey,Boundary.plus,List.map_cons,List.map_nil,
      if_true,Bool.false_eq_true,if_false,zero_add,add_zero,Nat.reduceSub,Nat.reduceMod]
    refine ⟨?_,?_,by simp,?_⟩
    · simp [Separate,side,p01,p03,p05,p21,p23,p25,p41,p43,p45]
    · simp [Separate,side,Ne.symm p01,Ne.symm p03,Ne.symm p05,Ne.symm p21,Ne.symm p23,Ne.symm p25,Ne.symm p41,Ne.symm p43,Ne.symm p45]
    · intro k hx hy
      simp [Agree] at hx hy
      refine ⟨k (side (z.v 0) (z.f 1) (z.tag 0) false),?_⟩
      simp only [EvenTone,Multiset.mem_add,Multiset.mem_singleton]
      intro x e
      rcases e with rfl|rfl|rfl <;> constructor <;> grind
abbrev Bag := Multiset ℕ
abbrev Rim := List Slot
abbrev D (d : ℕ) : Bag := Multiset.replicate d 3
theorem mid {a b x : ℕ} : ((List.replicate a 3 ++ x :: List.replicate b 3 : List ℕ) : Bag) =
    {x} + D (a+b) := by
  rw [← Multiset.coe_add,coe_push]
  change D a + ({x} + D b) = {x} + D (a+b)
  unfold D
  rw [Multiset.replicate_add,add_left_comm]


abbrev Four (d : ℕ) : Bag := Multiset.replicate d 4
abbrev Five (d : ℕ) : Bag := Multiset.replicate d 5
abbrev mark (x : ℕ) : Demand := {p | p ∈ [(x,4),(x,5)]}
abbrev Way (l r : Rim) (a b : Mask) (K : Bag) (d e f : ℕ) (Q : Demand) :=
  Path l r a b (K+D d) (Four e+Five f) Q
variable {l r s : Rim} {a b c : Mask} {Q : Demand} {K L : Bag} {d e f i j k : ℕ}
theorem attach (h : Way l r a b K d e f Q) (t : Way r s b c L i j k ∅) :
    Way l s a c (K+L) (d+i) (e+j) (f+k) Q := by
  have u := Path.append h t
  rw [Set.union_empty,add_add_add_comm K,add_add_add_comm (Four e)] at u
  simpa only [Way,Four,D,Five,Multiset.replicate_add] using u
theorem wash {l : ℕ → Rim}
    (h : ∀ n, Way (l (n+6)) (l n) a a 0 d e f ∅)
    (i u : ℕ) : Way (l (u+6*i)) (l u) a a 0 (d*i) (e*i) (f*i) ∅ := by
  induction i with
  | zero => simpa [Way,Four,D,Five] using Path.empty (l u) a
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,← add_assoc,
      Nat.add_comm (d*i),Nat.add_comm (e*i),Nat.add_comm (f*i)]
    simpa only [add_zero] using attach (h (u+6*i)) ih
theorem charge {l : ℕ → Rim}
    (h : ∀ n, Way (l (n+6)) (l n) a a 0 6 6 0 ∅)
    (t : ∀ n, Way (l (n+6)) (l n) a a 0 18 0 12 ∅)
    (i j : ℕ) : Way (l (6*(i+j))) (l 0) a a 0 (6*i+18*j) (6*i) (12*j) ∅ := by
  have v := wash t j 0
  rw [Nat.zero_add] at v
  have w := attach (wash h i (6*j)) v
  rw [Nat.mul_add,Nat.add_comm (6*i) (6*j)]
  simpa only [zero_add, add_zero, zero_mul] using w
theorem reorder {u v : List ℕ} (h : u.Perm v) : (u : Bag) = v := Quot.sound h
theorem unroll {u v : List ℕ} {A B : Bag} {x : ℕ}
    (h : (u : Bag) = A) (t : (v : Bag) = B) :
    ((u ++ x :: v : List ℕ) : Bag) = {x} + (A+B) := by
  rw [← Multiset.coe_add,coe_push,h,t,add_left_comm]
theorem summit {l r : Rim} {a b : Mask} {A B : Bag} {U V : List ℕ} {Q : Demand}
    (h : Path l r a b (U : Bag) (V : Bag) Q) (u : (U : Bag) = A) (v : (V : Bag) = B) :
    Path l r a b A B Q := u ▸ v ▸ h

theorem recast {U V : Bag} (h : Way l r a b K d e f Q) (x : K + D d = U)
    (y : Four e+Five f=V) : Path l r a b U V Q := x ▸ y ▸ h
theorem sameX {K L : Bag} {i j : ℕ} (h : K=L) (e : i=j) :
    K+D i = L+D j := by rw [h,e]
theorem sameY {d e i j : ℕ} (h : d=i) (k : e=j) :
    Four d + Five e = Four i + Five j := by rw [h,k]
theorem twiceX {K L M : Bag} {d i j : ℕ} (h : K=L+M) (e : d=i+j) :
    K+D d = L+D i + (M+D j) := by
  rw [h,e,add_add_add_comm L (D i)]
  unfold D
  rw [Multiset.replicate_add]
theorem twiceY {d e i j s t : ℕ} (h : d=i+s) (k : e=j+t) :
    Four d + Five e = Four i + Five j + (Four s + Five t) := by
  rw [h,k,add_add_add_comm (Four i) (Five j)]
  unfold Four Five
  rw [Multiset.replicate_add,Multiset.replicate_add]

def X (e v : ℕ) : Bag := {e+v+3} + D (e+3*v-1)
def Y (e v : ℕ) : Bag := Four e + Five (2*v)
abbrev rimAlpha := ring6 1 2 2 2 2 3
abbrev rimBeta := ring6 1 3 2 2 2 2
def Carry (I J : Bag) :=
  (Path rimAlpha rimAlpha [] [] I J ∅ ∨ Path rimAlpha rimBeta [] [] I J ∅) ∧
  (Path rimBeta rimAlpha [] [] I J ∅ ∨ Path rimBeta rimBeta [] [] I J ∅)
def Seal (I J : Bag) :=
  Path rimAlpha rimAlpha [] all8 I J (mark 5) ∧ Path rimBeta rimAlpha [] all8 I J (mark 5)
variable {I J M N : Bag}

theorem Carry.zero : Carry 0 0 := ⟨Or.inl (Path.empty rimAlpha []),Or.inr (Path.empty rimBeta [])⟩
theorem Carry.more (h : Carry I J) (t : Carry K L) : Carry (I+K) (J+L) := by
  have g {r s} (w : Path r s [] [] I J ∅)
      (v : Path s rimAlpha [] [] K L ∅ ∨ Path s rimBeta [] [] K L ∅) :
      Path r rimAlpha [] [] (I+K) (J+L) ∅ ∨ Path r rimBeta [] [] (I+K) (J+L) ∅ :=
    v.imp w.plus w.plus
  exact ⟨h.1.elim (fun w => g w t.1) (fun w => g w t.2),
    h.2.elim (fun w => g w t.1) (fun w => g w t.2)⟩

theorem Carry.cap (h : Carry I J) (t : Seal K L) : Seal (I+K) (J+L) := by
  have g {r s} (w : Path r s [] [] I J ∅) (v : Path s rimAlpha [] all8 K L (mark 5)) :
      Path r rimAlpha [] all8 (I+K) (J+L) (mark 5) := by
    simpa only [Set.empty_union] using w.append v
  exact ⟨h.1.elim (fun w => g w t.1) (fun w => g w t.2),
    h.2.elim (fun w => g w t.1) (fun w => g w t.2)⟩

inductive Bad : Bag → Bag → Prop
| f (a b : ℕ) : Bad (X (2+6*a) (0+6*b)) (Y (2+6*a) (0+6*b))
| g (a b : ℕ) : Bad (X (3+6*a) (0+6*b)) (Y (3+6*a) (0+6*b))
| h (a b : ℕ) : Bad (X (4+6*a) (0+6*b)) (Y (4+6*a) (0+6*b))
| u (a b : ℕ) : Bad (X (2+6*a) (1+6*b)) (Y (2+6*a) (1+6*b))

def Packed (I J : Bag) := Carry I J ∨
  ∃ K L M N, I=K+M ∧ J=L+N ∧ Carry K L ∧ Bad M N

theorem pack_more (pairUp : ∀ {I J K L}, Bad I J → Bad K L → Carry (I+K) (J+L))
    (h : Packed I J) (a : Carry K L ∨ Bad K L) : Packed (I+K) (J+L) := by
  rcases h with h|⟨M,N,U,V,rfl,rfl,h,b⟩
  · exact a.elim (fun t => Or.inl (h.more t)) (fun t => Or.inr ⟨_,_,_,_,rfl,rfl,h,t⟩)
  rcases a with t|t
  · exact Or.inr ⟨_,_,_,_,add_right_comm M U K,add_right_comm N V L,h.more t,b⟩
  rw [add_assoc,add_assoc]
  exact Or.inl (h.more (pairUp b t))

def Ready := ∀ e v : ℕ, 0 < e+v → Carry (X e v) (Y e v) ∨ Bad (X e v) (Y e v)
def Pairs := ∀ {I J K L}, Bad I J → Bad K L → Carry (I+K) (J+L)
def Last := Seal (X 1 1) (Y 1 1) ∧
  ∀ {I J}, Bad I J → Seal (X 1 1 + I) (Y 1 1 + J)

theorem lower (L : Bag) (hl : ∀ j ∈ L, 3 ≤ j) : 3*L.card ≤ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons j T g =>
    simp only [Multiset.card_cons,Multiset.sum_cons]
    have jb := hl j (Multiset.mem_cons_self _ _)
    have := g (fun z hz => hl _ (Multiset.mem_cons_of_mem hz))
    omega

theorem arrange (one : Ready) (two : Pairs) (L : Bag) (h : ∀ i ∈ L, 3 ≤ i)
    (e v : ℕ) (wt : L.sum = 3*L.card + e + v) :
    ∃ d f K, L+D d = K+D f ∧ d+L.card=e+3*v+f ∧ Packed K (Y e v) := by
  induction L using Multiset.induction_on generalizing e v with
  | empty =>
    simp only [Multiset.sum_zero,Multiset.card_zero] at wt
    obtain rfl : e = 0 := by omega
    obtain rfl : v = 0 := by omega
    exact ⟨0,0,0,rfl,rfl,Or.inl Carry.zero⟩
  | cons i L ih =>
    have hi := h i (Multiset.mem_cons_self _ _)
    have hl : ∀ j ∈ L, 3 ≤ j := fun j hj => h _ (Multiset.mem_cons_of_mem hj)
    have low := lower L hl
    simp only [Multiset.card_cons,Multiset.sum_cons] at wt ⊢
    by_cases q : i = 3
    · subst i
      obtain ⟨d,f,K,u,r,a⟩ := ih hl e v (by omega)
      refine ⟨d,f+1,K,?_,by omega,a⟩
      rw [← Multiset.singleton_add,add_assoc,u,add_left_comm]
      unfold D
      rw [Multiset.replicate_succ,Multiset.singleton_add]
    let x := min e (i-3)
    let y := i-3-x
    have u : x ≤ e ∧ y ≤ v ∧ i=x+y+3 := by unfold y x; omega
    obtain ⟨d,f,K,w,r,a⟩ := ih hl (e-x) (v-y) (by omega)
    refine ⟨d+(x+3*y-1),f,K+X x y,?_,by omega,?_⟩
    · unfold X D
      rw [← Multiset.singleton_add,Multiset.replicate_add,← add_assoc,add_assoc ({i} : Bag) L,w,u.2.2]
      unfold D
      ac_rfl
    · have eq : Y e v = Y (e-x) (v-y) + Y x y := by
        unfold Y Four Five
        rw [add_add_add_comm,← Multiset.replicate_add,← Multiset.replicate_add,
          show e-x+x=e by omega,show 2*(v-y)+2*y=2*v by omega]
      rw [eq]
      exact pack_more two a (one x y (by omega))

theorem faces (L : Bag) (h : ∀ i ∈ L, i=4 ∨ i=5) :
    ∃ e f : ℕ, L=Four e+Five f ∧ L.sum=4*e+5*f ∧ L.card=e+f ∧
      (4 ∈ L → 0<e) ∧ (5 ∈ L → 0<f) := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0,0,rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨e,f,r,s,c,a,b⟩ := ih (fun j hj => h _ (Multiset.mem_cons_of_mem hj))
    rcases h i (Multiset.mem_cons_self _ _) with rfl|rfl
    · refine ⟨e+1,f,?_,?_,?_,by omega,?_⟩
      · rw [r,← Multiset.singleton_add,← add_assoc]
        simp [Four,Multiset.replicate_succ]
      · rw [Multiset.sum_cons]; omega
      · rw [Multiset.card_cons]; omega
      · simpa using b
    · refine ⟨e,f+1,?_,?_,?_,?_,by omega⟩
      · rw [r,← Multiset.singleton_add,add_left_comm]
        simp [Five,Multiset.replicate_succ]
      · rw [Multiset.sum_cons]; omega
      · rw [Multiset.card_cons]; omega
      · simpa using a

theorem finish (one : Ready) (two : Pairs) (last : Last)
    (x y : ℕ) (I J : Bag) (hi : ∀ i ∈ x ::ₘ I, 3 ≤ i)
    (_ : ∃ i ∈ x ::ₘ I, 6 ≤ i)
    (hj : ∀ j ∈ y ::ₘ J, j=4 ∨ j=5) (q : 4 ∈ y ::ₘ J) (p : 5 ∈ y ::ₘ J)
    (s : (x ::ₘ I).sum = 2*((x ::ₘ I).card+(y ::ₘ J).card))
    (t : (y ::ₘ J).sum = (x ::ₘ I).sum) (hx : x=5) : P x y I J := by
  subst x
  obtain ⟨a,b,r,u,w,m,n⟩ := faces _ hj
  have am := m q
  have := n p
  simp only [Multiset.card_cons,Multiset.sum_cons] at s t u w
  let e := a-1
  let v := b/2-1
  have ha : a=e+1 := by unfold e; omega
  have hb : b=2*v+2 := by unfold v; omega
  obtain ⟨d,f,K,z,eq,h⟩ := arrange one two I
    (fun j hj => hi _ (Multiset.mem_cons_of_mem hj)) e v (by omega)
  rw [show f=d+3 by omega,Nat.add_comm d 3] at z
  unfold D at z
  rw [Multiset.replicate_add,← add_assoc] at z
  have ex : 5 ::ₘ I = K + X 1 1 := by
    rw [add_right_cancel z,← Multiset.singleton_add,add_left_comm]
    rfl
  have ey : y ::ₘ J = Y e v + Y 1 1 := by
    unfold Y
    rw [r,ha,hb,add_add_add_comm (Four e)]
    unfold Four Five
    rw [Multiset.replicate_add,Multiset.replicate_add]
  have g : Seal (5 ::ₘ I) (y ::ₘ J) := by
    rw [ex,ey]
    rcases h with h|⟨M,N,U,V,k,l,c,bad⟩
    · exact h.cap last.1
    rw [k,l,add_assoc,add_assoc,add_comm U,add_comm V]
    exact c.cap (last.2 bad)
  apply (g.2.harden (by decide)).marked (close6 1 3 2 2 2 2)
  rcases hj y (Multiset.mem_cons_self _ _) with rfl|rfl <;> simp [mark]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom0x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+3) 1 2 2 2 2) [] [] ({n+4} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+3) 1 2 2 2 2).rotate 0) [] [] ([n+4] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+3) 1 2 2 2 2).rotate 0) (I:=[n+4]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [133]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+4]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+4)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay0x0y0 (n : ℕ) : Way (ring6 (n+7) 1 2 2 2 2) (ring6 (n+1) 1 2 2 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 2 2) ((ring6 (n+1) 1 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 2 2)) (m:=(ring6 (n+1) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 1 2 2 2 2) [4096, 97, 4096, 97, 4096, 99, 0, 2, 4096, 4193, 4192, 101]
      (replacement [0, 40, 43, 42, 42, 41] [120, 129, 130, 127, 128, 125]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay0x0y1 (n : ℕ) : Way (ring6 (n+7) 1 2 2 2 2) (ring6 (n+1) 1 2 2 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 2 2) ((ring6 (n+1) 1 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 2 2)) (m:=(ring6 (n+1) 1 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 1 2 2 2 2) [5120, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99]
      (replacement [0, 52, 61, 59, 60, 56] [156, 183, 184, 180, 181, 169]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom0x1 : Way (ring6 3 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 0 1 0 ∅ := by
  have hp : Path (ring6 3 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [] [4] []
      (replacement [2, 3, 4, 5, 0, 32] [2, 3, 4, 5, 96, 97]) [4096] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk0 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (0+6*b))) ((Y (1+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom0x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 1 2 2 2 2)) (fun n => pay0x0y0 (n+2)) (fun n => pay0x0y1 (n+2)) a b)) atom0x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(6*b)+3=(6*(a+b)+4) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom1x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+3) 2 2 2 2 1) [] [] ({n+4} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+3) 2 2 2 2 1).rotate 0) [] [] ([n+4] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+3) 2 2 2 2 1).rotate 0) (I:=[n+4]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [133]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+4]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+4)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay1x0y0 (n : ℕ) : Way (ring6 (n+7) 2 2 2 2 1) (ring6 (n+1) 2 2 2 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 2 1) ((ring6 (n+1) 2 2 2 2 1).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 2 1)) (m:=(ring6 (n+1) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 2 2 1) [4100, 101, 4100, 101, 4100, 99, 3, 3, 4096, 4192, 4193, 97]
      (replacement [0, 41, 42, 42, 43, 40] [123, 126, 127, 129, 130, 121]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay1x0y1 (n : ℕ) : Way (ring6 (n+7) 2 2 2 2 1) (ring6 (n+1) 2 2 2 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 2 1) ((ring6 (n+1) 2 2 2 2 1).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 2 1)) (m:=(ring6 (n+1) 2 2 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 2 2 1) [5124, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97]
      (replacement [0, 56, 60, 59, 61, 52] [168, 180, 181, 183, 184, 157]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom1x1 : Way (ring6 3 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 0 1 0 ∅ := by
  have hp : Path (ring6 3 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [] [4] []
      (replacement [4, 32, 0, 1, 2, 3] [96, 97, 0, 1, 2, 3]) [4100] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk1 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (0+6*b))) ((Y (1+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom1x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 2 2 2 2 1)) (fun n => pay1x0y0 (n+2)) (fun n => pay1x0y1 (n+2)) a b)) atom1x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(6*b)+3=(6*(a+b)+4) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom2x1 : Way (ring6 3 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 2 0 2 ∅ := by
  have hp : Path (ring6 3 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3] [5, 5] []
      (replacement [4, 5, 0, 32, 35, 34] [4, 5, 96, 105, 106, 103]) [5120, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk2 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (1+6*b))) ((Y (0+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom0x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 1 2 2 2 2)) (fun n => pay0x0y0 (n+2)) (fun n => pay0x0y1 (n+2)) a b)) atom2x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(1+6*b)+3=(6*(a+b)+4) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom3x1 : Way (ring6 3 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 2 0 2 ∅ := by
  have hp : Path (ring6 3 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3] [5, 5] []
      (replacement [2, 34, 35, 32, 0, 1] [102, 105, 106, 97, 0, 1]) [5124, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk3 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (1+6*b))) ((Y (0+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom1x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 2 2 2 2 1)) (fun n => pay1x0y0 (n+2)) (fun n => pay1x0y1 (n+2)) a b)) atom3x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(1+6*b)+3=(6*(a+b)+4) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom4x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+4) 1 2 2 2 2) [] [] ({n+5} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+4) 1 2 2 2 2).rotate 0) [] [] ([n+5] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+4) 1 2 2 2 2).rotate 0) (I:=[n+5]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [165]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom4x1 : Way (ring6 4 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 3 1 2 ∅ := by
  have hp : Path (ring6 4 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3] : List ℕ) ([5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 4 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3] [5, 5, 4] []
      (replacement [33, 34, 37, 36, 0, 32] [102, 111, 112, 109, 96, 99]) [5120, 97, 5120, 97, 4096, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4]) (v:=[4, 5, 5]) (by decide))
theorem walk4 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (1+6*b))) ((Y (1+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom4x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 1 2 2 2 2)) (fun n => pay0x0y0 (n+3)) (fun n => pay0x0y1 (n+3)) a b)) atom4x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(1+6*b)+3=(6*(a+b)+5) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom5x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+4) 2 2 2 2 1) [] [] ({n+5} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+4) 2 2 2 2 1).rotate 0) [] [] ([n+5] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+4) 2 2 2 2 1).rotate 0) (I:=[n+5]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [165]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom5x1 : Way (ring6 4 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 3 1 2 ∅ := by
  have hp : Path (ring6 4 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3] : List ℕ) ([5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 4 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3] [5, 5, 4] []
      (replacement [33, 32, 0, 36, 37, 34] [100, 97, 108, 111, 112, 103]) [5124, 101, 5124, 101, 4100, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4]) (v:=[4, 5, 5]) (by decide))
theorem walk5 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (1+6*b))) ((Y (1+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom5x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 2 2 2 2 1)) (fun n => pay1x0y0 (n+3)) (fun n => pay1x0y1 (n+3)) a b)) atom5x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(1+6*b)+3=(6*(a+b)+5) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom6x1 : Way (ring6 4 2 2 2 2 1) (ring6 1 2 2 2 2 3) [] [] 0 5 0 4 ∅ := by
  have hp : Path (ring6 4 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 4 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 32, 0, 36, 40, 39] [115, 97, 108, 120, 121, 118]) [5124, 101, 5124, 101, 5124, 97, 97, 5124, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3]) (V:=[5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk6 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (2+6*b))) ((Y (0+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom5x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 2 2 2 2 1)) (fun n => pay1x0y0 (n+3)) (fun n => pay1x0y1 (n+3)) a b)) atom6x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(2+6*b)+3=(6*(a+b)+5) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom7x1 : Way (ring6 4 1 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] 0 5 0 4 ∅ := by
  have hp : Path (ring6 4 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3] : List ℕ) ([5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 4 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3] [5, 5, 5, 5] []
      (replacement [38, 39, 40, 36, 0, 32] [117, 120, 121, 109, 96, 114]) [5120, 97, 5120, 97, 5120, 101, 99, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3]) (V:=[5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk7 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (2+6*b))) ((Y (0+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom4x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 1 2 2 2 2)) (fun n => pay0x0y0 (n+3)) (fun n => pay0x0y1 (n+3)) a b)) atom7x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(2+6*b)+3=(6*(a+b)+5) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom8x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+5) 1 2 2 2 2) [] [] ({n+6} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+5) 1 2 2 2 2).rotate 0) [] [] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+5) 1 2 2 2 2).rotate 0) (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [197]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom8x1 : Way (ring6 5 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 6 1 4 ∅ := by
  have hp : Path (ring6 5 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 5 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3] [5, 5, 5, 5, 4] []
      (replacement [40, 39, 42, 36, 0, 41] [121, 126, 127, 109, 123, 124]) [5120, 97, 5120, 97, 5120, 101, 99, 5120, 101, 4100, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 5, 4]) (v:=[4, 5, 5, 5, 5]) (by decide))
theorem walk8 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (2+6*b))) ((Y (1+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom8x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 1 2 2 2 2)) (fun n => pay0x0y0 (n+4)) (fun n => pay0x0y1 (n+4)) a b)) atom8x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(2+6*b)+3=(6*(a+b)+6) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom9x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+5) 2 2 2 2 1) [] [] ({n+6} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+5) 2 2 2 2 1).rotate 0) [] [] ([n+6] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+5) 2 2 2 2 1).rotate 0) (I:=[n+6]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [197]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom9x1 : Way (ring6 5 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 6 1 4 ∅ := by
  have hp : Path (ring6 5 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 5 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3] [5, 5, 5, 5, 4] []
      (replacement [40, 41, 0, 36, 42, 39] [123, 124, 108, 126, 127, 120]) [5124, 101, 5124, 101, 5124, 97, 97, 5124, 97, 4096, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 5, 4]) (v:=[4, 5, 5, 5, 5]) (by decide))
theorem walk9 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (2+6*b))) ((Y (1+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom9x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 2 2 2 2 1)) (fun n => pay1x0y0 (n+4)) (fun n => pay1x0y1 (n+4)) a b)) atom9x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(2+6*b)+3=(6*(a+b)+6) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom10x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+5) 1 2 1 2 2) [] [] ({n+6} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+5) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+5) 1 2 1 2 2).rotate 0) (I:=[3,3,n+6]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 193]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay10x0y0 (n : ℕ) : Way (ring6 (n+7) 1 2 1 2 2) (ring6 (n+1) 1 2 1 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 1 2 2) ((ring6 (n+1) 1 2 1 2 2).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 1 2 2)) (m:=(ring6 (n+1) 1 2 1 2 2).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 1 2 1 2 2) [4096, 1, 99, 4096, 2, 4192, 4098, 99, 4192, 4098, 99, 97]
      (replacement [0, 37, 42, 40, 43, 41] [111, 126, 127, 129, 130, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay10x0y1 (n : ℕ) : Way (ring6 (n+7) 1 2 1 2 2) (ring6 (n+1) 1 2 1 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 1 2 2) ((ring6 (n+1) 1 2 1 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 1 2 2)) (m:=(ring6 (n+1) 1 2 1 2 2).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 1 2 1 2 2) [5120, 1, 99, 5120, 99, 5122, 97, 5216, 5122, 99, 97, 5216, 103, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 5124, 1, 99, 97]
      (replacement [0, 48, 60, 58, 61, 54] [144, 180, 181, 183, 184, 163]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom10x1 : Way (ring6 5 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 6 0 5 ∅ := by
  have hp : Path (ring6 5 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 5 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3] [5, 5, 5, 5, 5] []
      (replacement [0, 37, 39, 39, 42, 41] [111, 117, 118, 126, 127, 124]) [5120, 1, 99, 5120, 99, 5122, 97, 5219, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk10 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (3+6*b))) ((Y (0+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom10x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 1 2 1 2 2)) (fun n => pay10x0y0 (n+4)) (fun n => pay10x0y1 (n+4)) a b)) atom10x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(3+6*b)+3=(6*(a+b)+6) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom11x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+5) 2 2 1 2 1) [] [] ({n+6} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+5) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+5) 2 2 1 2 1).rotate 0) (I:=[3,3,n+6]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 195]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay11x0y0 (n : ℕ) : Way (ring6 (n+7) 2 2 1 2 1) (ring6 (n+1) 2 2 1 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 1 2 1) ((ring6 (n+1) 2 2 1 2 1).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 1 2 1)) (m:=(ring6 (n+1) 2 2 1 2 1).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 1 2 1) [4100, 4, 99, 4098, 1, 4193, 4098, 97, 4195, 4100, 99, 99]
      (replacement [0, 41, 43, 40, 42, 37] [123, 129, 130, 126, 127, 113]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay11x0y1 (n : ℕ) : Way (ring6 (n+7) 2 2 1 2 1) (ring6 (n+1) 2 2 1 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 1 2 1) ((ring6 (n+1) 2 2 1 2 1).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 1 2 1)) (m:=(ring6 (n+1) 2 2 1 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 1 2 1) [5124, 4, 99, 5122, 97, 5120, 99, 5219, 5124, 99, 99, 5221, 97, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 103, 5126, 101, 101, 101, 5122, 6, 97, 99]
      (replacement [0, 54, 61, 58, 60, 48] [162, 183, 184, 180, 181, 145]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom11x1 : Way (ring6 5 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 6 0 5 ∅ := by
  have hp : Path (ring6 5 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 5 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3] [5, 5, 5, 5, 5] []
      (replacement [0, 41, 42, 39, 39, 37] [123, 126, 127, 118, 119, 112]) [5124, 4, 99, 5122, 97, 5120, 99, 5216, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk11 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (3+6*b))) ((Y (0+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom11x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 2 2 1 2 1)) (fun n => pay11x0y0 (n+4)) (fun n => pay11x0y1 (n+4)) a b)) atom11x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(3+6*b)+3=(6*(a+b)+6) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom12x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+6) 1 2 1 2 2) [] [] ({n+7} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+6) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+6) 1 2 1 2 2).rotate 0) (I:=[3,3,n+7]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 225]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom12x1 : Way (ring6 6 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 3 3 1 ∅ := by
  have hp : Path (ring6 6 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3] : List ℕ) ([4, 5, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3] [4, 5, 4, 4] []
      (replacement [37, 35, 0, 37, 38, 38] [113, 106, 111, 114, 115, 116]) [4098, 4, 97, 5120, 2, 4192, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 5, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 4]) (v:=[4, 4, 4, 5]) (by decide))
theorem walk12 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (1+6*b))) ((Y (3+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom12x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 1 2 2)) (fun n => pay10x0y0 (n+5)) (fun n => pay10x0y1 (n+5)) a b)) atom12x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(1+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom13x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+6) 2 2 1 2 1) [] [] ({n+7} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+6) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+6) 2 2 1 2 1).rotate 0) (I:=[3,3,n+7]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 227]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom13x1 : Way (ring6 6 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 3 3 1 ∅ := by
  have hp : Path (ring6 6 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3] : List ℕ) ([4, 5, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3] [4, 5, 4, 4] []
      (replacement [37, 38, 38, 37, 0, 35] [114, 115, 116, 113, 105, 111]) [4098, 1, 97, 5122, 1, 4193, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 5, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 4]) (v:=[4, 4, 4, 5]) (by decide))
theorem walk13 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (1+6*b))) ((Y (3+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom13x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 2 2 1 2 1)) (fun n => pay11x0y0 (n+5)) (fun n => pay11x0y1 (n+5)) a b)) atom13x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(1+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom14x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring4 (n+5) 1 2 2) [] [] ({n+7} : Bag) 3 0 2 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring4 (n+5) 1 2 2).rotate 0) [] [] ([3,3,3,n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring4 (n+5) 1 2 2).rotate 0) (I:=[3,3,3,n+7]) (J:=[5, 5]) (false,37) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 101, 225, 0]
      (replacement [37, 33, 36, 35] [114, 108, 109, 111]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+7]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay14x0y0 (n : ℕ) : Way (ring4 (n+7) 1 2 2) (ring4 (n+1) 1 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 1 2 2) ((ring4 (n+1) 1 2 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 1 2 2)) (m:=(ring4 (n+1) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 1 2 2) [4096, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97, 4096, 99]
      (replacement [0, 40, 43, 42] [120, 129, 130, 127]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay14x0y1 (n : ℕ) : Way (ring4 (n+7) 1 2 2) (ring4 (n+1) 1 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 1 2 2) ((ring4 (n+1) 1 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 1 2 2)) (m:=(ring4 (n+1) 1 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 1 2 2) [5120, 97, 5120, 99, 5216, 101, 5124, 97, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99]
      (replacement [0, 58, 61, 54] [174, 183, 184, 163]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom14x1 : Way (ring4 5 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 4 2 2 ∅ := by
  have hp : Path (ring4 5 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3] : List ℕ) ([4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 5 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3] [4, 5, 5, 4] []
      (replacement [37, 34, 0, 36, 38, 38] [112, 103, 108, 114, 115, 116]) [4096, 97, 5120, 99, 5122, 97, 4195] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3]) (V:=[4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 5, 4]) (v:=[4, 4, 5, 5]) (by decide))
theorem walk14 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (2+6*b))) ((Y (2+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom14x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+5) 1 2 2)) (fun n => pay14x0y0 (n+4)) (fun n => pay14x0y1 (n+4)) a b)) atom14x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(2+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom15x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring4 (n+5) 2 2 1) [] [] ({n+7} : Bag) 3 0 2 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring4 (n+5) 2 2 1).rotate 0) [] [] ([3,3,3,n+7] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring4 (n+5) 2 2 1).rotate 0) (I:=[3,3,3,n+7]) (J:=[5, 5]) (false,37) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 5124, 97, 227, 3]
      (replacement [37, 35, 36, 33] [112, 108, 109, 114]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+7]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay15x0y0 (n : ℕ) : Way (ring4 (n+7) 2 2 1) (ring4 (n+1) 2 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 1) ((ring4 (n+1) 2 2 1).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 2 1)) (m:=(ring4 (n+1) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 2 2 1) [4098, 99, 4098, 97, 4096, 99, 4098, 97, 4096, 99, 4098, 97]
      (replacement [0, 42, 43, 40] [126, 129, 130, 121]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay15x0y1 (n : ℕ) : Way (ring4 (n+7) 2 2 1) (ring4 (n+1) 2 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 1) ((ring4 (n+1) 2 2 1).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 2 1)) (m:=(ring4 (n+1) 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 2 2 1) [5122, 99, 5122, 97, 5219, 97, 5120, 101, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99]
      (replacement [0, 54, 61, 58] [162, 183, 184, 175]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom15x1 : Way (ring4 5 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 4 2 2 ∅ := by
  have hp : Path (ring4 5 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3,3] : List ℕ) ([4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 5 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3,3] [4, 5, 5, 4] []
      (replacement [37, 38, 38, 36, 0, 34] [114, 115, 116, 109, 102, 111]) [4098, 99, 5122, 97, 5120, 99, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3]) (V:=[4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 5, 4]) (v:=[4, 4, 5, 5]) (by decide))
theorem walk15 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (2+6*b))) ((Y (2+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom15x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+5) 2 2 1)) (fun n => pay15x0y0 (n+4)) (fun n => pay15x0y1 (n+4)) a b)) atom15x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(2+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom16x1 : Way (ring6 6 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 7 1 5 ∅ := by
  have hp : Path (ring6 6 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3] [5, 5, 4, 5, 5, 5] []
      (replacement [40, 39, 43, 42, 44, 41] [121, 129, 130, 132, 133, 124]) [5120, 1, 99, 5120, 99, 4098, 97, 5216, 101, 5124, 5124, 101, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3]) (V:=[5, 5, 4, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5]) (by decide))
theorem walk16 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (3+6*b))) ((Y (1+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom12x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 1 2 2)) (fun n => pay10x0y0 (n+5)) (fun n => pay10x0y1 (n+5)) a b)) atom16x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(3+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom17x1 : Way (ring6 6 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 7 1 5 ∅ := by
  have hp : Path (ring6 6 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3] [5, 5, 4, 5, 5, 5] []
      (replacement [40, 41, 44, 42, 43, 39] [123, 132, 133, 129, 130, 120]) [5124, 4, 99, 5122, 97, 4096, 99, 5219, 97, 5120, 5122, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3]) (V:=[5, 5, 4, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5]) (by decide))
theorem walk17 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (3+6*b))) ((Y (1+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom13x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 2 2 1 2 1)) (fun n => pay11x0y0 (n+5)) (fun n => pay11x0y1 (n+5)) a b)) atom17x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(3+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom18x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+6) 2 2 2 2 1) [] [] ({n+7} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+6) 2 2 2 2 1).rotate 0) [] [] ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+6) 2 2 2 2 1).rotate 0) (I:=[n+7]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [229]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+7]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom18x1 : Way (ring6 6 2 2 2 2 1) (ring6 1 2 2 2 2 3) [] [] 0 11 0 8 ∅ := by
  have hp : Path (ring6 6 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [45, 42, 0, 47, 50, 49] [136, 127, 141, 150, 151, 148]) [5124, 101, 5124, 101, 5124, 97, 97, 5124, 101, 97, 5120, 101, 5124, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk18 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (4+6*b))) ((Y (0+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom18x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 2 2 2 2 1)) (fun n => pay1x0y0 (n+5)) (fun n => pay1x0y1 (n+5)) a b)) atom18x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(4+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom19x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+6) 1 2 2 2 2) [] [] ({n+7} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+6) 1 2 2 2 2).rotate 0) [] [] ([n+7] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+6) 1 2 2 2 2).rotate 0) (I:=[n+7]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [229]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+7]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom19x1 : Way (ring6 6 1 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] 0 11 0 8 ∅ := by
  have hp : Path (ring6 6 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [45, 49, 50, 47, 0, 42] [147, 150, 151, 142, 126, 135]) [5120, 97, 5120, 97, 5120, 101, 99, 5120, 97, 99, 5124, 97, 5120, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk19 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (4+6*b))) ((Y (0+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom19x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 2 2 2)) (fun n => pay0x0y0 (n+5)) (fun n => pay0x0y1 (n+5)) a b)) atom19x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(4+6*b)+3=(6*(a+b)+7) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom20x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+7) 1 2 2 1 2) [] [] ({n+8} : Bag) 1 1 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+7) 1 2 2 1 2).rotate 0) [] [] ([3,n+8] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+7) 1 2 2 1 2).rotate 0) (I:=[3,n+8]) (J:=[4]) (false,34) n (ring6 1 2 2 2 2 3) [101, 4096, 257]
      (replacement [34, 3, 4, 5, 32, 33] [103, 3, 4, 96, 99, 102]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+8]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay20x0y0 (n : ℕ) : Way (ring6 (n+7) 1 2 2 1 2) (ring6 (n+1) 1 2 2 1 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 1 2) ((ring6 (n+1) 1 2 2 1 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 1 2)) (m:=(ring6 (n+1) 1 2 2 1 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 1 2 2 1 2) [4096, 97, 0, 3, 4096, 4192, 4193, 97, 4096, 101, 4100, 101]
      (replacement [0, 37, 43, 42, 41, 40] [111, 129, 130, 127, 124, 121]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay20x0y1 (n : ℕ) : Way (ring6 (n+7) 1 2 2 1 2) (ring6 (n+1) 1 2 2 1 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 1 2) ((ring6 (n+1) 1 2 2 1 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 1 2)) (m:=(ring6 (n+1) 1 2 2 1 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 1 2 2 1 2) [5120, 97, 0, 3, 5216, 5122, 99, 5216, 101, 5216, 103, 5126, 97, 5216, 5122, 97, 5120, 97, 5120, 99, 97, 97, 97, 5126, 1, 101, 97, 5124, 1, 99]
      (replacement [0, 43, 61, 59, 58, 50] [129, 183, 184, 180, 175, 151]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom20x1 : Way (ring6 7 1 2 2 1 2) (ring6 1 2 2 2 2 3) [] [] 0 3 4 0 ∅ := by
  have hp : Path (ring6 7 1 2 2 1 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 2 1 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3] [4, 4, 4, 4] []
      (replacement [37, 36, 0, 37, 38, 38] [113, 109, 111, 114, 115, 116]) [4096, 97, 0, 3, 4096, 4192, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk20 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (0+6*b))) ((Y (5+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom20x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 2 1 2)) (fun n => pay20x0y0 (n+6)) (fun n => pay20x0y1 (n+6)) a b)) atom20x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom21x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+7) 2 1 2 2 1) [] [] ({n+8} : Bag) 1 1 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+7) 2 1 2 2 1).rotate 0) [] [] ([3,n+8] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+7) 2 1 2 2 1).rotate 0) (I:=[3,n+8]) (J:=[4]) (false,34) n (ring6 1 3 2 2 2 2) [101, 4100, 261]
      (replacement [34, 33, 32, 1, 2, 3] [103, 100, 97, 1, 2, 102]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+8]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay21x0y0 (n : ℕ) : Way (ring6 (n+7) 2 1 2 2 1) (ring6 (n+1) 2 1 2 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 2 2 1) ((ring6 (n+1) 2 1 2 2 1).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 1 2 2 1)) (m:=(ring6 (n+1) 2 1 2 2 1).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 1 2 2 1) [4100, 101, 3, 2, 4096, 4193, 4192, 101, 4100, 97, 4096, 97]
      (replacement [0, 40, 41, 42, 43, 37] [120, 123, 126, 129, 130, 113]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay21x0y1 (n : ℕ) : Way (ring6 (n+7) 2 1 2 2 1) (ring6 (n+1) 2 1 2 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 2 2 1) ((ring6 (n+1) 2 1 2 2 1).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 1 2 2 1)) (m:=(ring6 (n+1) 2 1 2 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 1 2 2 1) [5124, 101, 3, 2, 5217, 5122, 97, 5219, 97, 5221, 97, 5120, 103, 5223, 5128, 105, 5128, 105, 5128, 103, 103, 103, 103, 5122, 8, 97, 101, 5122, 6, 97]
      (replacement [0, 50, 58, 59, 61, 43] [150, 174, 180, 183, 184, 130]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom21x1 : Way (ring6 7 2 1 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 3 4 0 ∅ := by
  have hp : Path (ring6 7 2 1 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 1 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3] [4, 4, 4, 4] []
      (replacement [37, 38, 38, 37, 0, 36] [114, 115, 116, 113, 108, 111]) [4100, 101, 3, 2, 4096, 4193, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk21 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (0+6*b))) ((Y (5+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom21x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 1 2 2 1)) (fun n => pay21x0y0 (n+6)) (fun n => pay21x0y1 (n+6)) a b)) atom21x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom22x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+7) 1 2 2 2 2) [] [] ({n+8} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+7) 1 2 2 2 2).rotate 0) [] [] ([n+8] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+7) 1 2 2 2 2).rotate 0) (I:=[n+8]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [261]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+8]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom22x1 : Way (ring6 7 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 6 4 2 ∅ := by
  have hp : Path (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3] [4, 4, 4, 5, 5, 4] []
      (replacement [41, 40, 42, 41, 43, 43] [125, 126, 127, 129, 130, 131]) [4096, 97, 4096, 101, 4100, 97, 0, 3, 5120, 5216, 99, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 5, 4]) (v:=[4, 4, 4, 4, 5, 5]) (by decide))
theorem walk22 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (1+6*b))) ((Y (4+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom22x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 2 2 2)) (fun n => pay0x0y0 (n+6)) (fun n => pay0x0y1 (n+6)) a b)) atom22x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(1+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom23x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+7) 2 2 2 2 1) [] [] ({n+8} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+7) 2 2 2 2 1).rotate 0) [] [] ([n+8] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+7) 2 2 2 2 1).rotate 0) (I:=[n+8]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [261]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+8]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom23x1 : Way (ring6 7 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 6 4 2 ∅ := by
  have hp : Path (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3,3,3,3] [4, 4, 4, 5, 5, 4] []
      (replacement [41, 43, 43, 41, 42, 40] [129, 130, 131, 126, 127, 123]) [4100, 101, 4100, 97, 4096, 101, 3, 2, 5120, 5217, 97, 4194] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 5, 4]) (v:=[4, 4, 4, 4, 5, 5]) (by decide))
theorem walk23 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (1+6*b))) ((Y (4+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom23x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 2 2 2 1)) (fun n => pay1x0y0 (n+6)) (fun n => pay1x0y1 (n+6)) a b)) atom23x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(1+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom24x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+7) 1 2 1 2 2) [] [] ({n+8} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+7) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+8] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+7) 1 2 1 2 2).rotate 0) (I:=[3,3,n+8]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 257]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+8]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom24x1 : Way (ring6 7 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 6 3 3 ∅ := by
  have hp : Path (ring6 7 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3] [4, 4, 5, 4, 5, 5] []
      (replacement [39, 37, 40, 40, 43, 42] [118, 120, 121, 129, 130, 127]) [4098, 4, 97, 4098, 1, 5217, 4098, 97, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 5]) (v:=[4, 4, 4, 5, 5, 5]) (by decide))
theorem walk24 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (2+6*b))) ((Y (3+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom24x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 1 2 2)) (fun n => pay10x0y0 (n+6)) (fun n => pay10x0y1 (n+6)) a b)) atom24x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(2+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom25x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+7) 2 2 1 2 1) [] [] ({n+8} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+7) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+8] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+7) 2 2 1 2 1).rotate 0) (I:=[3,3,n+8]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 259]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+8]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+8)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom25x1 : Way (ring6 7 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 6 3 3 ∅ := by
  have hp : Path (ring6 7 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3] [4, 4, 5, 4, 5, 5] []
      (replacement [39, 42, 43, 40, 40, 37] [126, 129, 130, 121, 122, 117]) [4098, 1, 97, 4096, 2, 5216, 4098, 99, 5218, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 5]) (v:=[4, 4, 4, 5, 5, 5]) (by decide))
theorem walk25 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (2+6*b))) ((Y (3+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom25x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 2 1 2 1)) (fun n => pay11x0y0 (n+6)) (fun n => pay11x0y1 (n+6)) a b)) atom25x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(2+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom26x1 : Way (ring6 7 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 10 2 6 ∅ := by
  have hp : Path (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3] [4, 5, 4, 5, 5, 5, 5, 5] []
      (replacement [45, 44, 46, 46, 49, 48] [136, 138, 139, 147, 148, 145]) [4096, 97, 5120, 101, 4100, 97, 97, 5120, 4, 99, 5122, 97, 5120, 99, 5217, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk26 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (3+6*b))) ((Y (2+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom22x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 2 2 2)) (fun n => pay0x0y0 (n+6)) (fun n => pay0x0y1 (n+6)) a b)) atom26x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(3+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom27x1 : Way (ring6 7 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 10 2 6 ∅ := by
  have hp : Path (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3] [4, 5, 4, 5, 5, 5, 5, 5] []
      (replacement [45, 48, 49, 46, 46, 44] [144, 147, 148, 139, 140, 135]) [4100, 101, 5124, 97, 4096, 101, 99, 5124, 1, 99, 5120, 99, 5122, 97, 5218, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk27 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (3+6*b))) ((Y (2+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom23x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 2 2 2 1)) (fun n => pay1x0y0 (n+6)) (fun n => pay1x0y1 (n+6)) a b)) atom27x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(3+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom28x1 : Way (ring6 7 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 12 1 8 ∅ := by
  have hp : Path (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [47, 48, 51, 50, 52, 47] [144, 153, 154, 156, 157, 142]) [5120, 97, 5120, 101, 97, 4096, 101, 5124, 97, 5120, 101, 99, 5124, 1, 99, 5218, 5122, 97, 5120, 101, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk28 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (4+6*b))) ((Y (1+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom22x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 2 2 2)) (fun n => pay0x0y0 (n+6)) (fun n => pay0x0y1 (n+6)) a b)) atom28x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(4+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom29x1 : Way (ring6 7 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 12 1 8 ∅ := by
  have hp : Path (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [47, 47, 52, 50, 51, 48] [142, 156, 157, 153, 154, 145]) [5124, 101, 5124, 97, 99, 4100, 97, 5120, 101, 5124, 97, 97, 5120, 4, 99, 5217, 5124, 101, 5124, 97, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk29 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (4+6*b))) ((Y (1+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom23x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 2 2 2 1)) (fun n => pay1x0y0 (n+6)) (fun n => pay1x0y1 (n+6)) a b)) atom29x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(4+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom30x1 : Way (ring6 7 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 14 0 10 ∅ := by
  have hp : Path (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [50, 46, 0, 52, 55, 54] [151, 139, 156, 165, 166, 163]) [5120, 97, 5120, 97, 5120, 101, 99, 5120, 97, 99, 5124, 97, 5120, 97, 5120, 101, 99, 5120, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk30 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (5+6*b))) ((Y (0+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom22x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 1 2 2 2 2)) (fun n => pay0x0y0 (n+6)) (fun n => pay0x0y1 (n+6)) a b)) atom30x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(5+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom31x1 : Way (ring6 7 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 14 0 10 ∅ := by
  have hp : Path (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 7 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [50, 54, 55, 52, 0, 46] [162, 165, 166, 157, 138, 150]) [5124, 101, 5124, 101, 5124, 97, 97, 5124, 101, 97, 5120, 101, 5124, 101, 5124, 97, 97, 5124, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk31 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (5+6*b))) ((Y (0+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom23x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+7) 2 2 2 2 1)) (fun n => pay1x0y0 (n+6)) (fun n => pay1x0y1 (n+6)) a b)) atom31x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(5+6*b)+3=(6*(a+b)+8) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom32x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+8) 1 2 1 2 1) [] [] ({n+9} : Bag) 2 1 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+8) 1 2 1 2 1).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+8) 1 2 1 2 1).rotate 0) (I:=[3,3,n+9]) (J:=[4]) (false,35) n (ring6 1 2 2 2 2 3) [101, 4096, 97, 291]
      (replacement [35, 33, 34, 3, 4, 5] [106, 102, 103, 3, 4, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay32x0y0 (n : ℕ) : Way (ring6 (n+7) 1 2 1 2 1) (ring6 (n+1) 1 2 1 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 1 2 1) ((ring6 (n+1) 1 2 1 2 1).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 1 2 1)) (m:=(ring6 (n+1) 1 2 1 2 1).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 1 2 1 2 1) [4096, 1, 3, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 99]
      (replacement [0, 36, 43, 41, 42, 39] [108, 129, 130, 126, 127, 118]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay32x0y1 (n : ℕ) : Way (ring6 (n+7) 1 2 1 2 1) (ring6 (n+1) 1 2 1 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 1 2 1) ((ring6 (n+1) 1 2 1 2 1).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 1 2 1)) (m:=(ring6 (n+1) 1 2 1 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 1 2 1 2 1) [5120, 1, 3, 5216, 5122, 99, 5216, 101, 5216, 103, 5126, 97, 5216, 5122, 97, 5120, 97, 5120, 99, 97, 97, 97, 5126, 1, 101, 97, 5124, 1, 99, 97]
      (replacement [0, 42, 60, 58, 61, 49] [126, 180, 181, 183, 184, 148]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom32x1 : Way (ring6 8 1 2 1 2 1) (ring6 1 2 2 2 2 3) [] [] 0 3 5 0 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3] [4, 4, 4, 4, 4] []
      (replacement [37, 38, 39, 36, 0, 37] [114, 117, 118, 110, 111, 112]) [4098, 4, 1, 4096, 4193, 4194, 4098, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk32 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (6+6*a) (0+6*b))) ((Y (6+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom32x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 1)) (fun n => pay32x0y0 (n+7)) (fun n => pay32x0y1 (n+7)) a b)) atom32x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6+6*a+(6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom33x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+8) 1 2 1 2 1) [] [] ({n+9} : Bag) 2 1 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+8) 1 2 1 2 1).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+8) 1 2 1 2 1).rotate 0) (I:=[3,3,n+9]) (J:=[4]) (false,35) n (ring6 1 3 2 2 2 2) [101, 4100, 101, 289]
      (replacement [35, 1, 2, 3, 34, 33] [106, 1, 2, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom33x1 : Way (ring6 8 1 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 3 5 0 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3] [4, 4, 4, 4, 4] []
      (replacement [37, 37, 0, 36, 39, 38] [112, 113, 108, 117, 118, 115]) [4098, 1, 0, 4096, 4192, 4195, 4100, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk33 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (6+6*a) (0+6*b))) ((Y (6+6*a) (0+6*b))) ∅ := by
  apply recast (attach (attach (atom33x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 1)) (fun n => pay32x0y0 (n+7)) (fun n => pay32x0y1 (n+7)) a b)) atom33x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6+6*a+(6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom34x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+8) 1 2 1 2 2) [] [] ({n+9} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+8) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+8) 1 2 1 2 2).rotate 0) (I:=[3,3,n+9]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 289]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom34x1 : Way (ring6 8 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 5 5 1 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3] [4, 4, 5, 4, 4, 4] []
      (replacement [40, 41, 42, 37, 0, 40] [123, 126, 127, 113, 120, 121]) [4096, 1, 99, 4098, 1, 5217, 4098, 97, 4194, 4098, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3]) (V:=[4, 4, 5, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 4, 4]) (v:=[4, 4, 4, 4, 4, 5]) (by decide))
theorem walk34 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (1+6*b))) ((Y (5+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom34x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 2)) (fun n => pay10x0y0 (n+7)) (fun n => pay10x0y1 (n+7)) a b)) atom34x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(1+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom35x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+8) 2 2 1 2 1) [] [] ({n+9} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+8) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+8) 2 2 1 2 1).rotate 0) (I:=[3,3,n+9]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 291]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom35x1 : Way (ring6 8 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 5 5 1 ∅ := by
  have hp : Path (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3] [4, 4, 5, 4, 4, 4] []
      (replacement [40, 40, 0, 37, 42, 41] [121, 122, 111, 126, 127, 124]) [4100, 4, 99, 4096, 2, 5216, 4098, 99, 4193, 4100, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3]) (V:=[4, 4, 5, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 4, 4]) (v:=[4, 4, 4, 4, 4, 5]) (by decide))
theorem walk35 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (1+6*b))) ((Y (5+6*a) (1+6*b))) ∅ := by
  apply recast (attach (attach (atom35x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 1 2 1)) (fun n => pay11x0y0 (n+7)) (fun n => pay11x0y1 (n+7)) a b)) atom35x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(1+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom36x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+8) 1 2 2 2 2) [] [] ({n+9} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+8) 1 2 2 2 2).rotate 0) [] [] ([n+9] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+8) 1 2 2 2 2).rotate 0) (I:=[n+9]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [293]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+9]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom36x1 : Way (ring6 8 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 9 4 4 ∅ := by
  have hp : Path (ring6 8 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 5, 5] []
      (replacement [43, 41, 0, 45, 48, 47] [131, 124, 135, 144, 145, 142]) [4096, 97, 4096, 97, 99, 5120, 1, 0, 4192, 5122, 99, 4192, 101, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 5, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5]) (by decide))
theorem walk36 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (2+6*b))) ((Y (4+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom36x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 2 2 2)) (fun n => pay0x0y0 (n+7)) (fun n => pay0x0y1 (n+7)) a b)) atom36x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(2+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom37x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+8) 2 2 2 2 1) [] [] ({n+9} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+8) 2 2 2 2 1).rotate 0) [] [] ([n+9] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+8) 2 2 2 2 1).rotate 0) (I:=[n+9]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [293]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+9]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom37x1 : Way (ring6 8 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 9 4 4 ∅ := by
  have hp : Path (ring6 8 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 5, 5] []
      (replacement [43, 47, 48, 45, 0, 41] [141, 144, 145, 136, 123, 129]) [4100, 101, 4100, 101, 97, 5124, 4, 1, 4193, 5122, 97, 4195, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 5, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5]) (by decide))
theorem walk37 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (2+6*b))) ((Y (4+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom37x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 2 2 1)) (fun n => pay1x0y0 (n+7)) (fun n => pay1x0y1 (n+7)) a b)) atom37x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(2+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom38x1 : Way (ring6 8 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 9 3 5 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 4, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3] [4, 5, 4, 4, 5, 5, 5, 5] []
      (replacement [46, 40, 0, 44, 48, 47] [139, 121, 132, 144, 145, 142]) [4096, 1, 99, 5120, 2, 4192, 4194, 101, 5122, 101, 5124, 101, 5124, 97, 97, 5124, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 4, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 4, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5]) (by decide))
theorem walk38 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (3+6*b))) ((Y (3+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom34x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 2)) (fun n => pay10x0y0 (n+7)) (fun n => pay10x0y1 (n+7)) a b)) atom38x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(3+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom39x1 : Way (ring6 8 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 9 3 5 ∅ := by
  have hp : Path (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 4, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3] [4, 5, 4, 4, 5, 5, 5, 5] []
      (replacement [46, 47, 48, 44, 0, 40] [141, 144, 145, 133, 120, 138]) [4100, 4, 99, 5122, 1, 4193, 4195, 97, 5122, 97, 5120, 97, 5120, 101, 99, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 4, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 4, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5]) (by decide))
theorem walk39 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (3+6*b))) ((Y (3+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom35x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 1 2 1)) (fun n => pay11x0y0 (n+7)) (fun n => pay11x0y1 (n+7)) a b)) atom39x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(3+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom40x1 : Way (ring6 8 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 11 2 7 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 4, 5, 5, 4] []
      (replacement [44, 48, 51, 50, 0, 39] [144, 153, 154, 151, 117, 132]) [5120, 1, 99, 5120, 99, 5122, 97, 5218, 5221, 4102, 103, 5126, 103, 97, 0, 101, 5124, 97, 4096, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 5, 5, 4, 5, 5, 4]) (v:=[4, 4, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk40 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (4+6*b))) ((Y (2+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom34x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 2)) (fun n => pay10x0y0 (n+7)) (fun n => pay10x0y1 (n+7)) a b)) atom40x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(4+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom41x1 : Way (ring6 8 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 11 2 7 ∅ := by
  have hp : Path (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 4, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 4, 5, 5, 4] []
      (replacement [44, 39, 0, 50, 51, 48] [133, 119, 150, 153, 154, 145]) [5124, 4, 99, 5122, 97, 5120, 99, 5217, 5218, 4098, 97, 5120, 97, 101, 5, 101, 5120, 101, 4100, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 5, 5, 4, 5, 5, 4]) (v:=[4, 4, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk41 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (4+6*b))) ((Y (2+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom35x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 1 2 1)) (fun n => pay11x0y0 (n+7)) (fun n => pay11x0y1 (n+7)) a b)) atom41x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(4+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom42x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+8) 2 2 1 2 1) [] [] ({n+9} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+8) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+8) 2 2 1 2 1).rotate 0) (I:=[3,3,n+9]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 291]
      (replacement [35, 33, 34, 3, 4, 5] [106, 102, 103, 3, 4, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom42x1 : Way (ring6 8 2 2 1 2 1) (ring6 1 2 2 2 2 3) [] [] 0 13 1 9 ∅ := by
  have hp : Path (ring6 8 2 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [52, 45, 0, 50, 54, 53] [157, 136, 150, 162, 163, 160]) [5122, 1, 97, 5122, 97, 5120, 99, 4192, 101, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 101, 5124, 97, 97, 5124, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk42 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (1+6*a) (5+6*b))) ((Y (1+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom42x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 1 2 1)) (fun n => pay11x0y0 (n+7)) (fun n => pay11x0y1 (n+7)) a b)) atom42x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(5+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom43x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+8) 1 2 1 2 2) [] [] ({n+9} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+8) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+9] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+8) 1 2 1 2 2).rotate 0) (I:=[3,3,n+9]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 289]
      (replacement [35, 1, 2, 3, 34, 33] [106, 1, 2, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+9]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+9)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom43x1 : Way (ring6 8 1 2 1 2 2) (ring6 1 3 2 2 2 2) [] [] 0 13 1 9 ∅ := by
  have hp : Path (ring6 8 1 2 1 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 1 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [52, 53, 54, 50, 0, 45] [159, 162, 163, 151, 135, 156]) [5122, 4, 97, 5120, 99, 5122, 97, 4195, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 97, 5120, 101, 99, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk43 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (1+6*a) (5+6*b))) ((Y (1+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom43x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 1 2 2)) (fun n => pay10x0y0 (n+7)) (fun n => pay10x0y1 (n+7)) a b)) atom43x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 1+6*a+(5+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom44x1 : Way (ring6 8 2 2 2 2 1) (ring6 1 2 2 2 2 3) [] [] 0 17 0 12 ∅ := by
  have hp : Path (ring6 8 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 2 2 2 2 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [55, 52, 0, 57, 60, 59] [166, 157, 171, 180, 181, 178]) [5124, 101, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 101, 99, 5120, 101, 97, 5122, 97, 5120, 101, 97, 5120, 101, 5124, 97, 99, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk44 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] ((X (0+6*a) (6+6*b))) ((Y (0+6*a) (6+6*b))) ∅ := by
  apply recast (attach (attach (atom37x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 2 2 2 2 1)) (fun n => pay1x0y0 (n+7)) (fun n => pay1x0y1 (n+7)) a b)) atom44x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(6+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom45x1 : Way (ring6 8 1 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] 0 17 0 12 ∅ := by
  have hp : Path (ring6 8 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 8 1 2 2 2 2) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [55, 59, 60, 57, 0, 52] [177, 180, 181, 172, 156, 165]) [5120, 97, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 97, 97, 5124, 97, 99, 5122, 101, 5124, 97, 99, 5124, 97, 5120, 101, 97, 5120, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk45 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 3 2 2 2 2) [] [] ((X (0+6*a) (6+6*b))) ((Y (0+6*a) (6+6*b))) ∅ := by
  apply recast (attach (attach (atom36x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+8) 1 2 2 2 2)) (fun n => pay0x0y0 (n+7)) (fun n => pay0x0y1 (n+7)) a b)) atom45x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 6*a+(6+6*b)+3=(6*(a+b)+9) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom46x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+9) 1 2 2 2 2) [] [] ({n+10} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+9) 1 2 2 2 2).rotate 0) [] [] ([n+10] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+9) 1 2 2 2 2).rotate 0) (I:=[n+10]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [325]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+10]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom46x1 : Way (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 10 5 4 ∅ := by
  have hp : Path (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5, 4, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3] [4, 4, 4, 5, 5, 4, 4, 5, 5] []
      (replacement [43, 46, 50, 47, 0, 41] [138, 150, 151, 142, 123, 129]) [4096, 97, 4096, 101, 4100, 99, 3, 3, 5120, 5216, 4194, 101, 4193, 97, 5124, 5124, 101, 0, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 5, 4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 5, 4, 4, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5]) (by decide))
theorem walk46 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (2+6*b))) ((Y (5+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom46x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 1 2 2 2 2)) (fun n => pay0x0y0 (n+8)) (fun n => pay0x0y1 (n+8)) a b)) atom46x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(2+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom47x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+9) 2 2 2 2 1) [] [] ({n+10} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+9) 2 2 2 2 1).rotate 0) [] [] ([n+10] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+9) 2 2 2 2 1).rotate 0) (I:=[n+10]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [325]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+10]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom47x1 : Way (ring6 9 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 10 5 4 ∅ := by
  have hp : Path (ring6 9 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5, 4, 4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3] [4, 4, 4, 5, 5, 4, 4, 5, 5] []
      (replacement [43, 41, 0, 47, 50, 46] [130, 125, 141, 150, 151, 139]) [4100, 101, 4100, 97, 4096, 99, 0, 2, 5120, 5217, 4195, 97, 4196, 103, 5122, 5124, 99, 5, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 5, 4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 5, 4, 4, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5]) (by decide))
theorem walk47 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (2+6*b))) ((Y (5+6*a) (2+6*b))) ∅ := by
  apply recast (attach (attach (atom47x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 2 2 2 2 1)) (fun n => pay1x0y0 (n+8)) (fun n => pay1x0y1 (n+8)) a b)) atom47x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(2+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom48x1 : Way (ring6 9 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 12 4 6 ∅ := by
  have hp : Path (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 5, 5, 5, 4, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 5, 5, 5, 4, 5] []
      (replacement [46, 47, 53, 51, 0, 43] [141, 159, 160, 156, 129, 138]) [4096, 97, 4096, 101, 97, 5120, 4, 2, 4192, 5122, 99, 5218, 5122, 97, 99, 5216, 4098, 103, 97, 5126, 1, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 5, 5, 5, 4, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 5, 5, 5, 4, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk48 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (3+6*b))) ((Y (4+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom46x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 1 2 2 2 2)) (fun n => pay0x0y0 (n+8)) (fun n => pay0x0y1 (n+8)) a b)) atom48x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(3+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom49x1 : Way (ring6 9 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 12 4 6 ∅ := by
  have hp : Path (ring6 9 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 5, 5, 5, 4, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 5, 5, 5, 4, 5] []
      (replacement [46, 43, 0, 51, 53, 47] [139, 131, 156, 159, 160, 143]) [4100, 101, 4100, 97, 99, 5124, 1, 3, 4193, 5122, 97, 5217, 5124, 101, 97, 5221, 4102, 97, 101, 5120, 6, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 5, 5, 5, 4, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 5, 5, 5, 4, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk49 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (3+6*b))) ((Y (4+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom47x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 2 2 2 2 1)) (fun n => pay1x0y0 (n+8)) (fun n => pay1x0y1 (n+8)) a b)) atom49x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(3+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom50x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+9) 2 2 1 2 1) [] [] ({n+10} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+9) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+10] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+9) 2 2 1 2 1).rotate 0) (I:=[3,3,n+10]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 323]
      (replacement [35, 33, 34, 3, 4, 5] [106, 102, 103, 3, 4, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+10]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom50x1 : Way (ring6 9 2 2 1 2 1) (ring6 1 2 2 2 2 3) [] [] 0 12 3 7 ∅ := by
  have hp : Path (ring6 9 2 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 0) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 5, 5, 4, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 2 2 1 2 1) ((ring6 1 2 2 2 2 3).rotate 0) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 5, 5, 4, 5, 5, 5, 5] []
      (replacement [51, 48, 50, 40, 0, 52] [154, 150, 151, 122, 156, 159]) [4098, 1, 97, 4096, 2, 5217, 5122, 97, 5217, 4195, 97, 5120, 103, 97, 5124, 97, 5120, 101, 99, 101, 5124, 1] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 5, 5, 4, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 5, 5, 4, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk50 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (4+6*b))) ((Y (3+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom50x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 2 2 1 2 1)) (fun n => pay11x0y0 (n+8)) (fun n => pay11x0y1 (n+8)) a b)) atom50x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(4+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom51x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+9) 1 2 1 2 2) [] [] ({n+10} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+9) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+10] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+9) 1 2 1 2 2).rotate 0) (I:=[3,3,n+10]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 321]
      (replacement [35, 1, 2, 3, 34, 33] [106, 1, 2, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+10]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom51x1 : Way (ring6 9 1 2 1 2 2) (ring6 1 3 2 2 2 2) [] [] 0 12 3 7 ∅ := by
  have hp : Path (ring6 9 1 2 1 2 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 5, 5, 4, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 1 2 1 2 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 5, 5, 4, 5, 5, 5, 5] []
      (replacement [51, 52, 0, 40, 50, 48] [159, 157, 120, 150, 151, 153]) [4098, 4, 97, 4098, 1, 5216, 5122, 99, 5218, 4196, 103, 5126, 97, 101, 5122, 103, 5126, 99, 99, 97, 5122, 6] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 5, 5, 4, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 5, 5, 4, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk51 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (4+6*b))) ((Y (3+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom51x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 1 2 1 2 2)) (fun n => pay10x0y0 (n+8)) (fun n => pay10x0y1 (n+8)) a b)) atom51x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(4+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom52x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+9) 1 2 1 2 2) [] [] ({n+10} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+9) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+10] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+9) 1 2 1 2 2).rotate 0) (I:=[3,3,n+10]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 321]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+10]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom52x1 : Way (ring6 9 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 14 2 9 ∅ := by
  have hp : Path (ring6 9 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5] []
      (replacement [53, 52, 56, 38, 0, 54] [160, 168, 169, 116, 162, 165]) [4096, 1, 99, 5122, 1, 5217, 5217, 5218, 4098, 97, 101, 5120, 103, 97, 5120, 103, 5126, 97, 97, 99, 5122, 103, 5124, 1, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk52 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (5+6*b))) ((Y (2+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom52x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 1 2 1 2 2)) (fun n => pay10x0y0 (n+8)) (fun n => pay10x0y1 (n+8)) a b)) atom52x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(5+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom53x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+9) 2 2 1 2 1) [] [] ({n+10} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+9) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+10] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+9) 2 2 1 2 1).rotate 0) (I:=[3,3,n+10]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 323]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+10]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+10)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom53x1 : Way (ring6 9 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 14 2 9 ∅ := by
  have hp : Path (ring6 9 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 9 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5] []
      (replacement [53, 54, 0, 38, 56, 52] [165, 163, 114, 168, 169, 159]) [4100, 4, 99, 5120, 2, 5216, 5216, 5221, 4102, 103, 97, 5126, 97, 101, 5126, 97, 5120, 103, 101, 99, 5124, 97, 5122, 6, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk53 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (5+6*b))) ((Y (2+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom53x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+9) 2 2 1 2 1)) (fun n => pay11x0y0 (n+8)) (fun n => pay11x0y1 (n+8)) a b)) atom53x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(5+6*b)+3=(6*(a+b)+10) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom54x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+10) 1 2 2 2 2) [] [] ({n+11} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+10) 1 2 2 2 2).rotate 0) [] [] ([n+11] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+10) 1 2 2 2 2).rotate 0) (I:=[n+11]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [357]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+11]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+11)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom54x1 : Way (ring6 10 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 13 5 6 ∅ := by
  have hp : Path (ring6 10 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5] []
      (replacement [51, 53, 55, 44, 0, 50] [159, 165, 166, 134, 150, 153]) [4096, 97, 4096, 97, 4096, 99, 0, 2, 5120, 4192, 4194, 101, 5219, 5126, 97, 101, 5126, 103, 5126, 97, 97, 5126, 1, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk54 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (3+6*b))) ((Y (5+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom54x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 1 2 2 2 2)) (fun n => pay0x0y0 (n+9)) (fun n => pay0x0y1 (n+9)) a b)) atom54x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(3+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom55x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+10) 2 2 2 2 1) [] [] ({n+11} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+10) 2 2 2 2 1).rotate 0) [] [] ([n+11] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+10) 2 2 2 2 1).rotate 0) (I:=[n+11]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [357]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+11]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+11)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom55x1 : Way (ring6 10 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 13 5 6 ∅ := by
  have hp : Path (ring6 10 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5] []
      (replacement [51, 50, 0, 44, 55, 53] [154, 151, 132, 165, 166, 160]) [4100, 101, 4100, 101, 4100, 99, 3, 3, 5120, 4193, 4195, 97, 5218, 5122, 103, 97, 5120, 97, 5120, 103, 101, 5120, 6, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 4, 5, 4, 4, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk55 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (3+6*b))) ((Y (5+6*a) (3+6*b))) ∅ := by
  apply recast (attach (attach (atom55x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 2 2 2 2 1)) (fun n => pay1x0y0 (n+9)) (fun n => pay1x0y1 (n+9)) a b)) atom55x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(3+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom56x1 : Way (ring6 10 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 15 4 8 ∅ := by
  have hp : Path (ring6 10 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [54, 50, 0, 55, 58, 57] [163, 151, 165, 174, 175, 172]) [4096, 97, 4096, 97, 99, 5124, 1, 3, 4192, 5122, 99, 4192, 101, 5124, 97, 5120, 101, 97, 5120, 101, 5124, 101, 97, 5122, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk56 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (4+6*b))) ((Y (4+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom54x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 1 2 2 2 2)) (fun n => pay0x0y0 (n+9)) (fun n => pay0x0y1 (n+9)) a b)) atom56x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(4+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom57x1 : Way (ring6 10 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 15 4 8 ∅ := by
  have hp : Path (ring6 10 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [54, 57, 58, 55, 0, 50] [171, 174, 175, 166, 150, 162]) [4100, 101, 4100, 101, 97, 5120, 4, 2, 4193, 5122, 97, 4195, 97, 5120, 101, 5124, 97, 99, 5124, 97, 5120, 97, 99, 5122, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk57 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (4+6*b))) ((Y (4+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom55x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 2 2 2 2 1)) (fun n => pay1x0y0 (n+9)) (fun n => pay1x0y1 (n+9)) a b)) atom57x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(4+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom58x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+10) 1 2 1 2 2) [] [] ({n+11} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+10) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+11] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+10) 1 2 1 2 2).rotate 0) (I:=[3,3,n+11]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 353]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+11]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+11)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom58x1 : Way (ring6 10 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 15 3 9 ∅ := by
  have hp : Path (ring6 10 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [54, 50, 0, 55, 58, 57] [163, 151, 165, 174, 175, 172]) [4098, 4, 97, 5122, 1, 4192, 5216, 5221, 4102, 103, 5126, 103, 97, 0, 101, 5124, 101, 97, 5120, 101, 5124, 101, 97, 5122, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk58 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (5+6*b))) ((Y (3+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom58x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 1 2 1 2 2)) (fun n => pay10x0y0 (n+9)) (fun n => pay10x0y1 (n+9)) a b)) atom58x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(5+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom59x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+10) 2 2 1 2 1) [] [] ({n+11} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+10) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+11] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+10) 2 2 1 2 1).rotate 0) (I:=[3,3,n+11]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 355]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+11]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+11)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom59x1 : Way (ring6 10 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 15 3 9 ∅ := by
  have hp : Path (ring6 10 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 10 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [54, 57, 58, 55, 0, 50] [171, 174, 175, 166, 150, 162]) [4098, 1, 97, 5120, 2, 4193, 5217, 5218, 4098, 97, 5120, 97, 101, 5, 101, 5120, 97, 99, 5124, 97, 5120, 97, 99, 5122, 101, 5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk59 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (5+6*b))) ((Y (3+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom59x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+10) 2 2 1 2 1)) (fun n => pay11x0y0 (n+9)) (fun n => pay11x0y1 (n+9)) a b)) atom59x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(5+6*b)+3=(6*(a+b)+11) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom60x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+11) 1 2 2 2 2) [] [] ({n+12} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+11) 1 2 2 2 2).rotate 0) [] [] ([n+12] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+11) 1 2 2 2 2).rotate 0) (I:=[n+12]) (J:=[]) (false,32) n (ring6 1 2 2 2 2 3) [389]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+12]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+12)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom60x1 : Way (ring6 11 1 2 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 16 5 8 ∅ := by
  have hp : Path (ring6 11 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 11 1 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [58, 56, 57, 55, 60, 59] [175, 171, 172, 180, 181, 178]) [4096, 97, 4096, 101, 97, 5124, 4, 1, 4192, 5122, 99, 4194, 4098, 101, 97, 5124, 97, 99, 5122, 101, 5122, 1, 99, 5217, 5124, 97, 99, 5124, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk60 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (4+6*b))) ((Y (5+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom60x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+11) 1 2 2 2 2)) (fun n => pay0x0y0 (n+10)) (fun n => pay0x0y1 (n+10)) a b)) atom60x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(4+6*b)+3=(6*(a+b)+12) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom61x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+11) 2 2 2 2 1) [] [] ({n+12} : Bag) 0 0 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+11) 2 2 2 2 1).rotate 0) [] [] ([n+12] : List ℕ) ([] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+11) 2 2 2 2 1).rotate 0) (I:=[n+12]) (J:=[]) (false,32) n (ring6 1 3 2 2 2 2) [389]
      (replacement [32, 1, 2, 3, 4, 5] [97, 1, 2, 3, 4, 96]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+12]) (V:=[]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=0) (x:=n+12)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom61x1 : Way (ring6 11 2 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 16 5 8 ∅ := by
  have hp : Path (ring6 11 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 11 2 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5] []
      (replacement [58, 59, 60, 55, 57, 56] [177, 180, 181, 171, 172, 174]) [4100, 101, 4100, 97, 99, 5120, 1, 0, 4193, 5122, 97, 4193, 4100, 97, 99, 5120, 101, 97, 5122, 97, 5122, 4, 99, 5218, 5122, 101, 97, 5120, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk61 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (4+6*b))) ((Y (5+6*a) (4+6*b))) ∅ := by
  apply recast (attach (attach (atom61x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+11) 2 2 2 2 1)) (fun n => pay1x0y0 (n+10)) (fun n => pay1x0y1 (n+10)) a b)) atom61x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(4+6*b)+3=(6*(a+b)+12) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom62x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring2 (n+10) 1) [] [] ({n+12} : Bag) 3 0 2 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring2 (n+10) 1).rotate 0) [] [] ([3,3,3,n+12] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,n+12]) (J:=[5, 5]) (false,38) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 5120, 97, 0, 387, 0]
      (replacement [38, 35] [117, 114]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+12]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+12)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay62x0y0 (n : ℕ) : Way (ring2 (n+7) 1) (ring2 (n+1) 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring2 (n+7) 1) ((ring2 (n+1) 1).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring2 (n+7) 1)) (m:=(ring2 (n+1) 1).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring2 7 1) [4096, 4192, 4192, 4193, 97, 4096, 97, 4096, 101, 0, 4, 3]
      (replacement [0, 34] [102, 129]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay62x0y1 (n : ℕ) : Way (ring2 (n+7) 1) (ring2 (n+1) 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring2 (n+7) 1) ((ring2 (n+1) 1).rotate 0) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring2 (n+7) 1)) (m:=(ring2 (n+1) 1).rotate 0) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring2 7 1) [5120, 5216, 5217, 97, 5216, 5122, 101, 97, 5216, 105, 5128, 97, 103, 5128, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 97, 5124, 1, 7, 99, 0, 2]
      (replacement [0, 51] [183, 154]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom62x1 : Way (ring2 10 1) (ring6 1 2 2 2 2 3) [] [] 0 15 4 8 ∅ := by
  have hp : Path (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 10 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4] []
      (replacement [55, 52, 0, 54, 56, 56] [166, 157, 162, 168, 169, 170]) [5120, 4192, 4192, 4196, 103, 5126, 103, 97, 5120, 103, 97, 5120, 103, 5124, 1, 99, 5124, 99, 3, 99, 5120, 99, 5122, 97, 4195] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk62 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (5+6*b))) ((Y (4+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom62x0 (6*(a+b))) (charge (l:=fun n => (ring2 (n+10) 1)) (fun n => pay62x0y0 (n+9)) (fun n => pay62x0y1 (n+9)) a b)) atom62x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(5+6*b)+3=(6*(a+b)+12) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom63x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring2 (n+10) 1) [] [] ({n+12} : Bag) 3 0 2 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring2 (n+10) 1).rotate 0) [] [] ([3,3,3,n+12] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring2 (n+10) 1).rotate 0) (I:=[3,3,3,n+12]) (J:=[5, 5]) (false,38) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 5124, 101, 3, 387, 1]
      (replacement [38, 35] [115, 117]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+12]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+12)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom63x1 : Way (ring2 10 1) (ring6 1 3 2 2 2 2) [] [] 0 15 4 8 ∅ := by
  have hp : Path (ring2 10 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 10 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4] []
      (replacement [55, 56, 56, 54, 0, 52] [168, 169, 170, 163, 156, 165]) [5120, 4193, 4193, 4195, 97, 5120, 97, 101, 5126, 97, 101, 5126, 97, 5122, 6, 97, 5120, 99, 0, 99, 5122, 97, 5120, 99, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 4]) (v:=[4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk63 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (5+6*b))) ((Y (4+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom63x0 (6*(a+b))) (charge (l:=fun n => (ring2 (n+10) 1)) (fun n => pay62x0y0 (n+9)) (fun n => pay62x0y1 (n+9)) a b)) atom63x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(5+6*b)+3=(6*(a+b)+12) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom64x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+12) 1 2 1 2 2) [] [] ({n+13} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+12) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+13] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+12) 1 2 1 2 2).rotate 0) (I:=[3,3,n+13]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 417]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+13]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+13)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom64x1 : Way (ring6 12 1 2 1 2 2) (ring6 1 2 2 2 2 3) [] [] 0 17 5 9 ∅ := by
  have hp : Path (ring6 12 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 12 1 2 1 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [0, 57, 61, 59, 62, 60] [171, 183, 184, 186, 187, 181]) [4098, 4, 97, 4096, 2, 5217, 4098, 97, 5219, 4100, 97, 97, 4192, 103, 5126, 103, 5126, 97, 97, 5126, 1, 5, 97, 5120, 99, 5122, 97, 5216, 5122, 99, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk64 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (5+6*a) (5+6*b))) ((Y (5+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom64x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+12) 1 2 1 2 2)) (fun n => pay10x0y0 (n+11)) (fun n => pay10x0y1 (n+11)) a b)) atom64x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(5+6*b)+3=(6*(a+b)+13) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom65x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+12) 2 2 1 2 1) [] [] ({n+13} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+12) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+13] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+12) 2 2 1 2 1).rotate 0) (I:=[3,3,n+13]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 419]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+13]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+13)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom65x1 : Way (ring6 12 2 2 1 2 1) (ring6 1 3 2 2 2 2) [] [] 0 17 5 9 ∅ := by
  have hp : Path (ring6 12 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 12 2 2 1 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] [4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5] []
      (replacement [0, 60, 62, 59, 61, 57] [180, 186, 187, 183, 184, 172]) [4098, 1, 97, 4098, 1, 5216, 4098, 99, 5216, 4098, 101, 99, 4197, 97, 5120, 97, 5120, 103, 101, 5120, 6, 4, 97, 5122, 97, 5120, 99, 5219, 5124, 99, 99] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[4, 4, 5, 4, 5, 4, 4, 5, 5, 5, 5, 5, 5, 5]) (v:=[4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (by decide))
theorem walk65 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (5+6*a) (5+6*b))) ((Y (5+6*a) (5+6*b))) ∅ := by
  apply recast (attach (attach (atom65x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+12) 2 2 1 2 1)) (fun n => pay11x0y0 (n+11)) (fun n => pay11x0y1 (n+11)) a b)) atom65x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 5+6*a+(5+6*b)+3=(6*(a+b)+13) by omega]
    apply sameX
    · ac_rfl
    · omega
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom66x1 (n : ℕ) : Way (ring6 4 1 2 2 2 2) (ring6 (n+3) 2 1 3 2 2) [] [] ({n+5} : Bag) 1 3 0 ∅ := by
  have hp : Path (ring6 4 1 2 2 2 2) ((ring6 (n+3) 2 1 3 2 2).rotate 2) [] [] ([n+5,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 4 1 2 2 2 2)) (m:=(ring6 (n+3) 2 1 3 2 2).rotate 2) (I:=[n+5,3]) (J:=[4, 4, 4]) (false,33) n (ring6 4 1 2 2 2 2) [4096, 161, 4096, 97, 4096]
      (replacement [33, 34, 35, 36, 0, 32] [102, 105, 108, 109, 96, 99]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=1) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay66x1y0 (n : ℕ) : Way (ring6 (n+7) 2 1 3 2 2) (ring6 (n+1) 2 1 3 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 3 2 2) ((ring6 (n+1) 2 1 3 2 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 1 3 2 2)) (m:=(ring6 (n+1) 2 1 3 2 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 1 3 2 2) [97, 4100, 97, 4096, 97, 4096, 99, 0, 2, 4096, 4193, 4192]
      (replacement [0, 41, 42, 43, 43, 42] [123, 126, 129, 130, 131, 128]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay66x1y1 (n : ℕ) : Way (ring6 (n+7) 2 1 3 2 2) (ring6 (n+1) 2 1 3 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 3 2 2) ((ring6 (n+1) 2 1 3 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 1 3 2 2)) (m:=(ring6 (n+1) 2 1 3 2 2).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 1 3 2 2) [97, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97]
      (replacement [0, 53, 58, 60, 61, 57] [159, 174, 180, 183, 184, 172]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom66x2 : Way (ring6 3 2 1 3 2 2) (ring6 1 2 2 2 2 3) [] [] 0 1 1 0 ∅ := by
  have hp : Path (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3] [4] []
      (replacement [32, 3, 4, 5, 0, 33] [97, 3, 4, 5, 99, 100]) [97, 4100] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk66 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (0+6*b))+(X (2+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom4x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 1 2 2 2 2)) (fun n => pay0x0y0 (n+3)) (fun n => pay0x0y1 (n+3)) a b)) (atom66x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+3) 2 1 3 2 2)) (fun n => pay66x1y0 (n+2)) (fun n => pay66x1y1 (n+2)) c d)) atom66x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 2+6*c+(6*d)+3=(6*(c+d)+5) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom67x1 (n : ℕ) : Way (ring6 4 2 2 2 2 1) (ring6 (n+3) 2 2 3 1 2) [] [] ({n+5} : Bag) 1 3 0 ∅ := by
  have hp : Path (ring6 4 2 2 2 2 1) ((ring6 (n+3) 2 2 3 1 2).rotate 2) [] [] ([n+5,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 4 2 2 2 2 1)) (m:=(ring6 (n+3) 2 2 3 1 2).rotate 2) (I:=[n+5,3]) (J:=[4, 4, 4]) (false,33) n (ring6 4 2 2 2 2 1) [4100, 165, 4100, 101, 4100]
      (replacement [33, 32, 0, 36, 35, 34] [100, 97, 108, 109, 106, 103]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=1) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay67x1y0 (n : ℕ) : Way (ring6 (n+7) 2 2 3 1 2) (ring6 (n+1) 2 2 3 1 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 3 1 2) ((ring6 (n+1) 2 2 3 1 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 3 1 2)) (m:=(ring6 (n+1) 2 2 3 1 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 3 1 2) [99, 4096, 101, 4100, 101, 4100, 99, 3, 3, 4096, 4192, 4193]
      (replacement [0, 42, 43, 43, 42, 41] [126, 129, 130, 131, 128, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay67x1y1 (n : ℕ) : Way (ring6 (n+7) 2 2 3 1 2) (ring6 (n+1) 2 2 3 1 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 3 1 2) ((ring6 (n+1) 2 2 3 1 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 3 1 2)) (m:=(ring6 (n+1) 2 2 3 1 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 3 1 2) [99, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101]
      (replacement [0, 57, 61, 60, 58, 53] [171, 183, 184, 181, 175, 160]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom67x2 : Way (ring6 3 2 2 3 1 2) (ring6 1 3 2 2 2 2) [] [] 0 1 1 0 ∅ := by
  have hp : Path (ring6 3 2 2 3 1 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 2 3 1 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3] [4] []
      (replacement [32, 33, 0, 1, 2, 3] [99, 100, 0, 1, 2, 96]) [99, 4096] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk67 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (0+6*b))+(X (2+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom5x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+4) 2 2 2 2 1)) (fun n => pay1x0y0 (n+3)) (fun n => pay1x0y1 (n+3)) a b)) (atom67x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+3) 2 2 3 1 2)) (fun n => pay67x1y0 (n+2)) (fun n => pay67x1y1 (n+2)) c d)) atom67x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 2+6*c+(6*d)+3=(6*(c+d)+5) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom68x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+5) 2 1 2 2 1) [] [] ({n+6} : Bag) 1 1 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+5) 2 1 2 2 1).rotate 0) [] [] ([3,n+6] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+5) 2 1 2 2 1).rotate 0) (I:=[3,n+6]) (J:=[4]) (false,34) n (ring6 1 2 2 2 2 3) [101, 4096, 197]
      (replacement [34, 33, 2, 3, 4, 5] [103, 100, 2, 3, 4, 102]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+6]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom68x1 (n : ℕ) : Way (ring6 5 2 1 2 2 1) (ring6 (n+1) 2 2 2 2 3) [] [] ({n+5} : Bag) 2 4 0 ∅ := by
  have hp : Path (ring6 5 2 1 2 2 1) ((ring6 (n+1) 2 2 2 2 3).rotate 2) [] [] ([n+5,3,3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 2 1 2 2 1)) (m:=(ring6 (n+1) 2 2 2 2 3).rotate 2) (I:=[n+5,3,3]) (J:=[4, 4, 4, 4]) (false,32) n (ring6 5 2 1 2 2 1) [161, 4100, 4098, 1, 4195, 4100, 97]
      (replacement [32, 37, 38, 36, 0, 33] [111, 114, 115, 110, 99, 100]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3,3]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=2) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay68x1y0 (n : ℕ) : Way (ring6 (n+7) 2 2 2 2 3) (ring6 (n+1) 2 2 2 2 3) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 2 3) ((ring6 (n+1) 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 2 3)) (m:=(ring6 (n+1) 2 2 2 2 3).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 2 2 3) [4192, 4098, 97, 4096, 97, 99, 0, 5, 2, 4096, 4193, 4193]
      (replacement [0, 41, 42, 42, 43, 43] [123, 126, 127, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay68x1y1 (n : ℕ) : Way (ring6 (n+7) 2 2 2 2 3) (ring6 (n+1) 2 2 2 2 3) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 2 3) ((ring6 (n+1) 2 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 2 3)) (m:=(ring6 (n+1) 2 2 2 2 3).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 2 2 3) [5216, 5122, 97, 5120, 97, 99, 97, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5124, 1, 99, 97, 5122, 1, 99, 5120, 99, 5122, 97, 5216, 5122, 99, 97]
      (replacement [0, 56, 60, 58, 61, 59] [168, 180, 181, 183, 184, 178]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk68 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (atom68x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+5) 2 1 2 2 1)) (fun n => pay21x0y0 (n+4)) (fun n => pay21x0y1 (n+4)) c d)) (atom68x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+1) 2 2 2 2 3)) pay68x1y0 pay68x1y1 a b))
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 3+6*c+(6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom69x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+5) 1 2 2 1 2) [] [] ({n+6} : Bag) 1 1 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+5) 1 2 2 1 2).rotate 0) [] [] ([3,n+6] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+5) 1 2 2 1 2).rotate 0) (I:=[3,n+6]) (J:=[4]) (false,34) n (ring6 1 3 2 2 2 2) [101, 4100, 193]
      (replacement [34, 1, 2, 3, 4, 33] [103, 1, 2, 3, 99, 102]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+6]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom69x1 (n : ℕ) : Way (ring6 5 1 2 2 1 2) (ring6 (n+1) 3 2 2 2 2) [] [] ({n+5} : Bag) 2 4 0 ∅ := by
  have hp : Path (ring6 5 1 2 2 1 2) ((ring6 (n+1) 3 2 2 2 2).rotate 4) [] [] ([n+5,3,3] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 1 2 2 1 2)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 4) (I:=[n+5,3,3]) (J:=[4, 4, 4, 4]) (false,32) n (ring6 5 1 2 2 1 2) [163, 4096, 4100, 4, 4192, 4098, 101]
      (replacement [32, 33, 0, 36, 38, 37] [99, 100, 108, 114, 115, 112]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3,3]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=2) (x:=n+5)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay69x1y0 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 2) (ring6 (n+1) 3 2 2 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 2) ((ring6 (n+1) 3 2 2 2 2).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 2 2 2 2)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 3 2 2 2 2) [4197, 4102, 103, 4102, 103, 99, 5, 4, 3, 4096, 4192, 4192]
      (replacement [0, 43, 43, 42, 42, 41] [129, 130, 131, 127, 128, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay69x1y1 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 2) (ring6 (n+1) 3 2 2 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 2) ((ring6 (n+1) 3 2 2 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 2 2 2 2)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 3 2 2 2 2) [5221, 5126, 103, 5126, 103, 99, 101, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5122, 6, 97, 99, 5122, 4, 99, 5122, 97, 5120, 99, 5219, 5124, 99, 99]
      (replacement [0, 59, 61, 58, 60, 56] [177, 183, 184, 180, 181, 169]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk69 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (atom69x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+5) 1 2 2 1 2)) (fun n => pay20x0y0 (n+4)) (fun n => pay20x0y1 (n+4)) c d)) (atom69x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+1) 3 2 2 2 2)) pay69x1y0 pay69x1y1 a b))
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 3+6*c+(6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom70x1 (n : ℕ) : Way (ring6 6 1 2 2 2 2) (ring6 (n+1) 2 2 2 2 3) [] [] ({n+5} : Bag) 4 6 0 ∅ := by
  have hp : Path (ring6 6 1 2 2 2 2) ((ring6 (n+1) 2 2 2 2 3).rotate 2) [] [] ([3,n+5,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 1 2 2 2 2)) (m:=(ring6 (n+1) 2 2 2 2 3).rotate 2) (I:=[3,n+5,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,35) n (ring6 6 1 2 2 2 2) [4096, 97, 4096, 165, 97, 4098, 4100, 4, 4193, 4100, 97]
      (replacement [35, 41, 42, 40, 0, 37] [123, 126, 127, 122, 111, 112]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+5,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=3) (x:=n+5)) rfl
theorem walk70 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (atom19x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+6) 1 2 2 2 2)) (fun n => pay0x0y0 (n+5)) (fun n => pay0x0y1 (n+5)) c d)) (atom70x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+1) 2 2 2 2 3)) pay68x1y0 pay68x1y1 a b))
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom71x1 (n : ℕ) : Way (ring6 6 2 2 2 2 1) (ring6 (n+1) 3 2 2 2 2) [] [] ({n+5} : Bag) 4 6 0 ∅ := by
  have hp : Path (ring6 6 2 2 2 2 1) ((ring6 (n+1) 3 2 2 2 2).rotate 4) [] [] ([3,n+5,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 2 2 2 2 1)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 4) (I:=[3,n+5,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,35) n (ring6 6 2 2 2 2 1) [4100, 101, 4100, 161, 99, 4098, 4098, 1, 4194, 4098, 101]
      (replacement [35, 37, 0, 40, 42, 41] [111, 112, 120, 126, 127, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,n+5,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=1) (b:=3) (x:=n+5)) rfl
theorem walk71 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (atom18x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+6) 2 2 2 2 1)) (fun n => pay1x0y0 (n+5)) (fun n => pay1x0y1 (n+5)) c d)) (atom71x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+1) 3 2 2 2 2)) pay69x1y0 pay69x1y1 a b))
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom72x1 (n : ℕ) : Way (ring6 5 1 2 2 2 2) (ring6 (n+2) 1 2 2 2 3) [] [] ({n+5} : Bag) 4 4 1 ∅ := by
  have hp : Path (ring6 5 1 2 2 2 2) ((ring6 (n+2) 1 2 2 2 3).rotate 2) [] [] ([n+5,3,3,3,3] : List ℕ) ([5, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 1 2 2 2 2)) (m:=(ring6 (n+2) 1 2 2 2 3).rotate 2) (I:=[n+5,3,3,3,3]) (J:=[5, 4, 4, 4, 4]) (false,33) n (ring6 5 1 2 2 2 2) [5120, 161, 4096, 97, 4096, 101, 4100, 97, 4096, 101]
      (replacement [33, 38, 41, 40, 0, 32] [114, 123, 124, 121, 96, 99]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3,3,3,3]) (V:=[5, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=4) (x:=n+5)) (reorder (u:=[5, 4, 4, 4, 4]) (v:=[4, 4, 4, 4, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay72x1y0 (n : ℕ) : Way (ring6 (n+7) 1 2 2 2 3) (ring6 (n+1) 1 2 2 2 3) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 2 3) ((ring6 (n+1) 1 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 2 3)) (m:=(ring6 (n+1) 1 2 2 2 3).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 1 2 2 2 3) [4096, 97, 4096, 97, 99, 4096, 4, 97, 4096, 2, 4193, 4193]
      (replacement [0, 40, 42, 42, 43, 43] [123, 126, 127, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay72x1y1 (n : ℕ) : Way (ring6 (n+7) 1 2 2 2 3) (ring6 (n+1) 1 2 2 2 3) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 1 2 2 2 3) ((ring6 (n+1) 1 2 2 2 3).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 1 2 2 2 3)) (m:=(ring6 (n+1) 1 2 2 2 3).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 1 2 2 2 3) [5120, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1, 99, 5216, 5122, 99, 97]
      (replacement [0, 55, 60, 58, 61, 59] [165, 180, 181, 183, 184, 178]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom72x2 : Way (ring6 2 1 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] 0 1 0 1 ∅ := by
  have hp : Path (ring6 2 1 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3] : List ℕ) ([5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 2 1 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3] [5] []
      (replacement [2, 3, 4, 5, 33, 32] [2, 3, 4, 99, 100, 97]) [5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk72 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom8x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+5) 1 2 2 2 2)) (fun n => pay0x0y0 (n+4)) (fun n => pay0x0y1 (n+4)) c d)) (atom72x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+2) 1 2 2 2 3)) (fun n => pay72x1y0 (n+1)) (fun n => pay72x1y1 (n+1)) a b)) atom72x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom73x1 (n : ℕ) : Way (ring6 5 2 2 2 2 1) (ring6 (n+2) 3 2 2 2 1) [] [] ({n+5} : Bag) 4 4 1 ∅ := by
  have hp : Path (ring6 5 2 2 2 2 1) ((ring6 (n+2) 3 2 2 2 1).rotate 4) [] [] ([n+5,3,3,3,3] : List ℕ) ([5, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 2 2 2 2 1)) (m:=(ring6 (n+2) 3 2 2 2 1).rotate 4) (I:=[n+5,3,3,3,3]) (J:=[5, 4, 4, 4, 4]) (false,33) n (ring6 5 2 2 2 2 1) [5124, 165, 4100, 101, 4100, 97, 4096, 101, 4100, 97]
      (replacement [33, 32, 0, 40, 41, 38] [100, 97, 120, 123, 124, 115]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+5,3,3,3,3]) (V:=[5, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=4) (x:=n+5)) (reorder (u:=[5, 4, 4, 4, 4]) (v:=[4, 4, 4, 4, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay73x1y0 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 1) (ring6 (n+1) 3 2 2 2 1) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 1) ((ring6 (n+1) 3 2 2 2 1).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 2 2 2 1)) (m:=(ring6 (n+1) 3 2 2 2 1).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 3 2 2 2 1) [4100, 101, 4100, 101, 97, 4100, 1, 97, 4098, 1, 4192, 4192]
      (replacement [0, 43, 43, 42, 42, 40] [129, 130, 131, 127, 128, 123]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay73x1y1 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 1) (ring6 (n+1) 3 2 2 2 1) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 1) ((ring6 (n+1) 3 2 2 2 1).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 2 2 2 1)) (m:=(ring6 (n+1) 3 2 2 2 1).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 3 2 2 2 1) [5124, 101, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5124, 103, 5126, 6, 97, 99, 5120, 101, 5124, 99, 99, 5122, 4, 99, 5219, 5124, 99, 99]
      (replacement [0, 59, 61, 58, 60, 55] [177, 183, 184, 180, 181, 166]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom73x2 : Way (ring6 2 3 2 2 2 1) (ring6 1 3 2 2 2 2) [] [] 0 1 0 1 ∅ := by
  have hp : Path (ring6 2 3 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([3] : List ℕ) ([5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 2 3 2 2 2 1) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [3] [5] []
      (replacement [4, 32, 33, 1, 2, 3] [96, 99, 100, 1, 2, 3]) [5124, 97] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk73 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom9x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+5) 2 2 2 2 1)) (fun n => pay1x0y0 (n+4)) (fun n => pay1x0y1 (n+4)) c d)) (atom73x1 (6*(a+b)))) (charge (l:=fun n => (ring6 (n+2) 3 2 2 2 1)) (fun n => pay73x1y0 (n+1)) (fun n => pay73x1y1 (n+1)) a b)) atom73x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom74x1 (n : ℕ) : Way (ring6 5 1 2 2 2 2) (ring6 (n+3) 2 1 3 2 2) [] [] ({n+6} : Bag) 3 5 0 ∅ := by
  have hp : Path (ring6 5 1 2 2 2 2) ((ring6 (n+3) 2 1 3 2 2).rotate 2) [] [] ([n+6,3,3,3] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 1 2 2 2 2)) (m:=(ring6 (n+3) 2 1 3 2 2).rotate 2) (I:=[n+6,3,3,3]) (J:=[4, 4, 4, 4, 4]) (false,33) n (ring6 5 1 2 2 2 2) [4096, 193, 4096, 97, 4096, 101, 4100, 97, 4096]
      (replacement [33, 38, 39, 40, 0, 32] [114, 117, 120, 121, 96, 99]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3]) (V:=[4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=3) (x:=n+6)) rfl
theorem walk74 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom8x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 1 2 2 2 2)) (fun n => pay0x0y0 (n+4)) (fun n => pay0x0y1 (n+4)) a b)) (atom74x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+3) 2 1 3 2 2)) (fun n => pay66x1y0 (n+2)) (fun n => pay66x1y1 (n+2)) c d)) atom66x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 3+6*c+(6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom75x1 (n : ℕ) : Way (ring6 5 2 2 2 2 1) (ring6 (n+3) 2 2 3 1 2) [] [] ({n+6} : Bag) 3 5 0 ∅ := by
  have hp : Path (ring6 5 2 2 2 2 1) ((ring6 (n+3) 2 2 3 1 2).rotate 2) [] [] ([n+6,3,3,3] : List ℕ) ([4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 2 2 2 2 1)) (m:=(ring6 (n+3) 2 2 3 1 2).rotate 2) (I:=[n+6,3,3,3]) (J:=[4, 4, 4, 4, 4]) (false,33) n (ring6 5 2 2 2 2 1) [4100, 197, 4100, 101, 4100, 97, 4096, 101, 4100]
      (replacement [33, 32, 0, 40, 39, 38] [100, 97, 120, 121, 118, 115]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3]) (V:=[4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=3) (x:=n+6)) rfl
theorem walk75 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom9x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 2 2 2 2 1)) (fun n => pay1x0y0 (n+4)) (fun n => pay1x0y1 (n+4)) a b)) (atom75x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+3) 2 2 3 1 2)) (fun n => pay67x1y0 (n+2)) (fun n => pay67x1y1 (n+2)) c d)) atom67x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 3+6*c+(6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom76x1 (n : ℕ) : Way (ring6 6 1 2 2 2 2) (ring2 (n+5) 1) [] [] ({n+6} : Bag) 3 4 0 ∅ := by
  have hp : Path (ring6 6 1 2 2 2 2) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,3,n+6] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 1 2 2 2 2)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,3,n+6]) (J:=[4, 4, 4, 4]) (false,41) n (ring6 6 1 2 2 2 2) [4096, 97, 4096, 101, 97, 4100, 1, 0, 4096, 193]
      (replacement [41, 40] [124, 123]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+6]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom76x2 : Way (ring2 5 1) (ring6 1 2 2 2 2 3) [] [] 0 2 3 0 ∅ := by
  have hp : Path (ring2 5 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 5 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3] [4, 4, 4] []
      (replacement [0, 32, 33, 33, 34, 34] [96, 99, 100, 102, 103, 104]) [4096, 4193, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk76 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom19x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+6) 1 2 2 2 2)) (fun n => pay0x0y0 (n+5)) (fun n => pay0x0y1 (n+5)) c d)) (atom76x1 (6*(a+b)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) a b)) atom76x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom77x1 (n : ℕ) : Way (ring6 6 2 2 2 2 1) (ring2 (n+5) 1) [] [] ({n+6} : Bag) 3 4 0 ∅ := by
  have hp : Path (ring6 6 2 2 2 2 1) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,3,n+6] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 2 2 2 2 1)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,3,n+6]) (J:=[4, 4, 4, 4]) (false,41) n (ring6 6 2 2 2 2 1) [4100, 101, 4100, 97, 99, 4096, 4, 1, 4096, 193]
      (replacement [41, 40] [124, 123]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,n+6]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=3) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom77x2 : Way (ring2 5 1) (ring6 1 3 2 2 2 2) [] [] 0 2 3 0 ∅ := by
  have hp : Path (ring2 5 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 5 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3] [4, 4, 4] []
      (replacement [0, 34, 34, 33, 33, 32] [102, 103, 104, 100, 101, 97]) [4096, 4192, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk77 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom18x0 (6*(c+d))) (charge (l:=fun n => (ring6 (n+6) 2 2 2 2 1)) (fun n => pay1x0y0 (n+5)) (fun n => pay1x0y1 (n+5)) c d)) (atom77x1 (6*(a+b)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) a b)) atom77x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom78x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring4 (n+4) 2 1 2) [] [] ({n+6} : Bag) 2 1 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring4 (n+4) 2 1 2).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring4 (n+4) 2 1 2).rotate 0) (I:=[3,3,n+6]) (J:=[5, 4]) (false,36) n (ring6 1 2 2 2 2 3) [101, 5120, 101, 4100, 195, 0]
      (replacement [36, 35, 34, 33] [111, 106, 103, 108]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) (reorder (u:=[5, 4]) (v:=[4, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay78x0y0 (n : ℕ) : Way (ring4 (n+7) 2 1 2) (ring4 (n+1) 2 1 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 2 1 2) ((ring4 (n+1) 2 1 2).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 1 2)) (m:=(ring4 (n+1) 2 1 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 2 1 2) [97, 4096, 2, 4192, 4098, 99, 4192, 4098, 99, 97, 4098, 1]
      (replacement [0, 42, 41, 39] [126, 129, 124, 118]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay78x0y1 (n : ℕ) : Way (ring4 (n+7) 2 1 2) (ring4 (n+1) 2 1 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 2 1 2) ((ring4 (n+1) 2 1 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 1 2)) (m:=(ring4 (n+1) 2 1 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 2 1 2) [97, 5120, 2, 5216, 5216, 5217, 97, 5216, 5122, 97, 5120, 101, 97, 97, 5128, 97, 103, 5128, 97, 5120, 97, 5120, 101, 97, 97, 5124, 1, 7, 99, 0]
      (replacement [0, 36, 60, 53] [108, 180, 183, 160]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom78x1 (n : ℕ) : Way (ring4 4 2 1 2) (ring2 (n+5) 1) [] [] ({n+6} : Bag) 2 1 1 ∅ := by
  have hp : Path (ring4 4 2 1 2) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([4, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 4 2 1 2)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,n+6]) (J:=[4, 5]) (false,37) n (ring4 4 2 1 2) [97, 4098, 1, 5216, 2, 193]
      (replacement [37, 35] [112, 111]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[4, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom78x2 : Way (ring2 5 1) (ring6 1 2 2 2 2 3) [] [] 0 2 3 0 ∅ := by
  have hp : Path (ring2 5 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 5 1) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3,3] [4, 4, 4] []
      (replacement [33, 32, 0, 33, 34, 34] [101, 97, 99, 102, 103, 104]) [4096, 4192, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk78 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (3+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (3+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom78x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+4) 2 1 2)) (fun n => pay78x0y0 (n+3)) (fun n => pay78x0y1 (n+3)) a b)) (atom78x1 (6*(c+d)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) c d)) atom78x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom79x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring4 (n+4) 2 1 2) [] [] ({n+6} : Bag) 2 1 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring4 (n+4) 2 1 2).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring4 (n+4) 2 1 2).rotate 0) (I:=[3,3,n+6]) (J:=[5, 4]) (false,36) n (ring6 1 3 2 2 2 2) [101, 5124, 97, 4096, 195, 3]
      (replacement [36, 33, 34, 35] [109, 102, 105, 111]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) (reorder (u:=[5, 4]) (v:=[4, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom79x1 (n : ℕ) : Way (ring4 4 2 1 2) (ring2 (n+5) 1) [] [] ({n+6} : Bag) 2 1 1 ∅ := by
  have hp : Path (ring4 4 2 1 2) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([4, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 4 2 1 2)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,n+6]) (J:=[4, 5]) (false,37) n (ring4 4 2 1 2) [97, 4096, 2, 5217, 1, 193]
      (replacement [37, 35] [112, 111]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[4, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom79x2 : Way (ring2 5 1) (ring6 1 3 2 2 2 2) [] [] 0 2 3 0 ∅ := by
  have hp : Path (ring2 5 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring2 5 1) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3,3] [4, 4, 4] []
      (replacement [33, 34, 34, 33, 0, 32] [102, 103, 104, 101, 96, 99]) [4096, 4193, 4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk79 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (3+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (3+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom79x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+4) 2 1 2)) (fun n => pay78x0y0 (n+3)) (fun n => pay78x0y1 (n+3)) a b)) (atom79x1 (6*(c+d)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) c d)) atom79x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom80x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+6) 1 2 1 2 1) [] [] ({n+7} : Bag) 2 1 0 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+6) 1 2 1 2 1).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+6) 1 2 1 2 1).rotate 0) (I:=[3,3,n+7]) (J:=[4]) (false,35) n (ring6 1 2 2 2 2 3) [101, 4096, 101, 225]
      (replacement [35, 3, 4, 5, 34, 33] [106, 3, 4, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom80x1 (n : ℕ) : Way (ring6 6 1 2 1 2 1) (ring2 (n+5) 1) [] [] ({n+7} : Bag) 2 4 0 ∅ := by
  have hp : Path (ring6 6 1 2 1 2 1) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 1 2 1 2 1)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,n+7]) (J:=[4, 4, 4, 4]) (false,39) n (ring6 6 1 2 1 2 1) [4100, 4, 2, 4096, 4193, 97, 4096, 225, 0]
      (replacement [39, 38] [120, 117]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
theorem walk80 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (4+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom80x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 1 2 1)) (fun n => pay32x0y0 (n+5)) (fun n => pay32x0y1 (n+5)) a b)) (atom80x1 (6*(c+d)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) c d)) atom78x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom81x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+6) 1 2 1 2 1) [] [] ({n+7} : Bag) 2 1 0 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+6) 1 2 1 2 1).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+6) 1 2 1 2 1).rotate 0) (I:=[3,3,n+7]) (J:=[4]) (false,35) n (ring6 1 3 2 2 2 2) [101, 4100, 97, 227]
      (replacement [35, 33, 34, 1, 2, 3] [106, 102, 103, 1, 2, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom81x1 (n : ℕ) : Way (ring6 6 1 2 1 2 1) (ring2 (n+5) 1) [] [] ({n+7} : Bag) 2 4 0 ∅ := by
  have hp : Path (ring6 6 1 2 1 2 1) ((ring2 (n+5) 1).rotate 0) [] [] ([3,3,n+7] : List ℕ) ([4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 1 2 1 2 1)) (m:=(ring2 (n+5) 1).rotate 0) (I:=[3,3,n+7]) (J:=[4, 4, 4, 4]) (false,39) n (ring6 6 1 2 1 2 1) [4096, 1, 3, 4096, 4192, 99, 4098, 227, 1]
      (replacement [39, 38] [118, 120]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+7]) (V:=[4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+7)) rfl
theorem walk81 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (4+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom81x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 1 2 1)) (fun n => pay32x0y0 (n+5)) (fun n => pay32x0y1 (n+5)) a b)) (atom81x1 (6*(c+d)))) (charge (l:=fun n => (ring2 (n+5) 1)) (fun n => pay62x0y0 (n+4)) (fun n => pay62x0y1 (n+4)) c d)) atom79x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    rw [show 4+6*c+(6*d)+3=(6*(c+d)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom82x1 (n : ℕ) : Way (ring6 6 1 2 2 2 2) (ring4 (n+2) 2 2 3) [] [] ({n+6} : Bag) 6 5 2 ∅ := by
  have hp : Path (ring6 6 1 2 2 2 2) ((ring4 (n+2) 2 2 3).rotate 2) [] [] ([n+6,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 1 2 2 2 2)) (m:=(ring4 (n+2) 2 2 3).rotate 2) (I:=[n+6,3,3,3,3,3,3]) (J:=[5, 5, 4, 4, 4, 4, 4]) (false,33) n (ring6 6 1 2 2 2 2) [5120, 193, 5120, 97, 4096, 101, 4196, 4098, 103, 97, 4096, 6, 101, 4100, 1]
      (replacement [33, 45, 0, 32] [135, 138, 96, 99]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3,3,3,3]) (V:=[5, 5, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=6) (x:=n+6)) (reorder (u:=[5, 5, 4, 4, 4, 4, 4]) (v:=[4, 4, 4, 4, 4, 5, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay82x1y0 (n : ℕ) : Way (ring4 (n+7) 2 2 3) (ring4 (n+1) 2 2 3) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 3) ((ring4 (n+1) 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 2 3)) (m:=(ring4 (n+1) 2 2 3).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 2 2 3) [4192, 4098, 97, 99, 4096, 97, 4096, 99, 0, 2, 4096, 4193]
      (replacement [0, 42, 43, 43] [126, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay82x1y1 (n : ℕ) : Way (ring4 (n+7) 2 2 3) (ring4 (n+1) 2 2 3) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 3) ((ring4 (n+1) 2 2 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 2 2 3)) (m:=(ring4 (n+1) 2 2 3).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 2 2 3) [5216, 5122, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99, 5122, 97, 5120, 99]
      (replacement [0, 58, 61, 60] [174, 183, 184, 181]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom82x2 : Way (ring4 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] 0 1 1 0 ∅ := by
  have hp : Path (ring4 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [3] [4] []
      (replacement [0, 1, 2, 3, 32, 32] [0, 1, 2, 96, 97, 98]) [4195] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk82 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (4+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (4+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom19x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 1 2 2 2 2)) (fun n => pay0x0y0 (n+5)) (fun n => pay0x0y1 (n+5)) a b)) (atom82x1 (6*(c+d)))) (charge (l:=fun n => (ring4 (n+2) 2 2 3)) (fun n => pay82x1y0 (n+1)) (fun n => pay82x1y1 (n+1)) c d)) atom82x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom83x1 (n : ℕ) : Way (ring6 6 2 2 2 2 1) (ring4 (n+2) 3 2 2) [] [] ({n+6} : Bag) 6 5 2 ∅ := by
  have hp : Path (ring6 6 2 2 2 2 1) ((ring4 (n+2) 3 2 2).rotate 2) [] [] ([n+6,3,3,3,3,3,3] : List ℕ) ([5, 5, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 6 2 2 2 2 1)) (m:=(ring4 (n+2) 3 2 2).rotate 2) (I:=[n+6,3,3,3,3,3,3]) (J:=[5, 5, 4, 4, 4, 4, 4]) (false,33) n (ring6 6 2 2 2 2 1) [5124, 197, 5124, 101, 4100, 97, 4193, 4102, 97, 101, 4102, 1, 101, 4096, 4]
      (replacement [33, 32, 0, 45] [100, 97, 138, 136]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3,3,3,3]) (V:=[5, 5, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=6) (x:=n+6)) (reorder (u:=[5, 5, 4, 4, 4, 4, 4]) (v:=[4, 4, 4, 4, 4, 5, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay83x1y0 (n : ℕ) : Way (ring4 (n+7) 3 2 2) (ring4 (n+1) 3 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 3 2 2) ((ring4 (n+1) 3 2 2).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 3 2 2)) (m:=(ring4 (n+1) 3 2 2).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 3 2 2) [4195, 4100, 101, 97, 4100, 101, 4100, 99, 3, 3, 4096, 4192]
      (replacement [0, 43, 43, 42] [129, 130, 131, 127]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay83x1y1 (n : ℕ) : Way (ring4 (n+7) 3 2 2) (ring4 (n+1) 3 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 3 2 2) ((ring4 (n+1) 3 2 2).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring4 (n+7) 3 2 2)) (m:=(ring4 (n+1) 3 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 3 2 2) [5219, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5120, 103, 97, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5124, 6, 4, 99, 5120, 99, 5122, 97]
      (replacement [0, 60, 61, 58] [180, 183, 184, 175]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom83x2 : Way (ring4 2 3 2 2) (ring6 1 3 2 2 2 2) [] [] 0 1 1 0 ∅ := by
  have hp : Path (ring4 2 3 2 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 2 3 2 2) ((ring6 1 3 2 2 2 2).rotate 0) [] [] [3] [4] []
      (replacement [0, 32, 32, 1, 2, 3] [96, 97, 98, 1, 2, 3]) [4192] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk83 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (4+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (4+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom18x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 2 2 2 2 1)) (fun n => pay1x0y0 (n+5)) (fun n => pay1x0y1 (n+5)) a b)) (atom83x1 (6*(c+d)))) (charge (l:=fun n => (ring4 (n+2) 3 2 2)) (fun n => pay83x1y0 (n+1)) (fun n => pay83x1y1 (n+1)) c d)) atom83x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom84x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+5) 2 2 1 2 1) [] [] ({n+6} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+5) 2 2 1 2 1).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+5) 2 2 1 2 1).rotate 0) (I:=[3,3,n+6]) (J:=[5]) (false,35) n (ring6 1 2 2 2 2 3) [101, 5120, 97, 195]
      (replacement [35, 33, 34, 3, 4, 5] [106, 102, 103, 3, 4, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom84x1 (n : ℕ) : Way (ring6 5 2 2 1 2 1) (ring6 (n+2) 3 1 2 2 2) [] [] ({n+6} : Bag) 6 4 3 ∅ := by
  have hp : Path (ring6 5 2 2 1 2 1) ((ring6 (n+2) 3 1 2 2 2).rotate 4) [] [] ([n+6,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 5, 4, 4, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 2 2 1 2 1)) (m:=(ring6 (n+2) 3 1 2 2 2).rotate 4) (I:=[n+6,3,3,3,3,3,3]) (J:=[4, 4, 5, 5, 4, 4, 5]) (false,34) n (ring6 5 2 2 1 2 1) [4098, 1, 193, 4096, 5122, 5218, 4193, 97, 4096, 97, 101, 5126, 1, 101]
      (replacement [34, 37, 38, 43, 45, 36] [111, 114, 129, 135, 136, 109]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3,3,3,3]) (V:=[4, 4, 5, 5, 4, 4, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=6) (x:=n+6)) (reorder (u:=[4, 4, 5, 5, 4, 4, 5]) (v:=[4, 4, 4, 4, 5, 5, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay84x1y0 (n : ℕ) : Way (ring6 (n+7) 3 1 2 2 2) (ring6 (n+1) 3 1 2 2 2) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 3 1 2 2 2) ((ring6 (n+1) 3 1 2 2 2).rotate 0) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 1 2 2 2)) (m:=(ring6 (n+1) 3 1 2 2 2).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 3 1 2 2 2) [97, 4096, 101, 4100, 99, 3, 3, 4096, 4193, 4192, 101, 4100]
      (replacement [0, 43, 42, 41, 41, 40] [129, 130, 127, 124, 125, 122]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay84x1y1 (n : ℕ) : Way (ring6 (n+7) 3 1 2 2 2) (ring6 (n+1) 3 1 2 2 2) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 3 1 2 2 2) ((ring6 (n+1) 3 1 2 2 2).rotate 4) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 3 1 2 2 2)) (m:=(ring6 (n+1) 3 1 2 2 2).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 3 1 2 2 2) [97, 5120, 101, 5124, 99, 99, 5122, 4, 99, 5219, 5124, 99, 99, 5122, 101, 5124, 101, 97, 5221, 5126, 103, 5126, 101, 101, 101, 5124, 103, 5126, 6, 97]
      (replacement [0, 53, 56, 59, 61, 57] [159, 168, 180, 183, 184, 172]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom84x2 : Way (ring6 2 3 1 2 2 2) (ring6 1 2 2 2 2 3) [] [] 0 0 0 0 ∅ := by
  have hp : Path (ring6 2 3 1 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] ([] : List ℕ) ([] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 2 3 1 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] [] [] [] []
      (replacement [2, 3, 4, 5, 0, 1] [2, 3, 4, 5, 0, 1]) [] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[]) (V:=[]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk84 (a b c d : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] [] ((X (2+6*a) (1+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (1+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom84x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 2 2 1 2 1)) (fun n => pay11x0y0 (n+4)) (fun n => pay11x0y1 (n+4)) a b)) (atom84x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+2) 3 1 2 2 2)) (fun n => pay84x1y0 (n+1)) (fun n => pay84x1y1 (n+1)) c d)) atom84x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(1+6*b)+3=(6*(a+b)+6) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom85x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+5) 1 2 1 2 2) [] [] ({n+6} : Bag) 2 0 1 ∅ := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+5) 1 2 1 2 2).rotate 0) [] [] ([3,3,n+6] : List ℕ) ([5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+5) 1 2 1 2 2).rotate 0) (I:=[3,3,n+6]) (J:=[5]) (false,35) n (ring6 1 3 2 2 2 2) [101, 5124, 101, 193]
      (replacement [35, 1, 2, 3, 34, 33] [106, 1, 2, 102, 103, 105]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,n+6]) (V:=[5]) (hp.turn (List.rotate_perm ..)) (mid (a:=2) (b:=0) (x:=n+6)) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom85x1 (n : ℕ) : Way (ring6 5 1 2 1 2 2) (ring6 (n+2) 2 2 2 1 3) [] [] ({n+6} : Bag) 6 4 3 ∅ := by
  have hp : Path (ring6 5 1 2 1 2 2) ((ring6 (n+2) 2 2 2 1 3).rotate 2) [] [] ([n+6,3,3,3,3,3,3] : List ℕ) ([4, 4, 5, 5, 4, 4, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 5 1 2 1 2 2)) (m:=(ring6 (n+2) 2 2 2 1 3).rotate 2) (I:=[n+6,3,3,3,3,3,3]) (J:=[4, 4, 5, 5, 4, 4, 5]) (false,34) n (ring6 5 1 2 1 2 2) [4098, 4, 193, 4098, 5122, 5219, 4192, 103, 4102, 103, 97, 5120, 6, 101]
      (replacement [34, 36, 45, 43, 38, 37] [108, 135, 136, 130, 116, 113]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[n+6,3,3,3,3,3,3]) (V:=[4, 4, 5, 5, 4, 4, 5]) (hp.turn (List.rotate_perm ..)) (mid (a:=0) (b:=6) (x:=n+6)) (reorder (u:=[4, 4, 5, 5, 4, 4, 5]) (v:=[4, 4, 4, 4, 5, 5, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay85x1y0 (n : ℕ) : Way (ring6 (n+7) 2 2 2 1 3) (ring6 (n+1) 2 2 2 1 3) [] [] 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 1 3) ((ring6 (n+1) 2 2 2 1 3).rotate 4) [] [] ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 1 3)) (m:=(ring6 (n+1) 2 2 2 1 3).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 2 1 3) [99, 4100, 97, 4096, 99, 0, 2, 4096, 4192, 4193, 97, 4096]
      (replacement [0, 40, 41, 41, 42, 43] [120, 123, 124, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay85x1y1 (n : ℕ) : Way (ring6 (n+7) 2 2 2 1 3) (ring6 (n+1) 2 2 2 1 3) [] [] 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 2 1 3) ((ring6 (n+1) 2 2 2 1 3).rotate 2) [] [] ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=[]) (b:=[]) (l:=(ring6 (n+7) 2 2 2 1 3)) (m:=(ring6 (n+1) 2 2 2 1 3).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 2 1 3) [99, 5124, 97, 5120, 99, 97, 5122, 1, 99, 5216, 5122, 99, 97, 5122, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99]
      (replacement [0, 57, 61, 59, 56, 53] [171, 183, 184, 180, 169, 160]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom85x2 : Way (ring6 2 2 2 2 1 3) (ring6 1 3 2 2 2 2) [] [] 0 0 0 0 ∅ := by
  have hp : Path (ring6 2 2 2 2 1 3) ((ring6 1 3 2 2 2 2).rotate 2) [] [] ([] : List ℕ) ([] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 2 2 2 2 1 3) ((ring6 1 3 2 2 2 2).rotate 2) [] [] [] [] []
      (replacement [4, 5, 0, 1, 2, 3] [4, 5, 0, 1, 2, 3]) [] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[]) (V:=[]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk85 (a b c d : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 3 2 2 2 2) [] [] ((X (2+6*a) (1+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (1+6*b))+(Y (2+6*c) (1+6*d))) ∅ := by
  apply recast (attach (attach (attach (attach (atom85x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+5) 1 2 1 2 2)) (fun n => pay10x0y0 (n+4)) (fun n => pay10x0y1 (n+4)) a b)) (atom85x1 (6*(c+d)))) (charge (l:=fun n => (ring6 (n+2) 2 2 2 1 3)) (fun n => pay85x1y0 (n+1)) (fun n => pay85x1y1 (n+1)) c d)) atom85x2)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(1+6*b)+3=(6*(a+b)+6) by omega]
    rw [show 2+6*c+(1+6*d)+3=(6*(c+d)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom86x0 : Way (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 ({5} : Bag) 3 1 2 (mark 5) := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 2) [] all8 ([5,3,3,3] : List ℕ) ([5, 5, 4] : List ℕ) (mark 5) := by
    have h := @frozen_sound (ring6 1 2 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 2) [] all8 [5,3,3,3] [5, 5, 4] [(5,4),(5,5)]
      (replacement [34, 35, 38, 37, 32, 33] [105, 114, 115, 112, 99, 102]) [165, 5120, 97, 5120, 97, 4096, 101] (by decide)
    exact h
  exact summit (U:=[5,3,3,3]) (V:=[5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4]) (v:=[4, 5, 5]) (by decide))
theorem walk86 : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (X 1 1) (Y 1 1) (mark 5) := by
  apply recast atom86x0
  · rfl
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom87x0 : Way (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 ({5} : Bag) 3 1 2 (mark 5) := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 ([5,3,3,3] : List ℕ) ([5, 5, 4] : List ℕ) (mark 5) := by
    have h := @frozen_sound (ring6 1 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 4) [] all8 [5,3,3,3] [5, 5, 4] [(5,4),(5,5)]
      (replacement [37, 35, 36, 33, 32, 38] [112, 108, 109, 100, 114, 115]) [165, 5124, 101, 5124, 97, 99, 4100] (by decide)
    exact h
  exact summit (U:=[5,3,3,3]) (V:=[5, 5, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 5, 4]) (v:=[4, 5, 5]) (by decide))
theorem walk87 : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (X 1 1) (Y 1 1) (mark 5) := by
  apply recast atom87x0
  · rfl
  · unfold Y
    apply sameY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom88x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+2) 2 2 3 1 2) [] all8 (({n+5} : Bag)+{5}) 4 3 2 (mark 5) := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+2) 2 2 3 1 2).rotate 2) [] all8 ([5,n+5,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 34 (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+2) 2 2 3 1 2).rotate 2) (I:=[5,n+5,3,3,3,3]) (J:=[4, 4, 4, 5, 5]) n (ring6 1 2 2 2 2 3) [165, 4096, 161, 4096, 97, 4096, 101, 5124, 97, 5120, 101]
      (replacement [34, 39, 42, 41, 32, 33] [117, 126, 127, 124, 99, 102]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,n+5,3,3,3,3]) (V:=[4, 4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5]) (v:=[3, 3, 3, 3]) (x:=n+5) (A:=([5] : List ℕ)) (B:=([3, 3, 3, 3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+5} : Bag)+t) (reorder (u:=[5, 3, 3, 3, 3]) (v:=[5, 3, 3, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay88x0y0 (n : ℕ) : Way (ring6 (n+7) 2 2 3 1 2) (ring6 (n+1) 2 2 3 1 2) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 3 1 2) ((ring6 (n+1) 2 2 3 1 2).rotate 2) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 2 3 1 2)) (m:=(ring6 (n+1) 2 2 3 1 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 2 3 1 2) [99, 4096, 101, 4100, 101, 4100, 99, 3, 3, 4096, 4192, 4193]
      (replacement [0, 42, 43, 43, 42, 41] [126, 129, 130, 131, 128, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay88x0y1 (n : ℕ) : Way (ring6 (n+7) 2 2 3 1 2) (ring6 (n+1) 2 2 3 1 2) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 2 3 1 2) ((ring6 (n+1) 2 2 3 1 2).rotate 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 2 3 1 2)) (m:=(ring6 (n+1) 2 2 3 1 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 2 3 1 2) [99, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101, 97, 5120, 101, 5124, 101, 5124, 99, 99, 5120, 101]
      (replacement [0, 57, 61, 60, 58, 53] [171, 183, 184, 181, 175, 160]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom88x1 : Way (ring6 2 2 2 3 1 2) (ring6 1 2 2 2 2 3) all8 all8 0 0 0 0 ∅ := by
  have hp : Path (ring6 2 2 2 3 1 2) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 ([] : List ℕ) ([] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 2 2 2 3 1 2) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 [] [] []
      (replacement [4, 5, 0, 1, 2, 3] [4, 5, 0, 1, 2, 3]) [] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[]) (V:=[]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk88 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (2+6*a) (0+6*b))) (Y 1 1+(Y (2+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom88x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+2) 2 2 3 1 2)) (fun n => pay88x0y0 (n+1)) (fun n => pay88x0y1 (n+1)) a b)) atom88x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom89x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring4 (n+2) 2 2 3) [] all8 (({n+5} : Bag)+{5}) 3 2 2 (mark 5) := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring4 (n+2) 2 2 3).rotate 2) [] all8 ([5,3,n+5,3,3] : List ℕ) ([4, 4, 5, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 36 (a:=[]) (b:=all8) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring4 (n+2) 2 2 3).rotate 2) (I:=[5,3,n+5,3,3]) (J:=[4, 4, 5, 5]) n (ring6 1 3 2 2 2 2) [165, 4100, 101, 4100, 165, 5124, 99, 5124, 1, 99]
      (replacement [36, 39, 41, 37] [117, 123, 124, 112]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,3,n+5,3,3]) (V:=[4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5, 3]) (v:=[3, 3]) (x:=n+5) (A:=([5, 3] : List ℕ)) (B:=([3, 3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+5} : Bag)+t) (reorder (u:=[5, 3, 3, 3]) (v:=[5, 3, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay89x0y0 (n : ℕ) : Way (ring4 (n+7) 2 2 3) (ring4 (n+1) 2 2 3) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 3) ((ring4 (n+1) 2 2 3).rotate 2) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+7) 2 2 3)) (m:=(ring4 (n+1) 2 2 3).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 2 2 3) [4192, 4098, 97, 99, 4096, 97, 4096, 99, 0, 2, 4096, 4193]
      (replacement [0, 42, 43, 43] [126, 129, 130, 131]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay89x0y1 (n : ℕ) : Way (ring4 (n+7) 2 2 3) (ring4 (n+1) 2 2 3) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 2 2 3) ((ring4 (n+1) 2 2 3).rotate 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+7) 2 2 3)) (m:=(ring4 (n+1) 2 2 3).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 2 2 3) [5216, 5122, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5126, 97, 101, 5126, 97, 5120, 97, 5120, 99, 97, 97, 5122, 1, 5, 99, 5122, 97, 5120, 99]
      (replacement [0, 58, 61, 60] [174, 183, 184, 181]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom89x1 : Way (ring4 2 2 2 3) (ring6 1 2 2 2 2 3) all8 all8 0 1 1 0 ∅ := by
  have hp : Path (ring4 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 2 2 2 3) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3] [4] []
      (replacement [0, 1, 2, 3, 32, 32] [0, 1, 2, 96, 97, 98]) [4195] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk89 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (2+6*a) (0+6*b))) (Y 1 1+(Y (2+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom89x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+2) 2 2 3)) (fun n => pay89x0y0 (n+1)) (fun n => pay89x0y1 (n+1)) a b)) atom89x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(6*b)+3=(6*(a+b)+5) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom90x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+3) 3 1 3 2 1) [] all8 (({n+6} : Bag)+{5}) 4 3 2 (mark 5) := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+3) 3 1 3 2 1).rotate 4) [] all8 ([5,n+6,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 34 (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+3) 3 1 3 2 1).rotate 4) (I:=[5,n+6,3,3,3,3]) (J:=[4, 4, 4, 5, 5]) n (ring6 1 2 2 2 2 3) [165, 4096, 193, 4096, 97, 4096, 101, 5124, 97, 5120, 97]
      (replacement [34, 39, 40, 41, 42, 33] [117, 120, 123, 126, 127, 102]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,n+6,3,3,3,3]) (V:=[4, 4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5]) (v:=[3, 3, 3, 3]) (x:=n+6) (A:=([5] : List ℕ)) (B:=([3, 3, 3, 3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+6} : Bag)+t) (reorder (u:=[5, 3, 3, 3, 3]) (v:=[5, 3, 3, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay90x0y0 (n : ℕ) : Way (ring6 (n+7) 3 1 3 2 1) (ring6 (n+1) 3 1 3 2 1) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 3 1 3 2 1) ((ring6 (n+1) 3 1 3 2 1).rotate 2) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 3 1 3 2 1)) (m:=(ring6 (n+1) 3 1 3 2 1).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 3 1 3 2 1) [4100, 101, 99, 4096, 101, 4100, 99, 3, 3, 4096, 4192, 4194]
      (replacement [0, 42, 42, 43, 43, 41] [126, 127, 129, 130, 131, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay90x0y1 (n : ℕ) : Way (ring6 (n+7) 3 1 3 2 1) (ring6 (n+1) 3 1 3 2 1) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 3 1 3 2 1) ((ring6 (n+1) 3 1 3 2 1).rotate 4) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 3 1 3 2 1)) (m:=(ring6 (n+1) 3 1 3 2 1).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 3 1 3 2 1) [5124, 101, 99, 5120, 101, 5124, 99, 99, 5120, 97, 5120, 101, 99, 5120, 101, 5124, 99, 99, 5120, 97, 5120, 101, 99, 5120, 101, 5124, 99, 99, 5120, 97]
      (replacement [0, 57, 59, 60, 61, 52] [171, 177, 180, 183, 184, 157]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom90x1 : Way (ring6 3 3 1 3 2 1) (ring6 1 2 2 2 2 3) all8 all8 0 1 1 0 ∅ := by
  have hp : Path (ring6 3 3 1 3 2 1) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 3 1 3 2 1) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 [3] [4] []
      (replacement [2, 3, 33, 32, 0, 1] [2, 99, 100, 97, 0, 1]) [4100, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk90 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (3+6*a) (0+6*b))) (Y 1 1+(Y (3+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom90x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 3 1 3 2 1)) (fun n => pay90x0y0 (n+2)) (fun n => pay90x0y1 (n+2)) a b)) atom90x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom91x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring6 (n+3) 2 1 3 2 2) [] all8 (({n+6} : Bag)+{5}) 4 3 2 (mark 5) := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring6 (n+3) 2 1 3 2 2).rotate 4) [] all8 ([5,n+6,3,3,3,3] : List ℕ) ([4, 4, 4, 5, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 34 (a:=[]) (b:=all8) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring6 (n+3) 2 1 3 2 2).rotate 4) (I:=[5,n+6,3,3,3,3]) (J:=[4, 4, 4, 5, 5]) n (ring6 1 3 2 2 2 2) [165, 4100, 197, 4100, 101, 4100, 97, 5120, 101, 5124, 97]
      (replacement [34, 33, 32, 41, 42, 39] [103, 100, 123, 126, 127, 118]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,n+6,3,3,3,3]) (V:=[4, 4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5]) (v:=[3, 3, 3, 3]) (x:=n+6) (A:=([5] : List ℕ)) (B:=([3, 3, 3, 3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+6} : Bag)+t) (reorder (u:=[5, 3, 3, 3, 3]) (v:=[5, 3, 3, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay91x0y0 (n : ℕ) : Way (ring6 (n+7) 2 1 3 2 2) (ring6 (n+1) 2 1 3 2 2) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 3 2 2) ((ring6 (n+1) 2 1 3 2 2).rotate 2) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 1 3 2 2)) (m:=(ring6 (n+1) 2 1 3 2 2).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 1 3 2 2) [97, 4100, 97, 4096, 97, 4096, 99, 0, 2, 4096, 4193, 4192]
      (replacement [0, 41, 42, 43, 43, 42] [123, 126, 129, 130, 131, 128]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay91x0y1 (n : ℕ) : Way (ring6 (n+7) 2 1 3 2 2) (ring6 (n+1) 2 1 3 2 2) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 3 2 2) ((ring6 (n+1) 2 1 3 2 2).rotate 4) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 1 3 2 2)) (m:=(ring6 (n+1) 2 1 3 2 2).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 1 3 2 2) [97, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97, 99, 5124, 97, 5120, 97, 5120, 99, 97, 5124, 97]
      (replacement [0, 53, 58, 60, 61, 57] [159, 174, 180, 183, 184, 172]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom91x1 : Way (ring6 3 2 1 3 2 2) (ring6 1 2 2 2 2 3) all8 all8 0 1 1 0 ∅ := by
  have hp : Path (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 ([3] : List ℕ) ([4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3] [4] []
      (replacement [32, 3, 4, 5, 0, 33] [97, 3, 4, 5, 99, 100]) [97, 4100] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3]) (V:=[4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk91 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (3+6*a) (0+6*b))) (Y 1 1+(Y (3+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom91x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 2 1 3 2 2)) (fun n => pay91x0y0 (n+2)) (fun n => pay91x0y1 (n+2)) a b)) atom91x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 3+6*a+(6*b)+3=(6*(a+b)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom92x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+6) 2 1 2 1 3) [] all8 (({n+7} : Bag)+{5}) 3 2 2 (mark 5) := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+6) 2 1 2 1 3).rotate 0) [] all8 ([5,3,3,3,n+7] : List ℕ) ([4, 5, 5, 4] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 40 (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+6) 2 1 2 1 3).rotate 0) (I:=[5,3,3,3,n+7]) (J:=[4, 5, 5, 4]) n (ring6 1 2 2 2 2 3) [165, 4096, 97, 5120, 97, 5120, 99, 4100, 229]
      (replacement [40, 39, 38, 35, 36, 37] [121, 118, 115, 108, 111, 120]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,3,3,3,n+7]) (V:=[4, 5, 5, 4]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5, 3, 3, 3]) (v:=[]) (x:=n+7) (A:=([5, 3, 3, 3] : List ℕ)) (B:=([] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+7} : Bag)+t) (reorder (u:=[5, 3, 3, 3]) (v:=[5, 3, 3, 3]) (by decide))) (reorder (u:=[4, 5, 5, 4]) (v:=[4, 4, 5, 5]) (by decide))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay92x0y0 (n : ℕ) : Way (ring6 (n+7) 2 1 2 1 3) (ring6 (n+1) 2 1 2 1 3) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 2 1 3) ((ring6 (n+1) 2 1 2 1 3).rotate 4) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 1 2 1 3)) (m:=(ring6 (n+1) 2 1 2 1 3).rotate 4) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 2 1 2 1 3) [97, 0, 2, 4096, 4192, 4193, 97, 4096, 101, 4100, 97, 4096]
      (replacement [0, 36, 37, 41, 42, 43] [108, 111, 123, 126, 129, 130]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay92x0y1 (n : ℕ) : Way (ring6 (n+7) 2 1 2 1 3) (ring6 (n+1) 2 1 2 1 3) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 2 1 2 1 3) ((ring6 (n+1) 2 1 2 1 3).rotate 4) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 2 1 2 1 3)) (m:=(ring6 (n+1) 2 1 2 1 3).rotate 4) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 2 1 2 1 3) [97, 0, 2, 5120, 5216, 5217, 97, 5216, 5122, 101, 97, 5216, 105, 5128, 97, 103, 5128, 97, 5120, 97, 5120, 97, 5120, 99, 97, 97, 97, 5124, 1, 7]
      (replacement [0, 36, 55, 59, 58, 54] [108, 165, 177, 183, 175, 163]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom92x1 : Way (ring6 6 2 1 2 1 3) (ring6 1 2 2 2 2 3) all8 all8 0 3 3 0 ∅ := by
  have hp : Path (ring6 6 2 1 2 1 3) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 ([3,3,3] : List ℕ) ([4, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 6 2 1 2 1 3) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3] [4, 4, 4] []
      (replacement [0, 35, 36, 36, 37, 37] [105, 108, 109, 111, 112, 113]) [99, 3, 2, 4096, 4193, 4193] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk92 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (4+6*a) (0+6*b))) (Y 1 1+(Y (4+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom92x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+6) 2 1 2 1 3)) (fun n => pay92x0y0 (n+5)) (fun n => pay92x0y1 (n+5)) a b)) atom92x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom93x0 (n : ℕ) : Way (ring6 1 3 2 2 2 2) (ring4 (n+4) 3 1 3) [] all8 (({n+7} : Bag)+{5}) 2 3 1 (mark 5) := by
  have hp : Path (ring6 1 3 2 2 2 2) ((ring4 (n+4) 3 1 3).rotate 0) [] all8 ([5,3,n+7,3] : List ℕ) ([4, 4, 4, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 36 (a:=[]) (b:=all8) (l:=(ring6 1 3 2 2 2 2)) (m:=(ring4 (n+4) 3 1 3).rotate 0) (I:=[5,3,n+7,3]) (J:=[4, 4, 4, 5]) n (ring6 1 3 2 2 2 2) [165, 4100, 101, 4100, 225, 4096, 99, 5124, 1]
      (replacement [36, 37, 32, 39] [111, 112, 117, 120]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,3,n+7,3]) (V:=[4, 4, 4, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5, 3]) (v:=[3]) (x:=n+7) (A:=([5, 3] : List ℕ)) (B:=([3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+7} : Bag)+t) (reorder (u:=[5, 3, 3]) (v:=[5, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay93x0y0 (n : ℕ) : Way (ring4 (n+7) 3 1 3) (ring4 (n+1) 3 1 3) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring4 (n+7) 3 1 3) ((ring4 (n+1) 3 1 3).rotate 2) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+7) 3 1 3)) (m:=(ring4 (n+1) 3 1 3).rotate 2) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring4 7 3 1 3) [97, 4192, 4098, 99, 97, 4098, 1, 99, 4096, 2, 4192, 4098]
      (replacement [0, 42, 42, 43] [126, 127, 129, 130]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay93x0y1 (n : ℕ) : Way (ring4 (n+7) 3 1 3) (ring4 (n+1) 3 1 3) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring4 (n+7) 3 1 3) ((ring4 (n+1) 3 1 3).rotate 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring4 (n+7) 3 1 3)) (m:=(ring4 (n+1) 3 1 3).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring4 7 3 1 3) [97, 5216, 5122, 99, 97, 5122, 97, 5120, 97, 99, 5216, 5122, 97, 5120, 99, 97, 97, 5122, 97, 5120, 1, 99, 97, 5124, 97, 5120, 99, 97, 5122, 1]
      (replacement [0, 60, 59, 57] [180, 183, 178, 172]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom93x1 : Way (ring4 4 3 1 3) (ring6 1 2 2 2 2 3) all8 all8 0 4 2 1 ∅ := by
  have hp : Path (ring4 4 3 1 3) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 ([3,3,3,3] : List ℕ) ([5, 4, 4] : List ℕ) ∅ := by
    have h := @frozen_sound (ring4 4 3 1 3) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 [3,3,3,3] [5, 4, 4] []
      (replacement [33, 33, 37, 36, 0, 34] [100, 111, 112, 109, 102, 103]) [97, 5219, 4100, 99, 4096, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3]) (V:=[5, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl (reorder (u:=[5, 4, 4]) (v:=[4, 4, 5]) (by decide))
theorem walk93 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (4+6*a) (0+6*b))) (Y 1 1+(Y (4+6*a) (0+6*b))) (mark 5) := by
  apply recast (attach (attach (atom93x0 (6*(a+b))) (charge (l:=fun n => (ring4 (n+4) 3 1 3)) (fun n => pay93x0y0 (n+3)) (fun n => pay93x0y1 (n+3)) a b)) atom93x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 4+6*a+(6*b)+3=(6*(a+b)+7) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom94x0 (n : ℕ) : Way (ring6 1 2 2 2 2 3) (ring6 (n+3) 3 2 2 2 2) [] all8 (({n+6} : Bag)+{5}) 3 2 2 (mark 5) := by
  have hp : Path (ring6 1 2 2 2 2 3) ((ring6 (n+3) 3 2 2 2 2).rotate 2) [] all8 ([5,n+6,3,3,3] : List ℕ) ([4, 4, 5, 5] : List ℕ) (mark 5) := by
    exact focus [(5,4),(5,5)] 0 34 (a:=[]) (b:=all8) (l:=(ring6 1 2 2 2 2 3)) (m:=(ring6 (n+3) 3 2 2 2 2).rotate 2) (I:=[5,n+6,3,3,3]) (J:=[4, 4, 5, 5]) n (ring6 1 2 2 2 2 3) [165, 4096, 193, 4096, 97, 5120, 101, 5124, 97]
      (replacement [34, 39, 40, 37, 32, 33] [117, 120, 121, 112, 99, 102]) rfl (by decide) rfl rfl rfl rfl (by decide) (by ext z; simp [mark,raised,eq_comm])
  exact summit (U:=[5,n+6,3,3,3]) (V:=[4, 4, 5, 5]) (hp.turn (List.rotate_perm ..)) (by
    have hu := (unroll (u:=[5]) (v:=[3, 3, 3]) (x:=n+6) (A:=([5] : List ℕ)) (B:=([3, 3, 3] : List ℕ)) rfl rfl)
    refine hu.trans ?_
    rw [add_assoc]
    exact congrArg (fun t : Bag => ({n+6} : Bag)+t) (reorder (u:=[5, 3, 3, 3]) (v:=[5, 3, 3, 3]) (by decide))) rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay94x0y0 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 2) (ring6 (n+1) 3 2 2 2 2) all8 all8 0 6 6 0 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 2) ((ring6 (n+1) 3 2 2 2 2).rotate 0) all8 all8 ([3,3,3,3,3,3] : List ℕ) ([4, 4, 4, 4, 4, 4] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 3 2 2 2 2)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 0) (I:=[3,3,3,3,3,3]) (J:=[4, 4, 4, 4, 4, 4]) (false,0) n (ring6 7 3 2 2 2 2) [4197, 4102, 103, 4102, 103, 99, 5, 4, 3, 4096, 4192, 4192]
      (replacement [0, 43, 43, 42, 42, 41] [129, 130, 131, 127, 128, 124]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3]) (V:=[4, 4, 4, 4, 4, 4]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pay94x0y1 (n : ℕ) : Way (ring6 (n+7) 3 2 2 2 2) (ring6 (n+1) 3 2 2 2 2) all8 all8 0 18 0 12 ∅ := by
  have hp : Path (ring6 (n+7) 3 2 2 2 2) ((ring6 (n+1) 3 2 2 2 2).rotate 2) all8 all8 ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] : List ℕ) ([5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] : List ℕ) ∅ := by
    exact flex (a:=all8) (b:=all8) (l:=(ring6 (n+7) 3 2 2 2 2)) (m:=(ring6 (n+1) 3 2 2 2 2).rotate 2) (I:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (J:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (false,0) n (ring6 7 3 2 2 2 2) [5221, 5126, 103, 5126, 103, 99, 101, 5120, 103, 5126, 103, 5126, 101, 101, 101, 5122, 6, 97, 99, 5122, 4, 99, 5122, 97, 5120, 99, 5219, 5124, 99, 99]
      (replacement [0, 59, 61, 58, 60, 56] [177, 183, 184, 180, 181, 169]) rfl (by decide) rfl rfl rfl rfl
  exact summit (U:=[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]) (V:=[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom94x1 : Way (ring6 3 3 2 2 2 2) (ring6 1 2 2 2 2 3) all8 all8 0 4 1 2 ∅ := by
  have hp : Path (ring6 3 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 ([3,3,3,3] : List ℕ) ([4, 5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 3 2 2 2 2) ((ring6 1 2 2 2 2 3).rotate 2) all8 all8 [3,3,3,3] [4, 5, 5] []
      (replacement [2, 35, 38, 33, 0, 1] [105, 114, 115, 100, 0, 1]) [4196, 5122, 101, 5126, 99, 5, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3,3]) (V:=[4, 5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk94 (a b : ℕ) : Path (ring6 1 2 2 2 2 3) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (2+6*a) (1+6*b))) (Y 1 1+(Y (2+6*a) (1+6*b))) (mark 5) := by
  apply recast (attach (attach (atom94x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 3 2 2 2 2)) (fun n => pay94x0y0 (n+2)) (fun n => pay94x0y1 (n+2)) a b)) atom94x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(1+6*b)+3=(6*(a+b)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem atom95x1 : Way (ring6 3 2 1 3 2 2) (ring6 1 2 2 2 2 3) all8 all8 0 3 0 2 ∅ := by
  have hp : Path (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 ([3,3,3] : List ℕ) ([5, 5] : List ℕ) ∅ := by
    have h := @frozen_sound (ring6 3 2 1 3 2 2) ((ring6 1 2 2 2 2 3).rotate 4) all8 all8 [3,3,3] [5, 5] []
      (replacement [4, 5, 0, 33, 36, 35] [4, 5, 99, 108, 109, 106]) [97, 5124, 97, 5120, 101] (by decide)
    rw [show {q : ℕ × ℕ | q ∈ ([] : List (ℕ × ℕ))} = ∅ by simp] at h
    exact h
  exact summit (U:=[3,3,3]) (V:=[5, 5]) (hp.turn (List.rotate_perm ..)) rfl rfl
theorem walk95 (a b : ℕ) : Path (ring6 1 3 2 2 2 2) (ring6 1 2 2 2 2 3) [] all8 (X 1 1+(X (2+6*a) (1+6*b))) (Y 1 1+(Y (2+6*a) (1+6*b))) (mark 5) := by
  apply recast (attach (attach (atom91x0 (6*(a+b))) (charge (l:=fun n => (ring6 (n+3) 2 1 3 2 2)) (fun n => pay91x0y0 (n+2)) (fun n => pay91x0y1 (n+2)) a b)) atom95x1)
  · unfold X
    simp only [add_zero,zero_add]
    rw [show 2+6*a+(1+6*b)+3=(6*(a+b)+6) by omega]
    apply twiceX
    · ac_rfl
    · omega
  · unfold Y
    apply twiceY <;> omega
theorem worde1 (a b : ℕ) : Carry ((X (1+6*a) (0+6*b))) ((Y (1+6*a) (0+6*b))) :=
  ⟨Or.inl (walk0 a b),Or.inr (walk1 a b)⟩
theorem worde0 (a b : ℕ) : Carry ((X (0+6*a) (1+6*b))) ((Y (0+6*a) (1+6*b))) :=
  ⟨Or.inl (walk2 a b),Or.inr (walk3 a b)⟩
theorem wordf1 (a b : ℕ) : Carry ((X (1+6*a) (1+6*b))) ((Y (1+6*a) (1+6*b))) :=
  ⟨Or.inl (walk4 a b),Or.inr (walk5 a b)⟩
theorem wordf0 (a b : ℕ) : Carry ((X (0+6*a) (2+6*b))) ((Y (0+6*a) (2+6*b))) :=
  ⟨Or.inr (walk7 a b),Or.inl (walk6 a b)⟩
theorem wordg1 (a b : ℕ) : Carry ((X (1+6*a) (2+6*b))) ((Y (1+6*a) (2+6*b))) :=
  ⟨Or.inl (walk8 a b),Or.inr (walk9 a b)⟩
theorem wordg0 (a b : ℕ) : Carry ((X (0+6*a) (3+6*b))) ((Y (0+6*a) (3+6*b))) :=
  ⟨Or.inl (walk10 a b),Or.inr (walk11 a b)⟩
theorem wordh3 (a b : ℕ) : Carry ((X (3+6*a) (1+6*b))) ((Y (3+6*a) (1+6*b))) :=
  ⟨Or.inl (walk12 a b),Or.inr (walk13 a b)⟩
theorem wordh2 (a b : ℕ) : Carry ((X (2+6*a) (2+6*b))) ((Y (2+6*a) (2+6*b))) :=
  ⟨Or.inl (walk14 a b),Or.inr (walk15 a b)⟩
theorem wordh1 (a b : ℕ) : Carry ((X (1+6*a) (3+6*b))) ((Y (1+6*a) (3+6*b))) :=
  ⟨Or.inl (walk16 a b),Or.inr (walk17 a b)⟩
theorem wordh0 (a b : ℕ) : Carry ((X (0+6*a) (4+6*b))) ((Y (0+6*a) (4+6*b))) :=
  ⟨Or.inr (walk19 a b),Or.inl (walk18 a b)⟩
theorem wordi5 (a b : ℕ) : Carry ((X (5+6*a) (0+6*b))) ((Y (5+6*a) (0+6*b))) :=
  ⟨Or.inl (walk20 a b),Or.inr (walk21 a b)⟩
theorem wordi4 (a b : ℕ) : Carry ((X (4+6*a) (1+6*b))) ((Y (4+6*a) (1+6*b))) :=
  ⟨Or.inl (walk22 a b),Or.inr (walk23 a b)⟩
theorem wordi3 (a b : ℕ) : Carry ((X (3+6*a) (2+6*b))) ((Y (3+6*a) (2+6*b))) :=
  ⟨Or.inl (walk24 a b),Or.inr (walk25 a b)⟩
theorem wordi2 (a b : ℕ) : Carry ((X (2+6*a) (3+6*b))) ((Y (2+6*a) (3+6*b))) :=
  ⟨Or.inl (walk26 a b),Or.inr (walk27 a b)⟩
theorem wordi1 (a b : ℕ) : Carry ((X (1+6*a) (4+6*b))) ((Y (1+6*a) (4+6*b))) :=
  ⟨Or.inl (walk28 a b),Or.inr (walk29 a b)⟩
theorem wordi0 (a b : ℕ) : Carry ((X (0+6*a) (5+6*b))) ((Y (0+6*a) (5+6*b))) :=
  ⟨Or.inl (walk30 a b),Or.inr (walk31 a b)⟩
theorem wordj6 (a b : ℕ) : Carry ((X (6+6*a) (0+6*b))) ((Y (6+6*a) (0+6*b))) :=
  ⟨Or.inl (walk32 a b),Or.inr (walk33 a b)⟩
theorem wordj5 (a b : ℕ) : Carry ((X (5+6*a) (1+6*b))) ((Y (5+6*a) (1+6*b))) :=
  ⟨Or.inl (walk34 a b),Or.inr (walk35 a b)⟩
theorem wordj4 (a b : ℕ) : Carry ((X (4+6*a) (2+6*b))) ((Y (4+6*a) (2+6*b))) :=
  ⟨Or.inl (walk36 a b),Or.inr (walk37 a b)⟩
theorem wordj3 (a b : ℕ) : Carry ((X (3+6*a) (3+6*b))) ((Y (3+6*a) (3+6*b))) :=
  ⟨Or.inl (walk38 a b),Or.inr (walk39 a b)⟩
theorem wordj2 (a b : ℕ) : Carry ((X (2+6*a) (4+6*b))) ((Y (2+6*a) (4+6*b))) :=
  ⟨Or.inl (walk40 a b),Or.inr (walk41 a b)⟩
theorem wordj1 (a b : ℕ) : Carry ((X (1+6*a) (5+6*b))) ((Y (1+6*a) (5+6*b))) :=
  ⟨Or.inl (walk42 a b),Or.inr (walk43 a b)⟩
theorem wordj0 (a b : ℕ) : Carry ((X (0+6*a) (6+6*b))) ((Y (0+6*a) (6+6*b))) :=
  ⟨Or.inr (walk45 a b),Or.inl (walk44 a b)⟩
theorem wordk5 (a b : ℕ) : Carry ((X (5+6*a) (2+6*b))) ((Y (5+6*a) (2+6*b))) :=
  ⟨Or.inl (walk46 a b),Or.inr (walk47 a b)⟩
theorem wordk4 (a b : ℕ) : Carry ((X (4+6*a) (3+6*b))) ((Y (4+6*a) (3+6*b))) :=
  ⟨Or.inl (walk48 a b),Or.inr (walk49 a b)⟩
theorem wordk3 (a b : ℕ) : Carry ((X (3+6*a) (4+6*b))) ((Y (3+6*a) (4+6*b))) :=
  ⟨Or.inl (walk50 a b),Or.inr (walk51 a b)⟩
theorem wordk2 (a b : ℕ) : Carry ((X (2+6*a) (5+6*b))) ((Y (2+6*a) (5+6*b))) :=
  ⟨Or.inl (walk52 a b),Or.inr (walk53 a b)⟩
theorem wordl5 (a b : ℕ) : Carry ((X (5+6*a) (3+6*b))) ((Y (5+6*a) (3+6*b))) :=
  ⟨Or.inl (walk54 a b),Or.inr (walk55 a b)⟩
theorem wordl4 (a b : ℕ) : Carry ((X (4+6*a) (4+6*b))) ((Y (4+6*a) (4+6*b))) :=
  ⟨Or.inl (walk56 a b),Or.inr (walk57 a b)⟩
theorem wordl3 (a b : ℕ) : Carry ((X (3+6*a) (5+6*b))) ((Y (3+6*a) (5+6*b))) :=
  ⟨Or.inl (walk58 a b),Or.inr (walk59 a b)⟩
theorem wordm5 (a b : ℕ) : Carry ((X (5+6*a) (4+6*b))) ((Y (5+6*a) (4+6*b))) :=
  ⟨Or.inl (walk60 a b),Or.inr (walk61 a b)⟩
theorem wordm4 (a b : ℕ) : Carry ((X (4+6*a) (5+6*b))) ((Y (4+6*a) (5+6*b))) :=
  ⟨Or.inl (walk62 a b),Or.inr (walk63 a b)⟩
theorem wordn5 (a b : ℕ) : Carry ((X (5+6*a) (5+6*b))) ((Y (5+6*a) (5+6*b))) :=
  ⟨Or.inl (walk64 a b),Or.inr (walk65 a b)⟩
theorem wordff4 (a b c d : ℕ) : Carry ((X (2+6*a) (0+6*b))+(X (2+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (0+6*d))) :=
  ⟨Or.inl (walk66 a b c d),Or.inr (walk67 a b c d)⟩
theorem wordfg5 (a b c d : ℕ) : Carry ((X (2+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) :=
  ⟨Or.inl (walk68 a b c d),Or.inr (walk69 a b c d)⟩
theorem wordfh6 (a b c d : ℕ) : Carry ((X (2+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (2+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) :=
  ⟨Or.inl (walk70 a b c d),Or.inr (walk71 a b c d)⟩
theorem wordfg4 (a b c d : ℕ) : Carry ((X (2+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) :=
  ⟨Or.inl (walk72 a b c d),Or.inr (walk73 a b c d)⟩
theorem wordgg6 (a b c d : ℕ) : Carry ((X (3+6*a) (0+6*b))+(X (3+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (3+6*c) (0+6*d))) :=
  ⟨Or.inl (walk74 a b c d),Or.inr (walk75 a b c d)⟩
theorem wordgh7 (a b c d : ℕ) : Carry ((X (3+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (3+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) :=
  ⟨Or.inl (walk76 a b c d),Or.inr (walk77 a b c d)⟩
theorem wordgg5 (a b c d : ℕ) : Carry ((X (3+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (3+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) :=
  ⟨Or.inl (walk78 a b c d),Or.inr (walk79 a b c d)⟩
theorem wordhh8 (a b c d : ℕ) : Carry ((X (4+6*a) (0+6*b))+(X (4+6*c) (0+6*d))) ((Y (4+6*a) (0+6*b))+(Y (4+6*c) (0+6*d))) :=
  ⟨Or.inl (walk80 a b c d),Or.inr (walk81 a b c d)⟩
theorem wordhg6 (a b c d : ℕ) : Carry ((X (4+6*a) (0+6*b))+(X (2+6*c) (1+6*d))) ((Y (4+6*a) (0+6*b))+(Y (2+6*c) (1+6*d))) :=
  ⟨Or.inl (walk82 a b c d),Or.inr (walk83 a b c d)⟩
theorem wordgg4 (a b c d : ℕ) : Carry ((X (2+6*a) (1+6*b))+(X (2+6*c) (1+6*d))) ((Y (2+6*a) (1+6*b))+(Y (2+6*c) (1+6*d))) :=
  ⟨Or.inl (walk84 a b c d),Or.inr (walk85 a b c d)⟩
theorem wordF1 : Seal (X 1 1) (Y 1 1) :=
  ⟨walk86 ,walk87 ⟩
theorem wordFf3 (a b : ℕ) : Seal (X 1 1+(X (2+6*a) (0+6*b))) (Y 1 1+(Y (2+6*a) (0+6*b))) :=
  ⟨walk88 a b,walk89 a b⟩
theorem wordFg4 (a b : ℕ) : Seal (X 1 1+(X (3+6*a) (0+6*b))) (Y 1 1+(Y (3+6*a) (0+6*b))) :=
  ⟨walk90 a b,walk91 a b⟩
theorem wordFh5 (a b : ℕ) : Seal (X 1 1+(X (4+6*a) (0+6*b))) (Y 1 1+(Y (4+6*a) (0+6*b))) :=
  ⟨walk92 a b,walk93 a b⟩
theorem wordFg3 (a b : ℕ) : Seal (X 1 1+(X (2+6*a) (1+6*b))) (Y 1 1+(Y (2+6*a) (1+6*b))) :=
  ⟨walk94 a b,walk95 a b⟩
theorem readySmall (e v a b : ℕ) (pos : 0 < e+v)
    (lo : e+v ≤ 6 ∨ (e ≤ 5 ∧ v ≤ 5)) :
    Carry (X (e+6*a) (v+6*b)) (Y (e+6*a) (v+6*b)) ∨
      Bad (X (e+6*a) (v+6*b)) (Y (e+6*a) (v+6*b)) := by
  have he : e ≤ 6 := by omega
  interval_cases e
  · have hv : v ≤ 6 := by omega
    interval_cases v
    · omega
    · exact Or.inl (worde0 a b)
    · exact Or.inl (wordf0 a b)
    · exact Or.inl (wordg0 a b)
    · exact Or.inl (wordh0 a b)
    · exact Or.inl (wordi0 a b)
    · exact Or.inl (wordj0 a b)
  · have hv : v ≤ 5 := by omega
    interval_cases v
    · exact Or.inl (worde1 a b)
    · exact Or.inl (wordf1 a b)
    · exact Or.inl (wordg1 a b)
    · exact Or.inl (wordh1 a b)
    · exact Or.inl (wordi1 a b)
    · exact Or.inl (wordj1 a b)
  · have hv : v ≤ 5 := by omega
    interval_cases v
    · exact Or.inr (Bad.f a b)
    · exact Or.inr (Bad.u a b)
    · exact Or.inl (wordh2 a b)
    · exact Or.inl (wordi2 a b)
    · exact Or.inl (wordj2 a b)
    · exact Or.inl (wordk2 a b)
  · have hv : v ≤ 5 := by omega
    interval_cases v
    · exact Or.inr (Bad.g a b)
    · exact Or.inl (wordh3 a b)
    · exact Or.inl (wordi3 a b)
    · exact Or.inl (wordj3 a b)
    · exact Or.inl (wordk3 a b)
    · exact Or.inl (wordl3 a b)
  · have hv : v ≤ 5 := by omega
    interval_cases v
    · exact Or.inr (Bad.h a b)
    · exact Or.inl (wordi4 a b)
    · exact Or.inl (wordj4 a b)
    · exact Or.inl (wordk4 a b)
    · exact Or.inl (wordl4 a b)
    · exact Or.inl (wordm4 a b)
  · have hv : v ≤ 5 := by omega
    interval_cases v
    · exact Or.inl (wordi5 a b)
    · exact Or.inl (wordj5 a b)
    · exact Or.inl (wordk5 a b)
    · exact Or.inl (wordl5 a b)
    · exact Or.inl (wordm5 a b)
    · exact Or.inl (wordn5 a b)
  · have hv : v ≤ 0 := by omega
    interval_cases v
    · exact Or.inl (wordj6 a b)
theorem normal (e v : ℕ) (pos : 0 < e+v) :
    ∃ i j a b : ℕ, 0 < i+j ∧ (i+j≤6 ∨ (i≤5 ∧ j≤5)) ∧
      e=i+6*a ∧ v=j+6*b := by
  by_cases l : e+v ≤ 6 ∨ (e ≤ 5 ∧ v ≤ 5)
  · exact ⟨e,v,0,0,pos,l,rfl,rfl⟩
  by_cases x : 6 ≤ e
  · obtain ⟨i,j,a,b,h,g,u,w⟩ := normal (e-6) v (by omega)
    exact ⟨i,j,a+1,b,h,g,by omega,w⟩
  obtain ⟨i,j,a,b,h,g,u,w⟩ := normal e (v-6) (by omega)
  exact ⟨i,j,a,b+1,h,g,u,by omega⟩
termination_by e+v
decreasing_by all_goals omega

theorem singles : Ready := by
  intro e v pos
  obtain ⟨i,j,a,b,h,g,rfl,rfl⟩ := normal e v pos
  exact readySmall i j a b h g

theorem doubles : Pairs := by
  intro I J K L h k
  cases h <;> cases k
  · rename_i a b c d
    exact wordff4 a b c d
  · rename_i a b c d
    exact wordfg5 a b c d
  · rename_i a b c d
    exact wordfh6 a b c d
  · rename_i a b c d
    exact wordfg4 a b c d
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordfg5 c d a b
  · rename_i a b c d
    exact wordgg6 a b c d
  · rename_i a b c d
    exact wordgh7 a b c d
  · rename_i a b c d
    exact wordgg5 a b c d
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordfh6 c d a b
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordgh7 c d a b
  · rename_i a b c d
    exact wordhh8 a b c d
  · rename_i a b c d
    exact wordhg6 a b c d
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordfg4 c d a b
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordgg5 c d a b
  · rename_i a b c d
    rw [add_comm,add_comm (Y _ _)]
    exact wordhg6 c d a b
  · rename_i a b c d
    exact wordgg4 a b c d
theorem endings : Last := by
  refine ⟨wordF1,?_⟩
  intro I J h
  cases h
  · exact wordFf3 _ _
  · exact wordFg4 _ _
  · exact wordFh5 _ _
  · exact wordFg3 _ _
theorem complete (x y : ℕ) (I J : Bag) (hi : ∀ i ∈ x ::ₘ I, 3 ≤ i)
    (g : ∃ i ∈ x ::ₘ I, 6 ≤ i)
    (hj : ∀ j ∈ y ::ₘ J, j=4 ∨ j=5) (q : 4 ∈ y ::ₘ J) (p : 5 ∈ y ::ₘ J)
    (s : (x ::ₘ I).sum = 2*((x ::ₘ I).card+(y ::ₘ J).card))
    (t : (y ::ₘ J).sum = (x ::ₘ I).sum) (hx : x=5) : P x y I J :=
  finish singles doubles endings x y I J hi g hj q p s t hx
end Mixed
end Tape
end Flux

theorem OMA.solution : OMA.R_arxiv_2008_00573_R4_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := Flux.Tape.Mixed.complete
