import OMAStatements.S_arxiv_2504_18108
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic

namespace U4PseudoLength

def Pseudo {G : Type*} [Group G] (l : G → ℝ) : Prop :=
  (∀ g, 0 ≤ l g) ∧
  (∀ g h, l (g * h * g⁻¹) = l h) ∧
  (∀ g h, l (g * h) = l (g * h⁻¹) ∨ max (l (g * h)) (l (g * h⁻¹)) ≤ l g + l h) ∧
  (∀ g h, 0 < l g → 0 < l h →
    (l (g * h) = l (g * h⁻¹) ∧ l g + l h < l (g * h)) ∨
      max (l (g * h)) (l (g * h⁻¹)) = l g + l h)

namespace Pseudo

variable {G : Type*} [Group G] {l : G → ℝ} (H : Pseudo l)

include H

theorem one : l 1 = 0 := by
  by_contra hn
  have hp : 0 < l 1 := lt_of_le_of_ne (H.1 1) (Ne.symm hn)
  have ht := H.2.2.2 1 1 hp hp
  simp only [one_mul, inv_one, max_self] at ht
  rcases ht with ht | ht <;> linarith

theorem inv_le (g : G) : l g⁻¹ ≤ l g := by
  have ht := H.2.2.1 1 g
  simp only [one_mul, H.one, zero_add] at ht
  rcases ht with ht | ht
  · exact le_of_eq ht.symm
  · exact le_trans (le_max_right _ _) ht

theorem inv (g : G) : l g⁻¹ = l g := by
  apply le_antisymm (H.inv_le g)
  simpa only [inv_inv] using H.inv_le g⁻¹

theorem swap (g h : G) : l (g * h) = l (h * g) := by
  calc
    l (g * h) = l (g * (h * g) * g⁻¹) := by congr 1; group
    _ = l (h * g) := H.2.1 g (h * g)

theorem mul_eq_add_of_lt (g h : G) (hg : 0 < l g) (hh : 0 < l h)
    (hlt : l (g * h⁻¹) < l g + l h) : l (g * h) = l g + l h := by
  rcases H.2.2.2 g h hg hh with ht | ht
  · linarith [ht.1, ht.2]
  · simp only [max_def] at ht
    split_ifs at ht <;> linarith

theorem eq_of_gt (g h : G) (hlt : l g + l h < l (g * h)) :
    l (g * h) = l (g * h⁻¹) := by
  rcases H.2.2.1 g h with ht | ht
  · exact ht
  · have := le_trans (le_max_left _ _) ht
    linarith

theorem square (g : G) : l (g * g) = 2 * l g := by
  by_cases hg : 0 < l g
  · have hlt : l (g * g⁻¹) < l g + l g := by
      simp only [mul_inv_cancel, H.one]
      linarith
    have ht := H.mul_eq_add_of_lt g g hg hg hlt
    linarith
  · have hz : l g = 0 := le_antisymm (le_of_not_gt hg) (H.1 g)
    have ht := H.2.2.1 g g
    simp only [mul_inv_cancel, H.one, hz, zero_add] at ht
    rcases ht with ht | ht
    · simpa [hz] using ht
    · have hle := le_trans (le_max_left _ _) ht
      have hlo := H.1 (g * g)
      simpa [hz] using le_antisymm hle hlo

theorem pow (g : G) (n : ℕ) : l (g ^ n) = (n : ℝ) * l g := by
  by_cases hg : 0 < l g
  · induction n using Nat.twoStepInduction with
    | zero => simp [H.one]
    | one => simp
    | more n ih0 ih1 =>
      have hp : 0 < l (g ^ (n + 1)) := by rw [ih1]; positivity
      have hm : g ^ (n + 1) * g⁻¹ = g ^ n := by group
      have hlt : l (g ^ (n + 1) * g⁻¹) < l (g ^ (n + 1)) + l g := by
        rw [hm, ih0, ih1]
        push_cast
        nlinarith
      have ht := H.mul_eq_add_of_lt (g ^ (n + 1)) g hp hg hlt
      rw [← pow_succ, ih1] at ht
      push_cast
      push_cast at ht
      nlinarith
  · have hz : l g = 0 := le_antisymm (le_of_not_gt hg) (H.1 g)
    induction n using Nat.twoStepInduction with
    | zero => simp [H.one]
    | one => simp
    | more n ih0 ih1 =>
      have hm : g ^ (n + 1) * g⁻¹ = g ^ n := by group
      have ht := H.2.2.1 (g ^ (n + 1)) g
      rw [hm, ih0, ih1, hz] at ht
      simp only [mul_zero, zero_add] at ht
      have hle : l (g ^ (n + 1) * g) ≤ 0 := by
        rcases ht with ht | ht
        · exact le_of_eq ht
        · exact le_trans (le_max_left _ _) ht
      rw [← pow_succ] at hle
      simpa [hz] using le_antisymm hle (H.1 _)

end Pseudo

end U4PseudoLength

namespace U4PseudoLength

abbrev Letter := Fin 2 × Bool
abbrev F2 := FreeGroup (Fin 2)

def neg (x : Letter) : Letter := (x.1, !x.2)

def symbol (x : Letter) : F2 := if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

def edge (a b c d : ℝ) (x y : Letter) : ℝ :=
  if x.1 = y.1 then
    if x.2 = y.2 then 2 * (if x.1 = 0 then a else b) else 0
  else if x.2 = y.2 then c else d

def Region (a b c d : ℝ) : Prop :=
  0 < b ∧ b ≤ a ∧ a ≤ d ∧ d ≤ c ∧ a + b ≤ c ∧ c ≤ d + b

theorem neg_neg (x : Letter) : neg (neg x) = x := by
  rcases x with ⟨x, b⟩
  cases b <;> rfl

theorem edge_nonnegative {a b c d : ℝ} (H : Region a b c d) (x y : Letter) :
    0 ≤ edge a b c d x y := by
  rcases H with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;>
    norm_num [edge] <;> linarith

theorem edge_symmetric (a b c d : ℝ) (x y : Letter) :
    edge a b c d x y = edge a b c d y x := by
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;> rfl

theorem edge_reversed (a b c d : ℝ) (x y : Letter) :
    edge a b c d (neg x) (neg y) = edge a b c d x y := by
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;> rfl

theorem edge_cancellation (a b c d : ℝ) (x : Letter) :
    edge a b c d x (neg x) = 0 := by
  rcases x with ⟨x, ex⟩
  cases ex <;> simp [edge, neg]

theorem edge_triangle {a b c d : ℝ} (H : Region a b c d) (x y z : Letter) :
    edge a b c d x z ≤ edge a b c d x y + edge a b c d (neg y) z := by
  rcases H with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  rcases z with ⟨z, ez⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> cases ex <;> cases ey <;> cases ez <;>
    norm_num [edge, neg] <;> linarith

theorem edge_triangle_strict {a b c d : ℝ} (H : Region a b c d) (x y z : Letter)
    (hxy : x ≠ neg y) (hyz : z ≠ y) :
    edge a b c d x z < edge a b c d x y + edge a b c d (neg y) z := by
  rcases H with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  rcases z with ⟨z, ez⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> cases ex <;> cases ey <;> cases ez <;>
    norm_num [edge, neg, Prod.mk.injEq] at * <;> linarith

end U4PseudoLength

namespace U4PseudoLength.Pseudo

variable {G : Type*} [Group G] {l : G → ℝ} (H : Pseudo l)
include H

theorem inv_left (g h : G) : l (g⁻¹ * h) = l (g * h⁻¹) := by
  calc
    l (g⁻¹ * h) = l (h * g⁻¹) := H.swap _ _
    _ = l ((g * h⁻¹)⁻¹) := by congr 1; group
    _ = l (g * h⁻¹) := H.inv _

theorem inv_both (g h : G) : l (g⁻¹ * h⁻¹) = l (g * h) := by
  calc
    l (g⁻¹ * h⁻¹) = l ((h * g)⁻¹) := by congr 1; group
    _ = l (h * g) := H.inv _
    _ = l (g * h) := H.swap _ _

end U4PseudoLength.Pseudo

namespace U4PseudoLength

theorem symbol_mk (x : Letter) : symbol x = FreeGroup.mk [x] := by
  rcases x with ⟨x, b⟩
  cases b <;> rfl

theorem symbol_neg (x : Letter) : symbol (neg x) = (symbol x)⁻¹ := by
  rcases x with ⟨x, b⟩
  cases b <;> simp [symbol, neg]

theorem mk_cons (x : Letter) (W : List Letter) :
    FreeGroup.mk (x :: W) = symbol x * FreeGroup.mk W := by
  rw [symbol_mk, FreeGroup.mul_mk]
  rfl

theorem actual_edge {l : F2 → ℝ} (H : Pseudo l) (x y : Letter) :
    edge (l (FreeGroup.of 0)) (l (FreeGroup.of 1))
      (l (FreeGroup.of 0 * FreeGroup.of 1)) (l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) x y =
        l (symbol x * symbol y) := by
  have hab := H.swap (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2))
  have haib := H.inv_left (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2))
  have hbia := H.inv_left (FreeGroup.of (1 : Fin 2)) (FreeGroup.of (0 : Fin 2))
  have habi := H.swap (FreeGroup.of (0 : Fin 2)) ((FreeGroup.of (1 : Fin 2))⁻¹)
  have haibi := H.inv_both (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2))
  have hbiaib := H.inv_both (FreeGroup.of (1 : Fin 2)) (FreeGroup.of (0 : Fin 2))
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;>
    simp [edge, symbol, H.square, H.inv, H.one, hab, haib, hbia, habi, haibi, hbiaib]

end U4PseudoLength

namespace U4PseudoLength

theorem neg_ne_self (x : Letter) : neg x ≠ x := by
  rcases x with ⟨x, b⟩
  cases b <;> simp [neg]

theorem edge_self_positive {a b c d : ℝ} (H : Region a b c d) (x : Letter) :
    0 < edge a b c d x x := by
  rcases H with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases x with ⟨x, b⟩
  fin_cases x <;> cases b <;> norm_num [edge] <;> linarith

def Normalized (l : F2 → ℝ) : Prop :=
  let a := l (FreeGroup.of 0)
  let b := l (FreeGroup.of 1)
  let c := l (FreeGroup.of 0 * FreeGroup.of 1)
  let d := l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)
  0 < b ∧ b ≤ a ∧ ((c = a + b ∧ d < c ∧ a ≤ d) ∨ (c = d ∧ a + b ≤ c))

theorem region_of_normalized {l : F2 → ℝ} (H : Normalized l) :
    Region (l (FreeGroup.of 0)) (l (FreeGroup.of 1))
      (l (FreeGroup.of 0 * FreeGroup.of 1)) (l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) := by
  rcases H with ⟨hb, hba, ht | ht⟩
  · rcases ht with ⟨hc, hdc, had⟩
    exact ⟨hb, hba, had, le_of_lt hdc, le_of_eq hc.symm, by linarith⟩
  · rcases ht with ⟨hc, hac⟩
    exact ⟨hb, hba, by linarith, le_of_eq hc.symm, hac, by linarith⟩

end U4PseudoLength

namespace U4PairCycle

variable {A : Type*}

structure Rules (ι : A → A) (F : A → A → ℝ) : Prop where
  involutive : Function.Involutive ι
  symmetric : ∀ a b, F a b = F b a
  reversed : ∀ a b, F (ι a) (ι b) = F a b
  nonnegative : ∀ a b, 0 ≤ F a b
  cancellation : ∀ a, F a (ι a) = 0
  triangle : ∀ a b c, F a c ≤ F a b + F (ι b) c

def walk (F : A → A → ℝ) (a : A) : List A → A → ℝ
  | [], b => F a b
  | x :: xs, b => F a x + walk F x xs b

def cycle (F : A → A → ℝ) : List A → ℝ
  | [] => 0
  | x :: xs => walk F x xs x

def flipRev (ι : A → A) (L : List A) : List A := (L.map ι).reverse

theorem walk_nil (F : A → A → ℝ) (a b : A) : walk F a [] b = F a b := rfl

theorem walk_cons (F : A → A → ℝ) (a x b : A) (L : List A) :
    walk F a (x :: L) b = F a x + walk F x L b := rfl

theorem walk_append (F : A → A → ℝ) (a x b : A) (U V : List A) :
    walk F a (U ++ x :: V) b = walk F a U x + walk F x V b := by
  induction U generalizing a with
  | nil => rfl
  | cons y ys ih => simp only [List.cons_append, walk_cons, ih]; ring

theorem cycle_cons_append (F : A → A → ℝ) (x y : A) (U : List A) :
    cycle F (x :: (U ++ [y])) = walk F x U y + F y x := by
  exact walk_append F x y x U []

theorem cycle_move_head (F : A → A → ℝ) (x : A) (U : List A) :
    cycle F (x :: U) = cycle F (U ++ [x]) := by
  cases U with
  | nil => rfl
  | cons y ys =>
    rw [List.cons_append, cycle_cons_append]
    change F x y + walk F y ys x = _
    ring

theorem cycle_append_swap (F : A → A → ℝ) (U V : List A) :
    cycle F (U ++ V) = cycle F (V ++ U) := by
  induction U generalizing V with
  | nil => simp
  | cons x xs ih =>
    calc
      cycle F ((x :: xs) ++ V) = cycle F ((xs ++ V) ++ [x]) :=
        cycle_move_head F x (xs ++ V)
      _ = cycle F (xs ++ (V ++ [x])) := by rw [List.append_assoc]
      _ = cycle F ((V ++ [x]) ++ xs) := ih _
      _ = cycle F (V ++ (x :: xs)) := by simp only [List.append_assoc, List.singleton_append]

theorem cycle_shared_head (F : A → A → ℝ) (x : A) (U V : List A) :
    cycle F ((x :: U) ++ (x :: V)) = cycle F (x :: U) + cycle F (x :: V) := by
  exact walk_append F x x x U V

namespace Rules

variable {ι : A → A} {F : A → A → ℝ} (H : Rules ι F)

include H

theorem walk_nonnegative (a b : A) (U : List A) : 0 ≤ walk F a U b := by
  induction U generalizing a with
  | nil => exact H.nonnegative _ _
  | cons x xs ih => exact add_nonneg (H.nonnegative _ _) (ih _)

theorem cycle_nonnegative (U : List A) : 0 ≤ cycle F U := by
  cases U with
  | nil => exact le_rfl
  | cons x xs => exact H.walk_nonnegative _ _ _

theorem walk_end_triangle (a b c : A) (U : List A) :
    walk F a U c ≤ walk F a U b + F (ι b) c := by
  induction U generalizing a with
  | nil => exact H.triangle _ _ _
  | cons x xs ih =>
    simp only [walk_cons]
    linarith [ih x]

theorem walk_cancel (a b x : A) (U V : List A) :
    walk F a (U ++ V) b ≤ walk F a (U ++ x :: ι x :: V) b := by
  induction U generalizing a with
  | nil =>
    cases V with
    | nil =>
      simpa only [List.nil_append, walk_cons, walk_nil, H.cancellation, zero_add]
        using H.triangle a x b
    | cons y ys =>
      simp only [List.nil_append, walk_cons, H.cancellation, add_zero]
      linarith [H.triangle a x y]
  | cons y ys ih =>
    simp only [List.cons_append, walk_cons]
    linarith [ih y]

theorem cycle_cancel (x : A) (U V : List A) :
    cycle F (U ++ V) ≤ cycle F (U ++ x :: ι x :: V) := by
  cases U with
  | nil =>
    cases V with
    | nil =>
      change 0 ≤ F x (ι x) + F (ι x) x
      rw [H.cancellation, H.symmetric (ι x) x, H.cancellation]
      norm_num
    | cons y ys =>
      simp only [List.nil_append, cycle, walk_cons, H.cancellation, zero_add]
      linarith [H.walk_end_triangle y x y ys]
  | cons y ys =>
    exact H.walk_cancel y y x ys V

theorem cycle_conjugate_cancel (x : A) (U : List A) :
    cycle F U ≤ cycle F (x :: (U ++ [ι x])) := by
  have ht := H.cycle_cancel (ι x) U []
  rw [cycle_move_head F x (U ++ [ι x])]
  simpa only [List.append_nil, H.involutive x,
    List.append_assoc, List.singleton_append] using ht

theorem walk_flipRev (a b : A) (U : List A) :
    walk F a (flipRev ι U) b = walk F (ι b) U (ι a) := by
  induction U generalizing a b with
  | nil =>
    change F a b = F (ι b) (ι a)
    rw [H.reversed, H.symmetric]
  | cons x xs ih =>
    simp only [flipRev, List.map_cons, List.reverse_cons]
    rw [walk_append F a (ι x) b _ []]
    change walk F a (flipRev ι xs) (ι x) + F (ι x) b = _
    rw [ih, H.involutive]
    change walk F x xs (ι a) + F (ι x) b = F (ι b) x + walk F x xs (ι a)
    have hrev : F (ι x) b = F (ι b) x := by
      calc
        F (ι x) b = F x (ι b) := by
          symm
          simpa only [H.involutive x] using H.reversed (ι x) b
        _ = F (ι b) x := H.symmetric _ _
    rw [hrev]
    ring

theorem cycle_flipRev (U : List A) : cycle F (flipRev ι U) = cycle F U := by
  cases U with
  | nil => rfl
  | cons x xs =>
    simp only [flipRev, List.map_cons, List.reverse_cons]
    rw [← cycle_move_head]
    change walk F (ι x) (flipRev ι xs) (ι x) = walk F x xs x
    rw [H.walk_flipRev]
    simp only [H.involutive x]

theorem walk_cut (a b x : A) (U V : List A) :
    walk F a (U ++ V) b ≤ walk F a U x + walk F (ι x) V b := by
  have ht := H.walk_cancel a b x U V
  rw [walk_append F a x b U (ι x :: V)] at ht
  simpa only [walk_cons, H.cancellation, zero_add] using ht

end Rules

structure StrictRules (ι : A → A) (F : A → A → ℝ) : Prop extends Rules ι F where
  no_fixed : ∀ x, ι x ≠ x
  self_positive : ∀ x, 0 < F x x
  triangle_strict : ∀ a b c, a ≠ ι b → c ≠ b → F a c < F a b + F (ι b) c

namespace StrictRules

variable {ι : A → A} {F : A → A → ℝ} (H : StrictRules ι F)
include H

theorem cycle_insert_lt (x u : A) (U : List A) (hu : u ≠ ι x) :
    cycle F (u :: U) < cycle F (x :: u :: U) + F x x := by
  have ht := H.toRules.walk_end_triangle u x u U
  have hs := H.triangle_strict (ι x) (ι x) u (by
    simpa only [H.involutive x] using H.no_fixed x) hu
  rw [H.reversed x x, H.involutive x] at hs
  change walk F u U u < (F x u + walk F u U x) + F x x
  linarith

theorem quotient_cost_lt (x : A) (U V : List A)
    (hu : ∀ u ∈ U.head?, u ≠ ι x) (hv : ∀ v ∈ V.head?, v ≠ ι x) :
    cycle F (U ++ flipRev ι V) < cycle F (x :: U) + cycle F (x :: V) := by
  cases U with
  | nil =>
    cases V with
    | nil =>
      change 0 < F x x + F x x
      linarith [H.self_positive x]
    | cons v vs =>
      have hh := H.cycle_insert_lt x v vs (hu := by simpa using hv)
      simp only [List.nil_append]
      rw [H.toRules.cycle_flipRev]
      simpa only [List.nil_append, cycle, walk_nil, add_comm] using hh
  | cons u us =>
    cases V with
    | nil =>
      have hh := H.cycle_insert_lt x u us (hu := by simpa using hu)
      simpa only [flipRev, List.map_nil, List.reverse_nil, List.append_nil,
        cycle, walk_nil] using hh
    | cons v vs =>
      have huu : u ≠ ι x := by simpa using hu
      have hvv : v ≠ ι x := by simpa using hv
      have hux : ι u ≠ x := by
        intro he
        apply huu
        have := congrArg ι he
        simpa only [H.involutive u] using this
      have hs := H.triangle_strict (ι u) (ι x) v
        (by simpa only [H.involutive x] using hux) hvv
      rw [H.involutive x, H.reversed u x, H.symmetric u x] at hs
      have ht := H.toRules.walk_cut u u x us (flipRev ι (v :: vs))
      rw [H.toRules.walk_flipRev, H.involutive x] at ht
      change walk F u (us ++ flipRev ι (v :: vs)) u <
        (F x u + walk F u us x) + (F x v + walk F v vs x)
      simp only [walk_cons] at ht
      linarith

end StrictRules

end U4PairCycle
namespace U4PseudoLength

theorem compatible_iff (x y : Letter) :
    (x.1 = y.1 → x.2 = y.2) ↔ x ≠ neg y := by
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;> decide

theorem cyclic_iff_double (W : List Letter) :
    FreeGroup.IsCyclicallyReduced W ↔ FreeGroup.IsReduced (W ++ W) := by
  simp only [FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced, List.isChain_append]
  tauto

theorem reduced_segment {W V : List Letter} (H : FreeGroup.IsReduced W)
    (he : List.IsInfix V W) : FreeGroup.IsReduced V := by
  obtain ⟨U, T, he⟩ := he
  rw [← he] at H
  exact (List.isChain_append.mp (List.isChain_append.mp H).1).2.1

theorem cyclic_append_swap (U V : List Letter)
    (H : FreeGroup.IsCyclicallyReduced (U ++ V)) :
    FreeGroup.IsCyclicallyReduced (V ++ U) := by
  have ht := (H.flatten_replicate 3).isReduced
  have hr : FreeGroup.IsReduced ((U ++ V) ++ (U ++ V) ++ (U ++ V)) := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using ht
  apply (cyclic_iff_double _).mpr
  apply reduced_segment hr
  refine ⟨U, V, ?_⟩
  simp only [List.append_assoc]

theorem cyclic_left_shared (x : Letter) (U V : List Letter)
    (H : FreeGroup.IsCyclicallyReduced ((x :: U) ++ (x :: V))) :
    FreeGroup.IsCyclicallyReduced (x :: U) := by
  have hr : FreeGroup.IsReduced ((x :: U) ++ [x]) := by
    apply reduced_segment H.isReduced
    refine ⟨[], V, ?_⟩
    simp only [List.nil_append, List.append_assoc, List.singleton_append]
  have ht := List.isChain_append.mp hr
  refine ⟨ht.1, ?_⟩
  simpa only [List.head?_cons] using ht.2.2

theorem reduced_head_compatible (x : Letter) (U : List Letter)
    (H : FreeGroup.IsReduced (x :: U)) : ∀ u ∈ U.head?, u ≠ neg x := by
  have ht := List.isChain_cons.mp H
  intro u hu
  apply (compatible_iff u x).mp
  intro hh
  exact (ht.1 u hu hh.symm).symm

theorem mk_cyclic_ne_one (W : List Letter) (hc : FreeGroup.IsCyclicallyReduced W)
    (hne : W ≠ []) : FreeGroup.mk W ≠ 1 := by
  intro hh
  have ht := congrArg FreeGroup.toWord hh
  rw [FreeGroup.toWord_mk, hc.isReduced.reduce_eq, FreeGroup.toWord_one] at ht
  exact hne ht

theorem duplicate_split (W : List Letter) (H : ¬ W.Nodup) :
    ∃ U V T : List Letter, ∃ x : Letter, W = U ++ x :: (V ++ x :: T) := by
  induction W with
  | nil => simp at H
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · obtain ⟨V, T, he⟩ := List.mem_iff_append.mp hx
      exact ⟨[], V, T, x, by simpa only [List.nil_append] using congrArg (List.cons x) he⟩
    · have hn : ¬ xs.Nodup := by simpa only [List.nodup_cons, hx, not_false_eq_true,
        true_and] using H
      obtain ⟨U, V, T, y, he⟩ := ih hn
      exact ⟨x :: U, V, T, y, by simpa only [List.cons_append] using congrArg (List.cons x) he⟩

theorem three_nodup_impossible (x y z : Letter)
    (hn : [x,y,z].Nodup) (hc : FreeGroup.IsCyclicallyReduced [x,y,z]) : False := by
  have ht : ∀ x y z : Letter,
      [x,y,z].Nodup →
      (x.1 = y.1 → x.2 = y.2) → (y.1 = z.1 → y.2 = z.2) →
      (z.1 = x.1 → z.2 = x.2) → False := by decide
  have hh := hc.1
  simp only [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton] at hh
  have he := hc.2 z (by simp) x (by simp)
  exact ht x y z hn hh.1 hh.2.1 he

theorem four_nodup_shape (x y z t : Letter)
    (hn : [x,y,z,t].Nodup) (hc : FreeGroup.IsCyclicallyReduced [x,y,z,t]) :
    z = neg x ∧ t = neg y ∧ x.1 ≠ y.1 := by
  have ht : ∀ x y z t : Letter,
      [x,y,z,t].Nodup →
      (x.1 = y.1 → x.2 = y.2) → (y.1 = z.1 → y.2 = z.2) →
      (z.1 = t.1 → z.2 = t.2) → (t.1 = x.1 → t.2 = x.2) →
      z = neg x ∧ t = neg y ∧ x.1 ≠ y.1 := by
    intro x y z t
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases t <;> decide
  have hh := hc.1
  simp only [FreeGroup.isReduced_cons_cons, FreeGroup.IsReduced.singleton] at hh
  have he := hc.2 t (by simp) x (by simp)
  exact ht x y z t hn hh.1 hh.2.1 hh.2.2.1 he

end U4PseudoLength

namespace U4PseudoLength

abbrev pairWeight (l : F2 → ℝ) : Letter → Letter → ℝ :=
  edge (l (FreeGroup.of 0)) (l (FreeGroup.of 1))
    (l (FreeGroup.of 0 * FreeGroup.of 1)) (l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹))

abbrev cost (l : F2 → ℝ) (W : List Letter) : ℝ := U4PairCycle.cycle (pairWeight l) W

theorem pair_actual {l : F2 → ℝ} (H : Pseudo l) (x y : Letter) :
    pairWeight l x y = l (symbol x * symbol y) := actual_edge H x y

theorem normalized_rules {l : F2 → ℝ} (H : Normalized l) :
    U4PairCycle.StrictRules neg (pairWeight l) := by
  have hr := region_of_normalized H
  exact {
    involutive := neg_neg
    symmetric := edge_symmetric _ _ _ _
    reversed := edge_reversed _ _ _ _
    nonnegative := edge_nonnegative hr
    cancellation := edge_cancellation _ _ _ _
    triangle := edge_triangle hr
    no_fixed := neg_ne_self
    self_positive := edge_self_positive hr
    triangle_strict := edge_triangle_strict hr }

theorem flipRev_eq_invRev (W : List Letter) :
    U4PairCycle.flipRev neg W = FreeGroup.invRev W := rfl

theorem cycle_step {F : Letter → Letter → ℝ} (H : U4PairCycle.Rules neg F)
    {W V : List Letter} (h : FreeGroup.Red.Step W V) :
    U4PairCycle.cycle F V ≤ U4PairCycle.cycle F W := by
  cases h
  exact H.cycle_cancel _ _ _

theorem cycle_red {F : Letter → Letter → ℝ} (H : U4PairCycle.Rules neg F)
    {W V : List Letter} (h : FreeGroup.Red W V) :
    U4PairCycle.cycle F V ≤ U4PairCycle.cycle F W := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (cycle_step H hs) ih

theorem cycle_reduce {F : Letter → Letter → ℝ} (H : U4PairCycle.Rules neg F)
    (W : List Letter) : U4PairCycle.cycle F (FreeGroup.reduce W) ≤ U4PairCycle.cycle F W :=
  cycle_red H FreeGroup.reduce.red

theorem cycle_reduceCyclically {F : Letter → Letter → ℝ} (H : U4PairCycle.Rules neg F)
    (W : List Letter) : U4PairCycle.cycle F (FreeGroup.reduceCyclically W) ≤
      U4PairCycle.cycle F W := by
  induction W using List.bidirectionalRec with
  | nil => simp only [FreeGroup.reduceCyclically.nil, le_refl]
  | singleton x => simp only [FreeGroup.reduceCyclically.singleton, le_refl]
  | cons_append x W y ih =>
    rw [FreeGroup.reduceCyclically.cons_append]
    split_ifs with he
    · have hy : y = neg x := by
        apply Prod.ext
        · exact he.1
        · change y.2 = !x.2
          have ht := congrArg Bool.not he.2
          simpa only [Bool.not_not] using ht
      subst y
      exact le_trans ih (H.cycle_conjugate_cancel x W)
    · exact le_rfl

theorem reduceCyclically_sublist (W : List Letter) : List.Sublist (FreeGroup.reduceCyclically W) W := by
  have ht : List.IsInfix (FreeGroup.reduceCyclically W) W :=
    ⟨FreeGroup.reduceCyclically.conjugator W,
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator W),
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically W⟩
  exact ht.sublist

theorem length_reduceCyclically {l : F2 → ℝ} (H : Pseudo l) (W : List Letter) :
    l (FreeGroup.mk (FreeGroup.reduceCyclically W)) = l (FreeGroup.mk W) := by
  have he : FreeGroup.mk W =
      FreeGroup.mk (FreeGroup.reduceCyclically.conjugator W) *
        FreeGroup.mk (FreeGroup.reduceCyclically W) *
          (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator W))⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically]
  rw [he, H.2.1]

end U4PseudoLength

namespace U4PairCycle.Rules

variable {A : Type*} {ι : A → A} {F : A → A → ℝ}

theorem crossed (H : U4PairCycle.Rules ι F) (x y : A) : F (ι x) y = F (ι y) x := by
  calc
    F (ι x) y = F x (ι y) := by
      symm
      simpa only [H.involutive x] using H.reversed (ι x) y
    _ = F (ι y) x := H.symmetric _ _

theorem commutator_cycle (H : U4PairCycle.Rules ι F) (x y : A) :
    U4PairCycle.cycle F [x,y,ι x,ι y] = 2 * (F x y + F (ι x) y) := by
  change F x y + (F y (ι x) + (F (ι x) (ι y) + F (ι y) x)) = _
  rw [H.symmetric y (ι x), H.reversed x y, ← H.crossed x y]
  ring

end U4PairCycle.Rules

namespace U4PairCycle.StrictRules

variable {A : Type*} {ι : A → A} {F : A → A → ℝ}

theorem pair_positive (H : U4PairCycle.StrictRules ι F) (x y : A) (hne : x ≠ ι y) :
    0 < F x y := by
  have hinv : ι x ≠ y := by
    intro he
    apply hne
    have ht := congrArg ι he
    simpa only [H.involutive x] using ht
  have ht := H.triangle_strict x y (ι x) hne hinv
  rw [H.cancellation x, H.reversed y x, H.symmetric y x] at ht
  linarith

end U4PairCycle.StrictRules

namespace U4PseudoLength.Pseudo

variable {G : Type*} [Group G] {l : G → ℝ}

theorem comm_of_bounds (H : Pseudo l) (g h : G)
    (hgp : 0 < l (g * h)) (hhp : 0 < l (g⁻¹ * h))
    (hg : 2 * l g < l (g * h) + l (g⁻¹ * h))
    (hh : 2 * l h < l (g * h) + l (g⁻¹ * h)) :
    l (g * h * g⁻¹ * h⁻¹) = l (g * h) + l (g⁻¹ * h) := by
  have hm : (g * h) * (g⁻¹ * h)⁻¹ = g * g := by group
  have hlt : l ((g * h) * (g⁻¹ * h)⁻¹) < l (g * h) + l (g⁻¹ * h) := by
    rw [hm, H.square]
    exact hg
  have hs := H.mul_eq_add_of_lt (g * h) (g⁻¹ * h) hgp hhp hlt
  have hprod : (g * h) * (g⁻¹ * h) = (g * h * g⁻¹) * h := by group
  rw [hprod] at hs
  have hbig : l (g * h * g⁻¹) + l h < l ((g * h * g⁻¹) * h) := by
    rw [H.2.1, hs]
    linarith
  exact (H.eq_of_gt (g * h * g⁻¹) h hbig).symm.trans hs

end U4PseudoLength.Pseudo

namespace U4PseudoLength

theorem symbol_comm_formula {l : F2 → ℝ} (H : Pseudo l) (Hn : Normalized l)
    (x y : Letter) (hd : x.1 ≠ y.1) :
    l (symbol x * symbol y * (symbol x)⁻¹ * (symbol y)⁻¹) =
      pairWeight l x y + pairWeight l (neg x) y := by
  have R := normalized_rules Hn
  have hxy : x ≠ neg y := by
    intro he
    have ht := congrArg (fun z : Letter => z.1) he
    exact hd ht
  have hyx : y ≠ neg x := by
    intro he
    have ht := congrArg (fun z : Letter => z.1) he
    exact hd ht.symm
  have hxx : x ≠ y := by
    intro he
    have ht := congrArg (fun z : Letter => z.1) he
    exact hd ht
  have hyy : y ≠ x := Ne.symm hxx
  have hnn : neg x ≠ neg y := by
    intro he
    have ht := congrArg (fun z : Letter => z.1) he
    exact hd ht
  have hx := R.triangle_strict x y x hxy hxx
  have hy := R.triangle_strict y x y hyx hyy
  rw [← R.toRules.crossed x y] at hx
  rw [R.symmetric y x] at hy
  have hsqx : pairWeight l x x = 2 * l (symbol x) := by rw [pair_actual H, H.square]
  have hsqy : pairWeight l y y = 2 * l (symbol y) := by rw [pair_actual H, H.square]
  rw [hsqx] at hx
  rw [hsqy] at hy
  have hp : l (symbol x * symbol y) = pairWeight l x y := (pair_actual H x y).symm
  have hq : l ((symbol x)⁻¹ * symbol y) = pairWeight l (neg x) y := by
    rw [← symbol_neg x]
    exact (pair_actual H (neg x) y).symm
  have ht := H.comm_of_bounds (symbol x) (symbol y)
    (by rw [hp]; exact R.pair_positive x y hxy)
    (by rw [hq]; exact R.pair_positive (neg x) y hnn)
    (by rw [hp, hq]; exact hx) (by rw [hp, hq]; exact hy)
  simpa only [hp, hq] using ht

theorem cost_nil {l : F2 → ℝ} (H : Pseudo l) : 2 * l (FreeGroup.mk []) = cost l [] := by
  change 2 * l 1 = 0
  rw [H.one]
  ring

theorem cost_singleton {l : F2 → ℝ} (H : Pseudo l) (x : Letter) :
    2 * l (FreeGroup.mk [x]) = cost l [x] := by
  change 2 * l (FreeGroup.mk [x]) = pairWeight l x x
  rw [pair_actual H, H.square, symbol_mk]

theorem cost_pair {l : F2 → ℝ} (H : Pseudo l) (Hn : Normalized l) (x y : Letter) :
    2 * l (FreeGroup.mk [x,y]) = cost l [x,y] := by
  have R := normalized_rules Hn
  change 2 * l (FreeGroup.mk [x,y]) = pairWeight l x y + pairWeight l y x
  rw [R.symmetric y x, pair_actual H]
  have he : FreeGroup.mk [x,y] = symbol x * symbol y := by
    rw [symbol_mk, symbol_mk, FreeGroup.mul_mk]
    rfl
  rw [he]
  ring

theorem cost_commutator {l : F2 → ℝ} (H : Pseudo l) (Hn : Normalized l)
    (x y : Letter) (hd : x.1 ≠ y.1) :
    2 * l (FreeGroup.mk [x,y,neg x,neg y]) = cost l [x,y,neg x,neg y] := by
  have R := normalized_rules Hn
  have he : FreeGroup.mk [x,y,neg x,neg y] =
      symbol x * symbol y * (symbol x)⁻¹ * (symbol y)⁻¹ := by
    simp only [mk_cons, symbol_neg, ← FreeGroup.one_eq_mk, mul_one]
    group
  change 2 * l (FreeGroup.mk [x,y,neg x,neg y]) =
    U4PairCycle.cycle (pairWeight l) [x,y,neg x,neg y]
  rw [he, symbol_comm_formula H Hn x y hd, R.toRules.commutator_cycle]

theorem nodup_cost {l : F2 → ℝ} (H : Pseudo l) (Hn : Normalized l)
    (W : List Letter) (hn : W.Nodup) (hc : FreeGroup.IsCyclicallyReduced W) :
    2 * l (FreeGroup.mk W) = cost l W := by
  have hlen : W.length ≤ 4 := by
    simpa only [Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using hn.length_le_card
  rcases W with _ | ⟨x, W⟩
  · exact cost_nil H
  rcases W with _ | ⟨y, W⟩
  · exact cost_singleton H x
  rcases W with _ | ⟨z, W⟩
  · exact cost_pair H Hn x y
  rcases W with _ | ⟨t, W⟩
  · exact (three_nodup_impossible x y z hn hc).elim
  rcases W with _ | ⟨u, W⟩
  · obtain ⟨rfl, rfl, hxy⟩ := four_nodup_shape x y z t hn hc
    exact cost_commutator H Hn x y hxy
  · simp only [List.length_cons] at hlen
    omega

end U4PseudoLength

namespace U4PseudoLength

theorem word_cost {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (W : List Letter) :
    2 * l (FreeGroup.mk W) ≤ cost l W ∧
      (FreeGroup.IsCyclicallyReduced W → 2 * l (FreeGroup.mk W) = cost l W) := by
  have R := normalized_rules Hn
  suffices hall : ∀ n : ℕ, ∀ W : List Letter, W.length = n →
      2 * l (FreeGroup.mk W) ≤ cost l W ∧
        (FreeGroup.IsCyclicallyReduced W → 2 * l (FreeGroup.mk W) = cost l W) by
    exact hall W.length W rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hlen
    by_cases hc : FreeGroup.IsCyclicallyReduced W
    · have he : 2 * l (FreeGroup.mk W) = cost l W := by
        by_cases hn : W.Nodup
        · exact nodup_cost H Hn W hn hc
        · obtain ⟨U, V, T, x, rfl⟩ := duplicate_split W hn
          have hcR : FreeGroup.IsCyclicallyReduced ((x :: V) ++ (x :: (T ++ U))) := by
            simpa only [List.cons_append, List.append_assoc] using
              cyclic_append_swap U (x :: (V ++ x :: T)) hc
          have hcG := cyclic_left_shared x V (T ++ U) hcR
          have hcH := cyclic_left_shared x (T ++ U) V
            (cyclic_append_swap (x :: V) (x :: (T ++ U)) hcR)
          have hG : (x :: V).length < n := by
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega
          have hH : (x :: (T ++ U)).length < n := by
            simp only [List.length_append, List.length_cons] at hlen ⊢
            omega
          have hQ : (V ++ FreeGroup.invRev (T ++ U)).length < n := by
            simp only [List.length_append, List.length_cons, FreeGroup.invRev_length] at hlen ⊢
            omega
          have iG := ih _ hG (x :: V) rfl
          have iH := ih _ hH (x :: (T ++ U)) rfl
          have iQ := ih _ hQ (V ++ FreeGroup.invRev (T ++ U)) rfl
          have eG := iG.2 hcG
          have eH := iH.2 hcH
          have hs := R.quotient_cost_lt x V (T ++ U)
            (reduced_head_compatible x V hcG.isReduced)
            (reduced_head_compatible x (T ++ U) hcH.isReduced)
          rw [flipRev_eq_invRev] at hs
          have eQ : l (FreeGroup.mk (x :: V) * (FreeGroup.mk (x :: (T ++ U)))⁻¹) =
              l (FreeGroup.mk (V ++ FreeGroup.invRev (T ++ U))) := by
            calc
              l (FreeGroup.mk (x :: V) * (FreeGroup.mk (x :: (T ++ U)))⁻¹) =
                  l (symbol x * (FreeGroup.mk V * (FreeGroup.mk (T ++ U))⁻¹) * (symbol x)⁻¹) := by
                    rw [mk_cons, mk_cons]
                    congr 1
                    group
              _ = l (FreeGroup.mk V * (FreeGroup.mk (T ++ U))⁻¹) := H.2.1 _ _
              _ = l (FreeGroup.mk (V ++ FreeGroup.invRev (T ++ U))) := by
                rw [FreeGroup.inv_mk, FreeGroup.mul_mk]
          have hlt : l (FreeGroup.mk (x :: V) * (FreeGroup.mk (x :: (T ++ U)))⁻¹) <
              l (FreeGroup.mk (x :: V)) + l (FreeGroup.mk (x :: (T ++ U))) := by
            rw [eQ]
            linarith [iQ.1]
          have hadd := H.mul_eq_add_of_lt (FreeGroup.mk (x :: V))
            (FreeGroup.mk (x :: (T ++ U)))
            (Hp _ (mk_cyclic_ne_one _ hcG (by simp)))
            (Hp _ (mk_cyclic_ne_one _ hcH (by simp))) hlt
          rw [FreeGroup.mul_mk] at hadd
          have eR : 2 * l (FreeGroup.mk ((x :: V) ++ (x :: (T ++ U)))) =
              cost l ((x :: V) ++ (x :: (T ++ U))) := by
            rw [hadd]
            change 2 * (l (FreeGroup.mk (x :: V)) + l (FreeGroup.mk (x :: (T ++ U)))) =
              U4PairCycle.cycle (pairWeight l) ((x :: V) ++ (x :: (T ++ U)))
            rw [U4PairCycle.cycle_shared_head]
            linarith
          have hrot : l (FreeGroup.mk (U ++ x :: (V ++ x :: T))) =
              l (FreeGroup.mk ((x :: V) ++ (x :: (T ++ U)))) := by
            calc
              l (FreeGroup.mk (U ++ x :: (V ++ x :: T))) =
                  l (FreeGroup.mk U * FreeGroup.mk (x :: (V ++ x :: T))) := rfl
              _ = l (FreeGroup.mk (x :: (V ++ x :: T)) * FreeGroup.mk U) := H.swap _ _
              _ = l (FreeGroup.mk ((x :: V) ++ (x :: (T ++ U)))) := by
                rw [FreeGroup.mul_mk]
                simp only [List.cons_append, List.append_assoc]
          have hcostrot : cost l (U ++ x :: (V ++ x :: T)) =
              cost l ((x :: V) ++ (x :: (T ++ U))) := by
            simpa only [List.cons_append, List.append_assoc] using
              U4PairCycle.cycle_append_swap (pairWeight l) U (x :: (V ++ x :: T))
          rw [hrot, hcostrot]
          exact eR
      exact ⟨le_of_eq he, fun _ => he⟩
    · let V := FreeGroup.reduceCyclically (FreeGroup.reduce W)
      have hr : FreeGroup.IsReduced (FreeGroup.reduce W) :=
        FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
      have hcV : FreeGroup.IsCyclicallyReduced V :=
        FreeGroup.reduceCyclically.isCyclicallyReduced hr
      have hsub : List.Sublist V W :=
        (reduceCyclically_sublist (FreeGroup.reduce W)).trans FreeGroup.reduce.red.sublist
      have hV : V.length < n := by
        have hle : V.length ≤ n := by simpa only [hlen] using hsub.length_le
        apply lt_of_le_of_ne hle
        intro he
        have heq : V = W := hsub.eq_of_length (by omega)
        exact hc (heq ▸ hcV)
      have iV := ih _ hV V rfl
      have eV : l (FreeGroup.mk V) = l (FreeGroup.mk W) := by
        change l (FreeGroup.mk (FreeGroup.reduceCyclically (FreeGroup.reduce W))) = _
        rw [length_reduceCyclically H, FreeGroup.reduce.self]
      have hcost : cost l V ≤ cost l W :=
        le_trans (cycle_reduceCyclically R.toRules (FreeGroup.reduce W))
          (cycle_reduce R.toRules W)
      refine ⟨?_, fun hh => (hc hh).elim⟩
      rw [← eV]
      exact le_trans iV.1 hcost

theorem cyclic_word_formula {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (W : List Letter)
    (hc : FreeGroup.IsCyclicallyReduced W) : 2 * l (FreeGroup.mk W) = cost l W :=
  (word_cost H Hp Hn W).2 hc

end U4PseudoLength

namespace U4PseudoLength

theorem same_generator_replicate (x : Letter) (U : List Letter)
    (hr : FreeGroup.IsReduced (x :: U)) (ha : ∀ y ∈ U, y.1 = x.1) :
    U = List.replicate U.length x := by
  induction U with
  | nil => rfl
  | cons y ys ih =>
    have he : y = x := by
      apply Prod.ext
      · exact ha y (by simp)
      · have ht := (FreeGroup.isReduced_cons_cons.mp hr).1
        exact (ht (ha y (by simp)).symm).symm
    subst y
    have hi := ih (FreeGroup.isReduced_cons_cons.mp hr).2
      (fun y hy => ha y (by simp [hy]))
    simpa only [List.length_cons, List.replicate_succ] using congrArg (List.cons x) hi

theorem mk_replicate (x : Letter) (n : ℕ) :
    FreeGroup.mk (List.replicate n x) = (symbol x) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, mk_cons, ih, pow_succ']

theorem cross_edge_lower {l : F2 → ℝ} (Hn : Normalized l) (x y : Letter)
    (hx : x.1 ≠ y.1) : l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ≤ pairWeight l x y := by
  have H := region_of_normalized Hn
  rcases H with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases x with ⟨x, ex⟩
  rcases y with ⟨y, ey⟩
  fin_cases x <;> fin_cases y <;> cases ex <;> cases ey <;>
    simp [pairWeight, edge] at * <;> linarith

theorem walk_cross_lower {l : F2 → ℝ} (Hn : Normalized l) (x y : Letter)
    (U : List Letter) (hx : x.1 ≠ y.1) :
    l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ≤ U4PairCycle.walk (pairWeight l) x U y := by
  have R := normalized_rules Hn
  induction U generalizing x with
  | nil => exact cross_edge_lower Hn x y hx
  | cons z zs ih =>
    change _ ≤ pairWeight l x z + U4PairCycle.walk (pairWeight l) z zs y
    by_cases hz : x.1 = z.1
    · have hzy : z.1 ≠ y.1 := by simpa only [← hz] using hx
      have ht := ih z hzy
      linarith [R.nonnegative x z]
    · have ht := cross_edge_lower Hn x z hz
      linarith [R.toRules.walk_nonnegative z y zs]

theorem mixed_cost_lower {l : F2 → ℝ} (Hn : Normalized l) (x : Letter) (U : List Letter)
    (hm : ∃ y ∈ U, x.1 ≠ y.1) :
    2 * l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ≤ cost l (x :: U) := by
  obtain ⟨y, hy, hxy⟩ := hm
  obtain ⟨V, T, rfl⟩ := List.mem_iff_append.mp hy
  change _ ≤ U4PairCycle.walk (pairWeight l) x (V ++ y :: T) x
  rw [U4PairCycle.walk_append]
  linarith [walk_cross_lower Hn x y V hxy, walk_cross_lower Hn y x T hxy.symm]

theorem symbol_length {l : F2 → ℝ} (H : Pseudo l) (x : Letter) :
    l (symbol x) = if x.1 = 0 then l (FreeGroup.of 0) else l (FreeGroup.of 1) := by
  rcases x with ⟨x, b⟩
  fin_cases x <;> cases b <;> simp [symbol, H.inv]

end U4PseudoLength

namespace U4PseudoLength

def NoPower {G : Type*} [Group G] (g : G) : Prop :=
  g ≠ 1 ∧ ∀ h : G, ∀ n : ℕ, 2 ≤ n → g ≠ h ^ n

def SameClass {G : Type*} [Group G] (g h : G) : Prop :=
  ∃ u : G, g = u * h * u⁻¹ ∨ g = u * h⁻¹ * u⁻¹

namespace SameClass

variable {G : Type*} [Group G] {g h k : G}

theorem refl (g : G) : SameClass g g := ⟨1, Or.inl (by simp)⟩

theorem symm (H : SameClass g h) : SameClass h g := by
  rcases H with ⟨u, he | he⟩
  · refine ⟨u⁻¹, Or.inl ?_⟩
    rw [he]
    group
  · refine ⟨u⁻¹, Or.inr ?_⟩
    rw [he]
    group

theorem trans (H : SameClass g h) (J : SameClass h k) : SameClass g k := by
  rcases H with ⟨u, he | he⟩ <;> rcases J with ⟨v, hj | hj⟩
  · refine ⟨u * v, Or.inl ?_⟩
    rw [he, hj]
    group
  · refine ⟨u * v, Or.inr ?_⟩
    rw [he, hj]
    group
  · refine ⟨u * v, Or.inr ?_⟩
    rw [he, hj]
    group
  · refine ⟨u * v, Or.inl ?_⟩
    rw [he, hj]
    group

theorem map (σ : G ≃* G) (H : SameClass g h) : SameClass (σ g) (σ h) := by
  rcases H with ⟨u, he | he⟩
  · exact ⟨σ u, Or.inl (by rw [he]; simp)⟩
  · exact ⟨σ u, Or.inr (by rw [he]; simp)⟩

theorem map_iff (σ : G ≃* G) : SameClass (σ g) (σ h) ↔ SameClass g h := by
  constructor
  · intro H
    simpa only [σ.symm_apply_apply] using H.map σ.symm
  · exact map σ

theorem length_eq {l : G → ℝ} (H : Pseudo l) (hc : SameClass g h) : l g = l h := by
  rcases hc with ⟨u, he | he⟩
  · rw [he, H.2.1]
  · rw [he, H.2.1, H.inv]

end SameClass

namespace NoPower

variable {G : Type*} [Group G] {g : G}

theorem map (σ : G ≃* G) (H : NoPower g) : NoPower (σ g) := by
  refine ⟨?_, ?_⟩
  · intro he
    apply H.1
    apply σ.injective
    simpa only [map_one] using he
  · intro h n hn he
    apply H.2 (σ.symm h) n hn
    apply σ.injective
    simpa only [map_pow, σ.apply_symm_apply] using he

end NoPower

def character (i : Fin 2) : F2 →* Multiplicative ℤ :=
  FreeGroup.lift (fun j : Fin 2 => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0))

def coord (i : Fin 2) (g : F2) : ℤ := (character i g).toAdd

theorem coord_one (i : Fin 2) : coord i 1 = 0 := by simp [coord]

theorem coord_mul (i : Fin 2) (g h : F2) : coord i (g * h) = coord i g + coord i h := by
  simp [coord]

theorem coord_inv (i : Fin 2) (g : F2) : coord i g⁻¹ = -coord i g := by simp [coord]

theorem coord_pow (i : Fin 2) (g : F2) (n : ℕ) :
    coord i (g ^ n) = (n : ℤ) * coord i g := by simp [coord, nsmul_eq_mul]

theorem coord_of (i j : Fin 2) : coord i (FreeGroup.of j) = if j = i then 1 else 0 := by
  simp [coord, character]

theorem noPower_of_coord_one (i : Fin 2) (g : F2) (hc : coord i g = 1) : NoPower g := by
  refine ⟨?_, ?_⟩
  · intro he
    rw [he, coord_one] at hc
    norm_num at hc
  · intro h n hn he
    have hh : (n : ℤ) * coord i h = 1 := by rw [← coord_pow, ← he, hc]
    have hd : (n : ℤ) ∣ (1 : ℤ) := ⟨coord i h, hh.symm⟩
    have hdn : n ∣ 1 := Int.natCast_dvd_natCast.mp hd
    have heq : n = 1 := Nat.dvd_one.mp hdn
    omega

theorem SameClass.coord_eq {g h : F2} (H : SameClass g h) (i : Fin 2) :
    coord i g = coord i h ∨ coord i g = -coord i h := by
  rcases H with ⟨u, he | he⟩
  · left
    rw [he, coord_mul, coord_mul, coord_inv]
    ring
  · right
    rw [he, coord_mul, coord_mul, coord_inv, coord_inv]
    ring

def testElement (i : Fin 3) : F2 :=
  if i = 0 then FreeGroup.of 0 else if i = 1 then FreeGroup.of 1
    else FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

theorem testElement_noPower (i : Fin 3) : NoPower (testElement i) := by
  fin_cases i
  · apply noPower_of_coord_one 0
    simp [testElement, coord_of]
  · apply noPower_of_coord_one 1
    simp [testElement, coord_of]
  · apply noPower_of_coord_one 0
    simp [testElement, coord_mul, coord_inv, coord_of]

theorem testElement_distinct (i j : Fin 3) (hne : i ≠ j) :
    ¬ SameClass (testElement i) (testElement j) := by
  intro H
  have h0 := H.coord_eq 0
  have h1 := H.coord_eq 1
  fin_cases i <;> fin_cases j <;>
    norm_num [testElement, coord_mul, coord_inv, coord_of] at *

theorem symbol_sameClass (x : Letter) : SameClass (symbol x) (FreeGroup.of x.1) := by
  refine ⟨1, ?_⟩
  rcases x with ⟨x, b⟩
  cases b <;> simp [symbol]

end U4PseudoLength

namespace U4PseudoLength

theorem cyclic_conjugate (g : F2) : ∃ u : F2, ∃ W : List Letter,
    FreeGroup.IsCyclicallyReduced W ∧ g = u * FreeGroup.mk W * u⁻¹ := by
  refine ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord),
    FreeGroup.reduceCyclically g.toWord,
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord, ?_⟩
  have he := congrArg (fun W : List Letter => FreeGroup.mk W)
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
    FreeGroup.mk_toWord] at he
  exact he.symm

theorem element_classification {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (g : F2) (hg : g ≠ 1) :
    l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ≤ l g ∨
      ∃ u : F2, ∃ x : Letter, ∃ n : ℕ, 0 < n ∧ g = u * (symbol x) ^ n * u⁻¹ := by
  obtain ⟨u, W, hc, he⟩ := cyclic_conjugate g
  have hne : W ≠ [] := by
    intro hz
    rw [hz, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel] at he
    exact hg he
  rcases W with _ | ⟨x, U⟩
  · exact (hne rfl).elim
  by_cases hm : ∃ y ∈ U, x.1 ≠ y.1
  · left
    rw [he, H.2.1]
    have hcost := mixed_cost_lower Hn x U hm
    have hformula := cyclic_word_formula H Hp Hn (x :: U) hc
    linarith
  · right
    have ha : ∀ y ∈ U, y.1 = x.1 := by
      intro y hy
      by_contra hn
      exact hm ⟨y, hy, Ne.symm hn⟩
    have hrep := same_generator_replicate x U hc.isReduced ha
    have hmk : FreeGroup.mk (x :: U) = (symbol x) ^ (U.length + 1) := by
      have hw : x :: U = List.replicate (U.length + 1) x := by
        simpa only [List.replicate_succ] using congrArg (List.cons x) hrep
      rw [hw, mk_replicate]
    exact ⟨u, x, U.length + 1, by omega, by rw [he, hmk]⟩

theorem minimum_length {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (g : F2) (hg : g ≠ 1) :
    l (FreeGroup.of 1) ≤ l g := by
  have hr := region_of_normalized Hn
  rcases hr with ⟨hb, hba, had, hdc, hac, hcd⟩
  rcases element_classification H Hp Hn g hg with ht | ⟨u, x, n, hn, he⟩
  · linarith
  · rw [he, H.2.1, H.pow, symbol_length H]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    split_ifs <;> nlinarith

theorem short_class {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (g : F2) (hg : NoPower g)
    (hlt : l g < l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) :
    SameClass g (FreeGroup.of 0) ∨ SameClass g (FreeGroup.of 1) := by
  rcases element_classification H Hp Hn g hg.1 with ht | ⟨u, x, n, hn, he⟩
  · linarith
  · have hnle : n ≤ 1 := by
      by_contra hh
      have hn2 : 2 ≤ n := by omega
      apply hg.2 (u * symbol x * u⁻¹) n hn2
      simpa only [conj_pow] using he
    have hn1 : n = 1 := by omega
    subst n
    have hs : SameClass g (symbol x) := ⟨u, Or.inl (by simpa only [pow_one] using he)⟩
    have ht := hs.trans (symbol_sameClass x)
    rcases x with ⟨i, b⟩
    fin_cases i
    · exact Or.inl ht
    · exact Or.inr ht

theorem shortest_class {l : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (g : F2) (hg : NoPower g)
    (hlt : l g < l (FreeGroup.of 0)) : SameClass g (FreeGroup.of 1) := by
  have hr := region_of_normalized Hn
  have had := hr.2.2.1
  have hld : l g < l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := lt_of_lt_of_le hlt had
  rcases short_class H Hp Hn g hg hld with hs | hs
  · have he := hs.length_eq H
    linarith
  · exact hs

end U4PseudoLength

namespace U4PseudoLength

theorem test_mapped_distinct (σ : F2 ≃* F2) (i j : Fin 3) (hne : i ≠ j) :
    ¬ SameClass (σ (testElement i)) (σ (testElement j)) := by
  intro H
  exact testElement_distinct i j hne ((SameClass.map_iff σ).mp H)

theorem normalized_parameters_le {l m : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l)
    (Mn : Normalized m) (σ : F2 ≃* F2) (he : m = l ∘ σ) :
    l (FreeGroup.of 1) ≤ m (FreeGroup.of 1) ∧
      l (FreeGroup.of 0) ≤ m (FreeGroup.of 0) ∧
      l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ≤ m (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by
  have e0 : l (σ (FreeGroup.of 0)) = m (FreeGroup.of 0) := by rw [he]; rfl
  have e1 : l (σ (FreeGroup.of 1)) = m (FreeGroup.of 1) := by rw [he]; rfl
  have e2 : l (σ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) =
      m (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by rw [he]; rfl
  have p0 : NoPower (σ (FreeGroup.of 0)) := by
    simpa [testElement] using (testElement_noPower 0).map σ
  have p1 : NoPower (σ (FreeGroup.of 1)) := by
    simpa [testElement] using (testElement_noPower 1).map σ
  have p2 : NoPower (σ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) := by
    simpa [testElement] using (testElement_noPower 2).map σ
  have n01 := test_mapped_distinct σ 0 1 (by decide)
  have n02 := test_mapped_distinct σ 0 2 (by decide)
  have n12 := test_mapped_distinct σ 1 2 (by decide)
  have mr := region_of_normalized Mn
  refine ⟨?_, ?_, ?_⟩
  · simpa only [e1] using minimum_length H Hp Hn (σ (FreeGroup.of 1)) p1.1
  · by_contra hh
    have h0 : l (σ (FreeGroup.of 0)) < l (FreeGroup.of 0) := by rw [e0]; linarith
    have h1 : l (σ (FreeGroup.of 1)) < l (FreeGroup.of 0) := by rw [e1]; linarith [mr.2.1]
    have c0 := shortest_class H Hp Hn _ p0 h0
    have c1 := shortest_class H Hp Hn _ p1 h1
    apply n01
    exact c0.trans c1.symm
  · by_contra hh
    have h0 : l (σ (FreeGroup.of 0)) < l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by
      rw [e0]
      linarith [mr.2.2.1]
    have h1 : l (σ (FreeGroup.of 1)) < l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by
      rw [e1]
      linarith [mr.2.1, mr.2.2.1]
    have h2 : l (σ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) <
        l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) := by rw [e2]; linarith
    have c0 := short_class H Hp Hn _ p0 h0
    have c1 := short_class H Hp Hn _ p1 h1
    have c2 := short_class H Hp Hn _ p2 h2
    rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
    all_goals first
      | exact n01 (c0.trans c1.symm)
      | exact n02 (c0.trans c2.symm)
      | exact n12 (c1.trans c2.symm)

theorem normalized_gamma {l : F2 → ℝ} (H : Normalized l) :
    l (FreeGroup.of 0 * FreeGroup.of 1) =
      max (l (FreeGroup.of 0) + l (FreeGroup.of 1))
        (l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹)) := by
  rcases H with ⟨hb, hba, ht | ht⟩
  · rcases ht with ⟨hc, hdc, had⟩
    rw [hc, max_eq_left (by linarith)]
  · rcases ht with ⟨hcd, hac⟩
    rw [hcd, max_eq_right (by linarith)]

theorem eq_of_parameters {l m : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (M : Pseudo m)
    (Mp : ∀ g : F2, g ≠ 1 → 0 < m g) (Mn : Normalized m)
    (e0 : l (FreeGroup.of 0) = m (FreeGroup.of 0))
    (e1 : l (FreeGroup.of 1) = m (FreeGroup.of 1))
    (e2 : l (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = m (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹))
    (e3 : l (FreeGroup.of 0 * FreeGroup.of 1) = m (FreeGroup.of 0 * FreeGroup.of 1)) : l = m := by
  have eF : pairWeight l = pairWeight m := by
    funext x y
    simp only [pairWeight, e0, e1, e2, e3]
  funext g
  obtain ⟨u, W, hc, he⟩ := cyclic_conjugate g
  rw [he, H.2.1, M.2.1]
  have hL := cyclic_word_formula H Hp Hn W hc
  have hM := cyclic_word_formula M Mp Mn W hc
  change 2 * l (FreeGroup.mk W) = U4PairCycle.cycle (pairWeight l) W at hL
  change 2 * m (FreeGroup.mk W) = U4PairCycle.cycle (pairWeight m) W at hM
  rw [eF] at hL
  linarith

theorem normalized_orbit_unique {l m : F2 → ℝ} (H : Pseudo l)
    (Hp : ∀ g : F2, g ≠ 1 → 0 < l g) (Hn : Normalized l) (M : Pseudo m)
    (Mp : ∀ g : F2, g ≠ 1 → 0 < m g) (Mn : Normalized m)
    (σ : F2 ≃* F2) (he : m = l ∘ σ) : l = m := by
  have hLM := normalized_parameters_le H Hp Hn Mn σ he
  have hrev : l = m ∘ σ.symm := by
    funext g
    simpa only [Function.comp_apply, σ.apply_symm_apply] using (congrFun he (σ.symm g)).symm
  have hML := normalized_parameters_le M Mp Mn Hn σ.symm hrev
  have e0 := le_antisymm hLM.2.1 hML.2.1
  have e1 := le_antisymm hLM.1 hML.1
  have e2 := le_antisymm hLM.2.2 hML.2.2
  have e3 : l (FreeGroup.of 0 * FreeGroup.of 1) = m (FreeGroup.of 0 * FreeGroup.of 1) := by
    rw [normalized_gamma Hn, normalized_gamma Mn, e0, e1, e2]
  exact eq_of_parameters H Hp Hn M Mp Mn e0 e1 e2 e3

end U4PseudoLength

namespace U4PseudoLength

namespace Pseudo

variable {G : Type*} [Group G] {l : G → ℝ}

theorem comp (H : Pseudo l) (σ : G ≃* G) : Pseudo (l ∘ σ) := by
  refine ⟨fun g => H.1 (σ g), ?_, ?_, ?_⟩
  · intro g h
    simpa only [Function.comp_apply, map_mul, map_inv] using H.2.1 (σ g) (σ h)
  · intro g h
    simpa only [Function.comp_apply, map_mul, map_inv] using H.2.2.1 (σ g) (σ h)
  · intro g h hg hh
    simpa only [Function.comp_apply, map_mul, map_inv] using H.2.2.2 (σ g) (σ h) hg hh

end Pseudo

def Pure (l : F2 → ℝ) : Prop := Pseudo l ∧ ∀ g : F2, g ≠ 1 → 0 < l g

theorem Pure.comp {l : F2 → ℝ} (H : Pure l) (σ : F2 ≃* F2) : Pure (l ∘ σ) := by
  refine ⟨H.1.comp σ, ?_⟩
  intro g hg
  apply H.2
  intro he
  apply hg
  apply σ.injective
  simpa only [map_one] using he

def fromGenerators (f g : Fin 2 → F2)
    (hgf : ∀ i, FreeGroup.lift g (f i) = FreeGroup.of i)
    (hfg : ∀ i, FreeGroup.lift f (g i) = FreeGroup.of i) : F2 ≃* F2 where
  toFun := FreeGroup.lift f
  invFun := FreeGroup.lift g
  left_inv := by
    have hh : (FreeGroup.lift g).comp (FreeGroup.lift f) = MonoidHom.id F2 := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply] using hgf i
    intro x
    exact DFunLike.congr_fun hh x
  right_inv := by
    have hh : (FreeGroup.lift f).comp (FreeGroup.lift g) = MonoidHom.id F2 := by
      apply FreeGroup.ext_hom
      intro i
      simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, MonoidHom.id_apply] using hfg i
    intro x
    exact DFunLike.congr_fun hh x
  map_mul' := (FreeGroup.lift f).map_mul

theorem fromGenerators_of (f g : Fin 2 → F2)
    (hgf : ∀ i, FreeGroup.lift g (f i) = FreeGroup.of i)
    (hfg : ∀ i, FreeGroup.lift f (g i) = FreeGroup.of i) (i : Fin 2) :
    fromGenerators f g hgf hfg (FreeGroup.of i) = f i := FreeGroup.lift_apply_of

def swapFn (i : Fin 2) : F2 := if i = 0 then FreeGroup.of 1 else FreeGroup.of 0

def invertFn (i : Fin 2) : F2 := if i = 0 then FreeGroup.of 0 else (FreeGroup.of 1)⁻¹

def shearFn (i : Fin 2) : F2 := if i = 0 then FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ else FreeGroup.of 1

def unshearFn (i : Fin 2) : F2 := if i = 0 then FreeGroup.of 0 * FreeGroup.of 1 else FreeGroup.of 1

def swapAut : F2 ≃* F2 := fromGenerators swapFn swapFn
  (by intro i; fin_cases i <;> simp [swapFn])
  (by intro i; fin_cases i <;> simp [swapFn])

def invertAut : F2 ≃* F2 := fromGenerators invertFn invertFn
  (by intro i; fin_cases i <;> simp [invertFn])
  (by intro i; fin_cases i <;> simp [invertFn])

def shearAut : F2 ≃* F2 := fromGenerators shearFn unshearFn
  (by intro i; fin_cases i <;> simp [shearFn, unshearFn])
  (by intro i; fin_cases i <;> simp [shearFn, unshearFn])

theorem swap_a : swapAut (FreeGroup.of 0) = FreeGroup.of 1 := by
  rw [swapAut, fromGenerators_of]
  rfl

theorem swap_b : swapAut (FreeGroup.of 1) = FreeGroup.of 0 := by
  rw [swapAut, fromGenerators_of]
  rfl

theorem invert_a : invertAut (FreeGroup.of 0) = FreeGroup.of 0 := by
  rw [invertAut, fromGenerators_of]
  rfl

theorem invert_b : invertAut (FreeGroup.of 1) = (FreeGroup.of 1)⁻¹ := by
  rw [invertAut, fromGenerators_of]
  rfl

theorem shear_a : shearAut (FreeGroup.of 0) = FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := by
  rw [shearAut, fromGenerators_of]
  rfl

theorem shear_b : shearAut (FreeGroup.of 1) = FreeGroup.of 1 := by
  rw [shearAut, fromGenerators_of]
  rfl

abbrev genA : F2 := FreeGroup.of 0
abbrev genB : F2 := FreeGroup.of 1

def α (l : F2 → ℝ) : ℝ := l genA
def β (l : F2 → ℝ) : ℝ := l genB
def γ (l : F2 → ℝ) : ℝ := l (genA * genB)
def δ (l : F2 → ℝ) : ℝ := l (genA * genB⁻¹)
def κ (l : F2 → ℝ) : ℝ := l (genA * genB * genA⁻¹ * genB⁻¹)
def total (l : F2 → ℝ) : ℝ := α l + β l

theorem swap_values {l : F2 → ℝ} (H : Pseudo l) :
    α (l ∘ swapAut) = β l ∧ β (l ∘ swapAut) = α l ∧
      γ (l ∘ swapAut) = γ l ∧ δ (l ∘ swapAut) = δ l ∧
        κ (l ∘ swapAut) = κ l := by
  simp only [α, β, γ, δ, κ, Function.comp_apply, map_mul, map_inv, genA, genB, swap_a, swap_b]
  refine ⟨by trivial, by trivial, H.swap _ _, ?_, ?_⟩
  · rw [← H.inv_left genA genB, H.swap]
  · calc
      l (genB * genA * genB⁻¹ * genA⁻¹) = l ((genA * genB * genA⁻¹ * genB⁻¹)⁻¹) := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = l (genA * genB * genA⁻¹ * genB⁻¹) := H.inv _

theorem invert_values {l : F2 → ℝ} (H : Pseudo l) :
    α (l ∘ invertAut) = α l ∧ β (l ∘ invertAut) = β l ∧
      γ (l ∘ invertAut) = δ l ∧ δ (l ∘ invertAut) = γ l ∧
        κ (l ∘ invertAut) = κ l := by
  simp only [α, β, γ, δ, κ, Function.comp_apply, map_mul, map_inv, genA, genB,
    invert_a, invert_b, inv_inv]
  refine ⟨by trivial, H.inv _, by trivial, by trivial, ?_⟩
  calc
    l (genA * genB⁻¹ * genA⁻¹ * genB) =
        l (genB⁻¹ * (genA * genB * genA⁻¹ * genB⁻¹)⁻¹ * (genB⁻¹)⁻¹) := by
          congr 1
          group
    _ = l ((genA * genB * genA⁻¹ * genB⁻¹)⁻¹) := H.2.1 _ _
    _ = l (genA * genB * genA⁻¹ * genB⁻¹) := H.inv _

theorem shear_values {l : F2 → ℝ} :
    α (l ∘ shearAut) = δ l ∧ β (l ∘ shearAut) = β l ∧
      γ (l ∘ shearAut) = α l ∧ κ (l ∘ shearAut) = κ l := by
  simp only [α, β, γ, δ, κ, Function.comp_apply, map_mul, map_inv, genA, genB,
    shear_a, shear_b]
  refine ⟨by trivial, by trivial, ?_, ?_⟩ <;> congr 1 <;> group

end U4PseudoLength

namespace U4PseudoLength

theorem positive_values {l : F2 → ℝ} (H : Pure l) :
    0 < α l ∧ 0 < β l ∧ 0 < γ l ∧ 0 < δ l := by
  refine ⟨H.2 _ (FreeGroup.of_ne_one 0), H.2 _ (FreeGroup.of_ne_one 1), ?_, ?_⟩
  · apply H.2
    apply (noPower_of_coord_one 0 (genA * genB) ?_).1
    simp [genA, genB, coord_mul, coord_of]
  · apply H.2
    exact (testElement_noPower 2).1

theorem comm_generators_ne_one : genA * genB * genA⁻¹ * genB⁻¹ ≠ 1 := by decide

theorem kappa_positive {l : F2 → ℝ} (H : Pure l) : 0 < κ l := H.2 _ comm_generators_ne_one

theorem normalized_values (l : F2 → ℝ) :
    Normalized l ↔ 0 < β l ∧ β l ≤ α l ∧
      ((γ l = α l + β l ∧ δ l < γ l ∧ α l ≤ δ l) ∨
        (γ l = δ l ∧ α l + β l ≤ γ l)) := Iff.rfl

def UnorderedNormalized (l : F2 → ℝ) : Prop :=
  (γ l = α l + β l ∧ δ l < γ l ∧ α l ≤ δ l ∧ β l ≤ δ l) ∨
    (γ l = δ l ∧ α l + β l ≤ γ l)

theorem normalizes_of_unordered {l : F2 → ℝ} (H : Pure l) (Hu : UnorderedNormalized l) :
    ∃ σ : F2 ≃* F2, Normalized (l ∘ σ) := by
  have hp := positive_values H
  by_cases ho : β l ≤ α l
  · refine ⟨MulEquiv.refl F2, ?_⟩
    change Normalized l
    rw [normalized_values]
    refine ⟨hp.2.1, ho, ?_⟩
    rcases Hu with ⟨hc, hd, ha, hb⟩ | ht
    · exact Or.inl ⟨hc, hd, ha⟩
    · exact Or.inr ht
  · refine ⟨swapAut, ?_⟩
    have hs := swap_values H.1
    rw [normalized_values, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1]
    refine ⟨hp.1, le_of_lt (lt_of_not_ge ho), ?_⟩
    rcases Hu with ⟨hc, hd, ha, hb⟩ | ⟨hcd, hac⟩
    · exact Or.inl ⟨by linarith, hd, hb⟩
    · exact Or.inr ⟨hcd, by linarith⟩

theorem normalizes_comp {l : F2 → ℝ} (σ : F2 ≃* F2)
    (H : ∃ τ : F2 ≃* F2, Normalized ((l ∘ σ) ∘ τ)) :
    ∃ τ : F2 ≃* F2, Normalized (l ∘ τ) := by
  obtain ⟨τ, ht⟩ := H
  exact ⟨τ.trans σ, ht⟩

theorem normalization_or_difference {l : F2 → ℝ} (H : Pure l)
    (ho : β l ≤ α l) (hi : δ l ≤ γ l) :
    δ l = α l - β l ∨ ∃ σ : F2 ≃* F2, Normalized (l ∘ σ) := by
  have hp := positive_values H
  have h3 := H.1.2.2.2 genA genB hp.1 hp.2.1
  change (γ l = δ l ∧ α l + β l < γ l) ∨ max (γ l) (δ l) = α l + β l at h3
  rcases h3 with h3 | h3
  · right
    exact normalizes_of_unordered H (Or.inr ⟨h3.1, le_of_lt h3.2⟩)
  · rw [max_eq_left hi] at h3
    by_cases he : δ l = α l - β l
    · exact Or.inl he
    right
    by_cases ha : α l ≤ δ l
    · apply normalizes_of_unordered H
      by_cases hd : δ l < γ l
      · exact Or.inl ⟨h3, hd, ha, le_trans ho ha⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · have Hs := H.comp shearAut
      have hs := shear_values (l := l)
      have hps := positive_values Hs
      have h3s := Hs.1.2.2.2 genA genB hps.1 hps.2.1
      change (γ (l ∘ shearAut) = δ (l ∘ shearAut) ∧
          α (l ∘ shearAut) + β (l ∘ shearAut) < γ (l ∘ shearAut)) ∨
        max (γ (l ∘ shearAut)) (δ (l ∘ shearAut)) =
          α (l ∘ shearAut) + β (l ∘ shearAut) at h3s
      rw [hs.1, hs.2.1, hs.2.2.1] at h3s
      by_cases hd : δ l < α l - β l
      · have heq : α l = δ (l ∘ shearAut) := by
          rcases h3s with ht | ht
          · exact ht.1
          · have hh := le_max_left (α l) (δ (l ∘ shearAut))
            linarith
        apply normalizes_comp shearAut
        apply normalizes_of_unordered Hs
        right
        rw [hs.1, hs.2.1, hs.2.2.1]
        exact ⟨heq, by linarith⟩
      · have hlow : α l < δ l + β l := by
          have hx : α l - β l < δ l :=
            lt_of_le_of_ne (le_of_not_gt hd) (Ne.symm he)
          linarith
        have heq : δ (l ∘ shearAut) = δ l + β l := by
          rcases h3s with ht | ht
          · linarith [ht.2]
          · simp only [max_def] at ht
            split_ifs at ht <;> linarith
        apply normalizes_comp shearAut
        apply normalizes_comp invertAut
        apply normalizes_of_unordered (Hs.comp invertAut)
        have ht := invert_values Hs.1
        left
        rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, hs.1, hs.2.1, hs.2.2.1, heq]
        exact ⟨rfl, hlow, le_of_lt (lt_of_not_ge ha), ho⟩

theorem edge_comm_bound {l : F2 → ℝ} (H : Pure l)
    (ho : β l ≤ α l) (hi : δ l ≤ γ l) (he : δ l = α l - β l) : κ l ≤ 2 * α l := by
  have hp := positive_values H
  have h3 := H.1.2.2.2 genA genB hp.1 hp.2.1
  change (γ l = δ l ∧ α l + β l < γ l) ∨ max (γ l) (δ l) = α l + β l at h3
  have hc : γ l = α l + β l := by
    rcases h3 with ht | ht
    · linarith [ht.1, ht.2]
    · simpa only [max_eq_left hi] using ht
  have hq : l (genA⁻¹ * genB) = δ l := H.1.inv_left _ _
  have hpp : 0 < l (genA⁻¹ * genB) := by rw [hq]; exact hp.2.2.2
  have hgg : 0 < l (genA * genB) := hp.2.2.1
  have hA := H.1.2.2.2 (genA * genB) (genA⁻¹ * genB) hgg hpp
  have hcancel : (genA * genB) * (genA⁻¹ * genB)⁻¹ = genA * genA := by group
  have hprod : (genA * genB) * (genA⁻¹ * genB) = genA * genB * genA⁻¹ * genB := by group
  rw [hcancel, hprod, H.1.square, hq] at hA
  change (l (genA * genB * genA⁻¹ * genB) = 2 * α l ∧
      γ l + δ l < l (genA * genB * genA⁻¹ * genB)) ∨
    max (l (genA * genB * genA⁻¹ * genB)) (2 * α l) = γ l + δ l at hA
  have hupper : l (genA * genB * genA⁻¹ * genB) ≤ 2 * α l := by
    rcases hA with ht | ht
    · linarith [ht.1, ht.2]
    · have hh := le_max_left (l (genA * genB * genA⁻¹ * genB)) (2 * α l)
      linarith
  have h2 := H.1.2.2.1 (genA * genB * genA⁻¹) genB
  rw [H.1.2.1] at h2
  change l (genA * genB * genA⁻¹ * genB) = κ l ∨
    max (l (genA * genB * genA⁻¹ * genB)) (κ l) ≤ β l + β l at h2
  rcases h2 with ht | ht
  · linarith
  · have hh := le_trans (le_max_right _ _) ht
    linarith

end U4PseudoLength

namespace U4PseudoLength

theorem order_basis {l : F2 → ℝ} (H : Pseudo l) : ∃ σ : F2 ≃* F2,
    β (l ∘ σ) ≤ α (l ∘ σ) ∧ δ (l ∘ σ) ≤ γ (l ∘ σ) ∧
      total (l ∘ σ) = total l ∧ κ (l ∘ σ) = κ l := by
  have hfirst : ∃ σ : F2 ≃* F2, β (l ∘ σ) ≤ α (l ∘ σ) ∧
      total (l ∘ σ) = total l ∧ κ (l ∘ σ) = κ l := by
    by_cases ho : β l ≤ α l
    · exact ⟨MulEquiv.refl F2, ho, rfl, rfl⟩
    · have hs := swap_values H
      refine ⟨swapAut, ?_, ?_, hs.2.2.2.2⟩
      · rw [hs.1, hs.2.1]
        exact le_of_lt (lt_of_not_ge ho)
      · rw [total, total, hs.1, hs.2.1]
        ring
  obtain ⟨σ, ho, ht, hk⟩ := hfirst
  by_cases hi : δ (l ∘ σ) ≤ γ (l ∘ σ)
  · exact ⟨σ, ho, hi, ht, hk⟩
  · have hv := invert_values (H.comp σ)
    refine ⟨invertAut.trans σ, ?_⟩
    change β ((l ∘ σ) ∘ invertAut) ≤ α ((l ∘ σ) ∘ invertAut) ∧
      δ ((l ∘ σ) ∘ invertAut) ≤ γ ((l ∘ σ) ∘ invertAut) ∧
      total ((l ∘ σ) ∘ invertAut) = total l ∧ κ ((l ∘ σ) ∘ invertAut) = κ l
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]
    refine ⟨ho, le_of_lt (lt_of_not_ge hi), ?_, hk⟩
    rw [total, hv.1, hv.2.1]
    exact ht

theorem forced_difference {l : F2 → ℝ} (H : Pure l)
    (hn : ¬ ∃ σ : F2 ≃* F2, Normalized (l ∘ σ)) (σ : F2 ≃* F2)
    (ho : β (l ∘ σ) ≤ α (l ∘ σ)) (hi : δ (l ∘ σ) ≤ γ (l ∘ σ)) :
    δ (l ∘ σ) = α (l ∘ σ) - β (l ∘ σ) := by
  rcases normalization_or_difference (H.comp σ) ho hi with ht | ht
  · exact ht
  · exact (hn (normalizes_comp σ ht)).elim

def basisSums (l : F2 → ℝ) : Set ℝ :=
  {t | ∃ σ : F2 ≃* F2, κ (l ∘ σ) = κ l ∧ total (l ∘ σ) = t}

theorem basisSums_nonempty (l : F2 → ℝ) : (basisSums l).Nonempty :=
  ⟨total l, MulEquiv.refl F2, rfl, rfl⟩

theorem basisSums_bddBelow {l : F2 → ℝ} (H : Pseudo l) : BddBelow (basisSums l) := by
  refine ⟨0, ?_⟩
  rintro t ⟨σ, hk, ht⟩
  rw [← ht, total, α, β]
  exact add_nonneg (H.1 _) (H.1 _)

theorem inf_le_total {l : F2 → ℝ} (H : Pseudo l) (σ : F2 ≃* F2)
    (hk : κ (l ∘ σ) = κ l) : sInf (basisSums l) ≤ total (l ∘ σ) :=
  csInf_le (basisSums_bddBelow H) ⟨σ, hk, rfl⟩

theorem near_inf_total {l : F2 → ℝ} (H : Pseudo l) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : F2 ≃* F2, κ (l ∘ σ) = κ l ∧ total (l ∘ σ) < sInf (basisSums l) + ε := by
  by_contra hn
  have ht : sInf (basisSums l) + ε ≤ sInf (basisSums l) := by
    apply le_csInf (basisSums_nonempty l)
    rintro t ⟨σ, hk, he⟩
    rw [← he]
    apply le_of_not_gt
    intro hh
    exact hn ⟨σ, hk, hh⟩
  linarith

def sweep (σ : F2 ≃* F2) : ℕ → F2 ≃* F2
  | 0 => σ
  | n + 1 => shearAut.trans (sweep σ n)

theorem sweep_comp_succ (l : F2 → ℝ) (σ : F2 ≃* F2) (n : ℕ) :
    l ∘ sweep σ (n + 1) = (l ∘ sweep σ n) ∘ shearAut := rfl

theorem sweep_basic (l : F2 → ℝ) (σ : F2 ≃* F2) (n : ℕ) :
    β (l ∘ sweep σ n) = β (l ∘ σ) ∧ κ (l ∘ sweep σ n) = κ (l ∘ σ) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [sweep_comp_succ]
    have hv := shear_values (l := l ∘ sweep σ n)
    exact ⟨hv.2.1.trans ih.1, hv.2.2.2.trans ih.2⟩

theorem sweep_order {l : F2 → ℝ} (H : Pure l)
    (hn : ¬ ∃ σ : F2 ≃* F2, Normalized (l ∘ σ)) (σ : F2 ≃* F2)
    (ho : β (l ∘ σ) ≤ α (l ∘ σ)) (hi : δ (l ∘ σ) ≤ γ (l ∘ σ))
    (hsmall : β (l ∘ σ) < κ (l ∘ σ) / 4) (n : ℕ) :
    β (l ∘ sweep σ n) ≤ α (l ∘ sweep σ n) ∧
      δ (l ∘ sweep σ n) ≤ γ (l ∘ sweep σ n) ∧
      α (l ∘ sweep σ n) = α (l ∘ σ) - (n : ℝ) * β (l ∘ σ) := by
  induction n with
  | zero => exact ⟨ho, hi, by simp [sweep]⟩
  | succ n ih =>
    have hd := forced_difference H hn (sweep σ n) ih.1 ih.2.1
    have hb := sweep_basic l σ n
    have hk := edge_comm_bound (H.comp (sweep σ n)) ih.1 ih.2.1 hd
    rw [hb.2] at hk
    have htwo : 2 * β (l ∘ sweep σ n) < α (l ∘ sweep σ n) := by
      rw [hb.1]
      linarith
    have hv := shear_values (l := l ∘ sweep σ n)
    have haN : α (l ∘ sweep σ (n + 1)) = δ (l ∘ sweep σ n) := by
      rw [sweep_comp_succ]
      exact hv.1
    have hbN : β (l ∘ sweep σ (n + 1)) = β (l ∘ sweep σ n) := by
      rw [sweep_comp_succ]
      exact hv.2.1
    have hcN : γ (l ∘ sweep σ (n + 1)) = α (l ∘ sweep σ n) := by
      rw [sweep_comp_succ]
      exact hv.2.2.1
    have hsum : α (l ∘ sweep σ (n + 1)) + β (l ∘ sweep σ (n + 1)) =
        γ (l ∘ sweep σ (n + 1)) := by
      rw [haN, hbN, hcN, hd]
      ring
    have HN := H.comp (sweep σ (n + 1))
    have hpN := positive_values HN
    have h3 := HN.1.2.2.2 genA genB hpN.1 hpN.2.1
    change (γ (l ∘ sweep σ (n + 1)) = δ (l ∘ sweep σ (n + 1)) ∧
        α (l ∘ sweep σ (n + 1)) + β (l ∘ sweep σ (n + 1)) < γ (l ∘ sweep σ (n + 1))) ∨
      max (γ (l ∘ sweep σ (n + 1))) (δ (l ∘ sweep σ (n + 1))) =
        α (l ∘ sweep σ (n + 1)) + β (l ∘ sweep σ (n + 1)) at h3
    refine ⟨?_, ?_, ?_⟩
    · rw [haN, hbN, hd]
      linarith
    · rcases h3 with ht | ht
      · linarith [ht.2]
      · have hh := le_max_right (γ (l ∘ sweep σ (n + 1))) (δ (l ∘ sweep σ (n + 1)))
        linarith
    · rw [haN, hd, ih.2.2, hb.1]
      push_cast
      ring

theorem normalization_exists {l : F2 → ℝ} (H : Pure l) :
    ∃ σ : F2 ≃* F2, Normalized (l ∘ σ) := by
  by_contra hn
  have hκ := kappa_positive H
  obtain ⟨σ, hkσ, hnearσ⟩ := near_inf_total H.1 (κ l / 4) (by positivity)
  obtain ⟨τ, ho, hi, ht, hk⟩ := order_basis (H.1.comp σ)
  let ρ := τ.trans σ
  have hf : l ∘ ρ = (l ∘ σ) ∘ τ := rfl
  have hoρ : β (l ∘ ρ) ≤ α (l ∘ ρ) := by rw [hf]; exact ho
  have hiρ : δ (l ∘ ρ) ≤ γ (l ∘ ρ) := by rw [hf]; exact hi
  have hkρ : κ (l ∘ ρ) = κ l := by rw [hf, hk, hkσ]
  have hnear : total (l ∘ ρ) < sInf (basisSums l) + κ l / 4 := by rw [hf, ht]; exact hnearσ
  have hd := forced_difference H hn ρ hoρ hiρ
  have hs := shear_values (l := l ∘ ρ)
  have hks : κ (l ∘ (shearAut.trans ρ)) = κ l := by
    change κ ((l ∘ ρ) ∘ shearAut) = κ l
    exact hs.2.2.2.trans hkρ
  have hlo := inf_le_total H.1 (shearAut.trans ρ) hks
  have hts : total (l ∘ (shearAut.trans ρ)) = α (l ∘ ρ) := by
    change total ((l ∘ ρ) ∘ shearAut) = α (l ∘ ρ)
    rw [total, hs.1, hs.2.1, hd]
    ring
  rw [hts] at hlo
  have hsmall : β (l ∘ ρ) < κ (l ∘ ρ) / 4 := by
    rw [hkρ]
    change α (l ∘ ρ) + β (l ∘ ρ) < _ at hnear
    linarith
  have hβ : 0 < β (l ∘ ρ) := (positive_values (H.comp ρ)).2.1
  obtain ⟨N, hN⟩ := exists_nat_gt (α (l ∘ ρ) / β (l ∘ ρ))
  have hmul : α (l ∘ ρ) < (N : ℝ) * β (l ∘ ρ) := (div_lt_iff₀ hβ).mp hN
  have heN := (sweep_order H hn ρ hoρ hiρ hsmall N).2.2
  have hpN : 0 < α (l ∘ sweep ρ N) := (positive_values (H.comp (sweep ρ N))).1
  linarith

end U4PseudoLength

namespace U4PseudoLength

theorem normalized_exists_unique {l : F2 → ℝ} (H : Pure l) :
    ∃! m : F2 → ℝ, Pure m ∧ Normalized m ∧ ∃ σ : F2 ≃* F2, m = l ∘ σ := by
  obtain ⟨σ, hσ⟩ := normalization_exists H
  have Hσ := H.comp σ
  refine ⟨l ∘ σ, ⟨Hσ, hσ, σ, rfl⟩, ?_⟩
  intro m hm
  obtain ⟨M, Mn, τ, hτ⟩ := hm
  have he : m = (l ∘ σ) ∘ (τ.trans σ.symm) := by
    funext g
    rw [hτ]
    change l (τ g) = l (σ (σ.symm (τ g)))
    rw [σ.apply_symm_apply]
  exact (normalized_orbit_unique Hσ.1 Hσ.2 hσ M.1 M.2 Mn (τ.trans σ.symm) he).symm

end U4PseudoLength

-- Source: Kamil Orzechowski, arXiv:2504.18108v3, Conjecture 4.8.
-- The intrinsic three-class argument proves uniqueness. The cyclic-word
-- formula and normalizing-basis existence are proved above without tree theory.
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_18108.main := by
  intro l hl
  change U4PseudoLength.Pure l at hl
  change ∃! m : U4PseudoLength.F2 → ℝ,
    U4PseudoLength.Pure m ∧ U4PseudoLength.Normalized m ∧
      ∃ σ : U4PseudoLength.F2 ≃* U4PseudoLength.F2, m = l ∘ σ
  exact U4PseudoLength.normalized_exists_unique hl
