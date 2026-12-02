import OMAStatements.S_arxiv_2106_03782

-- Whole-root refutation of the formal maximal-core predicate.
-- Problem: arxiv-2106.03782
-- Credit: @MattGaiser
-- Statement and definitions: @OriRune, PR #129474.
-- The intended classification by canonical cores remains open.
import Mathlib.ModelTheory.Semantics
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum


/- Auxiliary ingredients for the independently found maximal-core counterexample.
   Nielsen--Schreier is from Mathlib; the short word argument below is ours. -/
namespace D6.RaagFreeCT

lemma free_center_eq_one {α : Type*} [Nontrivial α] (x : FreeGroup α)
    (hx : ∀ y, Commute x y) : x = 1 := by
  classical
  cases hw : x.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw
  | cons a L =>
    obtain ⟨b, hb⟩ := exists_ne a.1
    have hl : (FreeGroup.of b*x).toWord = (b,true)::x.toWord := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append,
        FreeGroup.reduce.cons, FreeGroup.reduce_toWord, hw]
      simp [hb]
    have hs := FreeGroup.toWord_mul_sublist x (FreeGroup.of b)
    rw [(hx (FreeGroup.of b)).eq, hl, FreeGroup.toWord_of] at hs
    have he : (b,true)::x.toWord = x.toWord ++ [(b,true)] :=
      hs.eq_of_length (by simp)
    rw [hw, List.cons_append] at he
    have hh : (b,true) = a := (List.cons.inj he).1
    exact (hb (congrArg Prod.fst hh)).elim

lemma free_commute_of_subsingleton {α : Type*} [Subsingleton α] (x y : FreeGroup α) :
    Commute x y := by
  induction x using FreeGroup.induction_on with
  | C1 => exact Commute.one_left _
  | of a =>
    induction y using FreeGroup.induction_on with
    | C1 => exact Commute.one_right _
    | of b => simpa only [Subsingleton.elim b a] using Commute.refl (FreeGroup.of a)
    | inv_of b ih => exact ih.inv_right
    | mul y z hy hz => exact hy.mul_right hz
  | inv_of a ih => exact ih.inv_left
  | mul x z hx hz => exact hx.mul_left hz

theorem free_commutation_transitive {G : Type*} [Group G] [IsFreeGroup G]
    (x y z : G) (hy : y ≠ 1) (hxy : Commute x y) (hyz : Commute y z) : Commute x z := by
  classical
  let C := Subgroup.centralizer ({y} : Set G)
  let xx : C := ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hxy.eq⟩
  let yy : C := ⟨y, by simp [C, Subgroup.mem_centralizer_singleton_iff]⟩
  let zz : C := ⟨z, Subgroup.mem_centralizer_singleton_iff.mpr hyz.symm.eq⟩
  let e := IsFreeGroup.toFreeGroup C
  by_cases hs : Subsingleton (IsFreeGroup.Generators C)
  · letI := hs
    have h := free_commute_of_subsingleton (e xx) (e zz)
    have h1 : xx*zz = zz*xx := e.injective (by simpa only [map_mul] using h.eq)
    exact congrArg Subtype.val h1
  · letI : Nontrivial (IsFreeGroup.Generators C) := not_subsingleton_iff_nontrivial.mp hs
    have hcent : ∀ w : FreeGroup (IsFreeGroup.Generators C), Commute (e yy) w := by
      intro w
      obtain ⟨c, rfl⟩ := e.surjective w
      have hc : Commute yy c := Subtype.ext
        (Subgroup.mem_centralizer_singleton_iff.mp c.property).symm
      exact hc.map e
    have hyy := free_center_eq_one (e yy) hcent
    have h1 : yy = 1 := e.injective (by simpa only [map_one] using hyy)
    exact (hy (congrArg Subtype.val h1)).elim

end D6.RaagFreeCT



/- Exact core predicates of the statement by @OriRune, PR #129474.
   Our new finite counterexample concerns their maximal-subgraph interpretation. -/

/-!
# Elementary equivalence and cores of right-angled Artin groups

Source: https://arxiv.org/abs/2106.03782, Casals-Ruiz, Kazachkov and de la
Nuez González, Conjecture 1.1. Use the closed-star definition of weak and
redundant vertices (Definitions 7.18 and 7.23). The core is an inclusion-maximal
induced subgraph without redundant vertices. All vertex groups are infinite cyclic.
Credit: @OriRune
-/




namespace D6.RaagCore

open OMA.S_arxiv_2106_03782

def G : SimpleGraph (Fin 5) where
  Adj i j := (i.val=1 ∧ (j.val=0 ∨ j.val=2)) ∨ (j.val=1 ∧ (i.val=0 ∨ i.val=2))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨hi, h⟩ | ⟨hi, h⟩ <;> rcases h with h | h <;> simp_all⟩

def A : Set (Fin 5) := {3,4}

lemma not_redundant_two {V : Type} (H : SimpleGraph V) (v : V)
    (htwo : ∀ a b : V, a ≠ v → b ≠ v → a = b) : ¬ Redundant H v := by
  classical
  rintro ⟨_, W, hW, hwit⟩
  by_cases he : W = ∅
  · subst W
    exact H.irrefl ((hwit v).mp (by simp))
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hall : ∀ w ∈ W, w = u := fun w hw => htwo w u (hW w hw) (hW u hu)
    have hvu : H.Adj v u := (hwit u).mp (fun w hw => Or.inl (hall w hw).symm)
    have hvv : H.Adj v v := (hwit v).mp (fun w hw => Or.inr (by
      rw [hall w hw]; exact hvu.symm))
    exact H.irrefl hvv

lemma pair_noRedundant : NoRedundant G A := by
  intro v
  apply not_redundant_two
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hav hbv
  rcases v with ⟨v, hv⟩
  apply Subtype.ext
  have hv' : v=3 ∨ v=4 := by simpa [A] using hv
  have ha' : a=3 ∨ a=4 := by simpa [A] using ha
  have hb' : b=3 ∨ b=4 := by simpa [A] using hb
  rcases hv' with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> simp_all

lemma pair_isCore : IsCore G A := by
  classical
  refine ⟨pair_noRedundant, ?_⟩
  intro B hAB hB c hc
  by_contra hca
  let x : B := ⟨3, hAB (by simp [A])⟩
  let y : B := ⟨4, hAB (by simp [A])⟩
  let z : B := ⟨c, hc⟩
  have hxy : x ≠ y := by
    intro h
    exact (show (3 : Fin 5) ≠ 4 from by decide) (congrArg Subtype.val h)
  have hzx : z ≠ x := by
    intro h
    apply hca
    have he : c = 3 := congrArg Subtype.val h
    simp [A, he]
  have hzy : z ≠ y := by
    intro h
    apply hca
    have he : c = 4 := congrArg Subtype.val h
    simp [A, he]
  have hxiso (u : B) : ¬ (G.induce B).Adj x u := by simp [G, x]
  have hyiso (u : B) : ¬ (G.induce B).Adj y u := by simp [G, y]
  apply hB x
  constructor
  · refine ⟨{x,y}, ?_, ?_⟩
    · intro w _; exact hxiso w
    · intro u
      constructor
      · intro h
        have hu : u = x := (h x (by simp)).resolve_right (hxiso u)
        have hu' : u = y := (h y (by simp)).resolve_right (hyiso u)
        exact (hxy (hu.symm.trans hu')).elim
      · intro h; exact (hxiso u h).elim
  · refine ⟨{y,z}, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hxy.symm
      · exact hzx
    · intro u
      constructor
      · intro h
        have hu : u = y := (h y (by simp)).resolve_right (hyiso u)
        subst u
        have hz := h z (by simp)
        rcases hz with hz | hz
        · exact (hzy hz.symm).elim
        · exact (hyiso z hz.symm).elim
      · intro h; exact (hxiso u h).elim

lemma empty_two_core : IsCore (⊥ : SimpleGraph (Fin 2)) Set.univ := by
  refine ⟨?_, fun _ _ _ => Set.subset_univ _⟩
  intro v
  apply not_redundant_two
  rintro ⟨a, _⟩ ⟨b, _⟩ hav hbv
  rcases v with ⟨v, hv⟩
  apply Subtype.ext
  fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all

def pairEquiv : A ≃ Fin 2 where
  toFun v := if v.val=3 then 0 else 1
  invFun i := if i=0 then ⟨3, by simp [A]⟩ else ⟨4, by simp [A]⟩
  left_inv := by
    rintro ⟨v, hv⟩
    have h : v=3 ∨ v=4 := by simpa [A] using hv
    rcases h with rfl | rfl <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def pairIso : (G.induce A) ≃g (⊥ : SimpleGraph (Fin 2)) where
  toEquiv := pairEquiv
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have h : a=3 ∨ a=4 := by simpa [A] using ha
    rcases h with rfl | rfl <;> simp [G]

end D6.RaagCore

namespace D6.RaagModel

open OMA.S_arxiv_2106_03782
open FirstOrder FirstOrder.Language

local instance modelGroupStructure (K : Type) [Group K] : groupLanguage.Structure K :=
  groupStructure K

def CT (K : Type) [Group K] : Prop :=
  ∀ x y z : K, y ≠ 1 → Commute x y → Commute y z → Commute x z

abbrev BT := groupLanguage.Term (Empty ⊕ Fin 3)

def bvar (i : Fin 3) : BT := .var (.inr i)
def bone : BT := .func GroupSymbol.one Fin.elim0
def bmul (s t : BT) : BT := .func GroupSymbol.mul ![s,t]

def ctMatrix : groupLanguage.BoundedFormula Empty 3 :=
  ((BoundedFormula.equal (bvar 1) bone).not).imp
    ((BoundedFormula.equal (bmul (bvar 0) (bvar 1)) (bmul (bvar 1) (bvar 0))).imp
      ((BoundedFormula.equal (bmul (bvar 1) (bvar 2)) (bmul (bvar 2) (bvar 1))).imp
        (BoundedFormula.equal (bmul (bvar 0) (bvar 2)) (bmul (bvar 2) (bvar 0)))))

def ctSentence : groupLanguage.Sentence := ctMatrix.alls

lemma realize_ct_iff (K : Type) [Group K] :
    K ⊨ ctSentence ↔ CT K := by
  change ctMatrix.alls.Realize (default : Empty → K) ↔ CT K
  rw [BoundedFormula.realize_alls]
  change (∀ v : Fin 3 → K, v 1 ≠ 1 → v 0*v 1 = v 1*v 0 →
    v 1*v 2 = v 2*v 1 → v 0*v 2 = v 2*v 0) ↔ CT K
  constructor
  · intro h x y z hy hxy hyz
    exact h ![x,y,z] hy hxy hyz
  · intro h v
    exact h (v 0) (v 1) (v 2)

noncomputable def emptyEquiv : RAAG (⊥ : SimpleGraph (Fin 2)) ≃* FreeGroup (Fin 2) := by
  have hr : relators (⊥ : SimpleGraph (Fin 2)) = ∅ := by
    ext w
    simp [relators]
  change (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
    (relators (⊥ : SimpleGraph (Fin 2)))) ≃* FreeGroup (Fin 2)
  have heq : Subgroup.normalClosure (relators (⊥ : SimpleGraph (Fin 2))) = ⊥ := by
    rw [hr, Subgroup.normalClosure_empty]
  exact (QuotientGroup.quotientMulEquivOfEq heq).trans QuotientGroup.quotientBot

lemma ct_empty : CT (RAAG (⊥ : SimpleGraph (Fin 2))) := by
  letI : IsFreeGroup (RAAG (⊥ : SimpleGraph (Fin 2))) :=
    IsFreeGroup.ofMulEquiv emptyEquiv.symm
  exact D6.RaagFreeCT.free_commutation_transitive

lemma adjacent_commute {V : Type} (H : SimpleGraph V) (u v : V) (huv : H.Adj u v) :
    Commute (PresentedGroup.of u : RAAG H) (PresentedGroup.of v : RAAG H) := by
  have h := PresentedGroup.one_of_mem (rels := relators H)
    (show FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹
      ∈ relators H from ⟨u,v,huv,rfl⟩)
  have hh : (PresentedGroup.of u : RAAG H) * PresentedGroup.of v *
      (PresentedGroup.of u)⁻¹ * (PresentedGroup.of v)⁻¹ = 1 := by
    simpa only [PresentedGroup.of, map_mul, map_inv] using h
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hh)

def centerMap (i : Fin 5) : FreeGroup Unit := if i.val=1 then FreeGroup.of () else 1

noncomputable def centerHom : RAAG D6.RaagCore.G →* FreeGroup Unit :=
  PresentedGroup.toGroup (f := centerMap) (by
    rintro w ⟨u,v,_,rfl⟩
    fin_cases u <;> fin_cases v <;> simp [centerMap, mul_assoc])

def leafMap (i : Fin 5) : FreeGroup Bool :=
  if i.val=0 then FreeGroup.of false else if i.val=2 then FreeGroup.of true else 1

noncomputable def leafHom : RAAG D6.RaagCore.G →* FreeGroup Bool :=
  PresentedGroup.toGroup (f := leafMap) (by
    rintro w ⟨u,v,h,rfl⟩
    fin_cases u <;> fin_cases v <;> simp_all [D6.RaagCore.G, leafMap, mul_assoc])

lemma not_ct_path_isolates : ¬ CT (RAAG D6.RaagCore.G) := by
  intro hct
  have hy : (PresentedGroup.of (1 : Fin 5) : RAAG D6.RaagCore.G) ≠ 1 := by
    intro hz
    have h := congrArg centerHom hz
    simpa [centerHom, centerMap] using h
  have hbad : ¬ Commute (PresentedGroup.of (0 : Fin 5) : RAAG D6.RaagCore.G)
      (PresentedGroup.of (2 : Fin 5) : RAAG D6.RaagCore.G) := by
    intro h
    have hh := h.map leafHom
    have he : FreeGroup.of false * FreeGroup.of true =
        FreeGroup.of true * FreeGroup.of false := by
      simpa [leafHom, leafMap] using hh.eq
    have hne : FreeGroup.of false * FreeGroup.of true ≠
        FreeGroup.of true * FreeGroup.of false := by decide
    exact hne he
  apply hbad
  exact hct _ _ _ hy (adjacent_commute _ _ _ (by simp [D6.RaagCore.G]))
    (adjacent_commute _ _ _ (by simp [D6.RaagCore.G]))

lemma not_elementarily_equivalent :
    ¬ FirstOrder.Language.ElementarilyEquivalent groupLanguage
      (RAAG D6.RaagCore.G) (RAAG (⊥ : SimpleGraph (Fin 2))) := by
  intro h
  have hE : RAAG (⊥ : SimpleGraph (Fin 2)) ⊨ ctSentence := (realize_ct_iff _).mpr ct_empty
  have hG : RAAG D6.RaagCore.G ⊨ ctSentence := (h.realize_sentence ctSentence).mpr hE
  exact not_ct_path_isolates ((realize_ct_iff _).mp hG)

end D6.RaagModel



namespace D6.RaagModel
open OMA.S_arxiv_2106_03782
local instance rootGroupStructure (K : Type) [Group K] : groupLanguage.Structure K := groupStructure K

theorem counterexample : ¬ (∀ (V W : Type) [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    FirstOrder.Language.ElementarilyEquivalent groupLanguage (RAAG G) (RAAG H) ↔
      ∃ (A : Set V) (B : Set W), IsCore G A ∧ IsCore H B ∧
        Nonempty ((G.induce A) ≃g (H.induce B))) := by
  intro h
  have hc : ∃ (A : Set (Fin 5)) (B : Set (Fin 2)),
      IsCore D6.RaagCore.G A ∧ IsCore (⊥ : SimpleGraph (Fin 2)) B ∧
        Nonempty ((D6.RaagCore.G.induce A) ≃g ((⊥ : SimpleGraph (Fin 2)).induce B)) :=
    ⟨D6.RaagCore.A, Set.univ, D6.RaagCore.pair_isCore, D6.RaagCore.empty_two_core,
      ⟨D6.RaagCore.pairIso.trans (SimpleGraph.induceUnivIso (⊥ : SimpleGraph (Fin 2))).symm⟩⟩
  exact not_elementarily_equivalent ((h (Fin 5) (Fin 2) D6.RaagCore.G ⊥).mpr hc)
end D6.RaagModel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) :=
  D6.RaagModel.counterexample
