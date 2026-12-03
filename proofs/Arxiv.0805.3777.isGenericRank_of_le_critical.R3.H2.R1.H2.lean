import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1

/-
An explicit sparse-conic frame and a first-order Cauchy repair.
Uses: @mattdorman #130198 and #18795 for the conic assembly and
first-order injective-pencil theorem. The construction below is original
to this submission; details and bibliographic credits are in the PR body.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin



namespace U1ConicNodes
abbrev J (k : Nat) := Fin (k+3)
abbrev G (k : Nat) := Option (J k)
abbrev S (k : Nat) := Fin (k+2)
abbrev B (k : Nat) := (G k × J k) ⊕ S k

def idx (k : Nat) : G k → Nat := Option.elim' (k+3) Fin.val

def perm (k : Nat) : G k → J k ≃ J k
  | none => Equiv.refl _
  | some i => if i=0 then Equiv.swap 0 1 else
      (Equiv.swap 0 2).trans (Equiv.swap ((Equiv.swap 0 2) i) 1)

def long (k : Nat) (g : G k) (j : J k) : Nat :=
  (perm k g j).val*(k+5)+idx k g+1

def short (k : Nat) (a : S k) : Nat := (a.val+1)*(k+5)
def node (k : Nat) : B k → Nat := Sum.elim (fun p => long k p.1 p.2) (short k)

lemma idx_le (k : Nat) (g : G k) : idx k g ≤ k+3 := by
  cases g with
  | none => exact le_rfl
  | some i => exact i.isLt.le

lemma idx_injective (k : Nat) : Function.Injective (idx k) := by
  intro g h same
  cases g with
  | none => cases h with
    | none => rfl
    | some j => have := j.isLt; simp [idx] at same; omega
  | some i => cases h with
    | none => have := i.isLt; simp [idx] at same; omega
    | some j => congr 1; exact Fin.ext same

lemma perm_pivot (k : Nat) (i : J k) : perm k (some i) i = 1 := by
  by_cases hit : i=0
  · subst i
    simp [perm]
  · simp only [perm,if_neg hit,Equiv.trans_apply,Equiv.swap_apply_left]

lemma perm_zero (k : Nat) (i : J k) : perm k (some i) 0 = if i=0 then 1 else 2 := by
  by_cases hit : i=0
  · subst i
    simp [perm]
  · have ne : (Equiv.swap (0 : J k) 2) i ≠ 2 := by
      simpa only [Equiv.swap_apply_left] using (Equiv.swap (0 : J k) 2).injective.ne hit
    rw [if_neg hit]
    simp only [perm,if_neg hit,Equiv.trans_apply,Equiv.swap_apply_left]
    apply Equiv.swap_apply_of_ne_of_ne ne.symm
    have h2 : 2 < k+3 := by omega
    norm_num [Fin.ext_iff,Nat.mod_eq_of_lt h2]

lemma long_mod (k : Nat) (g : G k) (j : J k) :
    long k g j % (k+5)=idx k g+1 := by
  have lo : idx k g+1<k+5 := by have := idx_le k g; omega
  dsimp only [long]
  rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt lo]

lemma long_pos (k : Nat) (g : G k) (j : J k) : 0 < long k g j := by
  dsimp [long]
  omega

lemma long_ne_short (k : Nat) (g : G k) (j : J k) (a : S k) :
    long k g j ≠ short k a := by
  intro same
  have mm := congrArg (· % (k+5)) same
  rw [long_mod] at mm
  simp [short] at mm

lemma node_injective (k : Nat) : Function.Injective (node k) := by
  intro x y same
  cases x with
  | inl x => cases y with
    | inl y =>
      have mm := congrArg (· % (k+5)) same
      change long k x.1 x.2 % (k+5)=long k y.1 y.2 % (k+5) at mm
      rw [long_mod,long_mod] at mm
      have gg : x.1=y.1 := idx_injective k (by omega)
      rcases x with ⟨g,i⟩
      rcases y with ⟨h,j⟩
      dsimp only at gg
      subst h
      have ij : (perm k g i).val=(perm k g j).val := by
        change long k g i=long k g j at same
        dsimp [long] at same
        nlinarith
      exact congrArg Sum.inl (Prod.ext rfl ((perm k g).injective (Fin.ext ij)))
    | inr a => exact False.elim (long_ne_short k x.1 x.2 a same)
  | inr a => cases y with
    | inl y => exact False.elim (long_ne_short k y.1 y.2 a same.symm)
    | inr b =>
      have raw : a.val=b.val := by
        change short k a=short k b at same
        dsimp [short] at same
        nlinarith
      exact congrArg Sum.inr (Fin.ext raw)

lemma short_injective (k : Nat) : Function.Injective (short k) := by
  intro a b eq
  exact Sum.inr.inj (node_injective k (show node k (.inr a)=node k (.inr b) from eq))

lemma long_injective (k : Nat) (g : G k) : Function.Injective (long k g) := by
  intro a b eq
  exact (Prod.mk.inj (Sum.inl.inj (node_injective k (show node k (.inl (g,a))=node k (.inl (g,b)) from eq)))).2

lemma used_zero_bounds (k : Nat) (i : J k) :
    k+5 < long k (some i) 0 ∧ long k (some i) 0 < 3*(k+5) := by
  have hi := i.isLt
  dsimp only [long,idx,Option.elim']
  rw [perm_zero]
  have h1 : 1 < k+3 := by omega
  have h2 : 2 < k+3 := by omega
  split_ifs <;> norm_num [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] <;> omega

lemma rank_side (k : Nat) (g : G k) (j : J k) (a : S k) :
    (perm k g j).val ≤ a.val → long k g j < short k a := by
  intro le
  have off := idx_le k g
  have inc := Nat.mul_le_mul_right (k+5) le
  dsimp [long,short]
  rw [Nat.add_mul,Nat.one_mul]
  omega

lemma rank_above (k : Nat) (g : G k) (j : J k) (a : S k) :
    a.val < (perm k g j).val → short k a < long k g j := by
  intro lt
  have inc := Nat.mul_le_mul_right (k+5) (show a.val+1 ≤ (perm k g j).val by omega)
  dsimp [long,short]
  omega

end U1ConicNodes

namespace U1Barycentric
open scoped BigOperators
open Polynomial
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def nodal (t : I → K) (x : K) : K := ∏ i, (x - t i)
def denom (t : I → K) (i : I) : K := ∏ j ∈ Finset.univ.erase i, (t i - t j)
def weight (t : I → K) (P : K[X]) (i : I) : K := P.eval (t i) / denom t i

lemma denom_ne_zero (t : I → K) (inj : Function.Injective t) (i : I) : denom t i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (inj.ne (Finset.mem_erase.mp hj).1.symm)

lemma nodal_ne_zero (t : I → K) (x : K) (apart : ∀ i, x ≠ t i) : nodal t x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (apart i))

lemma nodal_factor (t : I → K) (x : K) (i : I) :
    nodal t x = (x - t i) * ∏ j ∈ Finset.univ.erase i, (x - t j) := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

lemma interpolate_eval (t : I → K) (inj : Function.Injective t) (P : K[X])
    (deg : P.degree < Fintype.card I) (x : K) :
    P.eval x = ∑ i, weight t P i * ∏ j ∈ Finset.univ.erase i, (x - t j) := by
  have e := Lagrange.eq_interpolate (s := Finset.univ) (v := t)
    (f := P) (by intro i _ j _ h; exact inj h) (by simpa using deg)
  conv_lhs => rw [e]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X, eval_C]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, weight, denom, div_eq_mul_inv]
  ring

lemma partial_fractions (t : I → K) (inj : Function.Injective t) (P : K[X])
    (deg : P.degree < Fintype.card I) (x : K) (apart : ∀ i, x ≠ t i) :
    ∑ i, weight t P i / (x - t i) = P.eval x / nodal t x := by
  apply (eq_div_iff (nodal_ne_zero t x apart)).mpr
  rw [Finset.sum_mul, interpolate_eval t inj P deg]
  apply Finset.sum_congr rfl
  intro i _
  rw [nodal_factor t x i]
  field_simp [sub_ne_zero.mpr (apart i)]

lemma weight_sum (t : I → K) (inj : Function.Injective t) (P : K[X])
    (deg : P.degree < Fintype.card I) :
    (∑ i, weight t P i) = P.coeff (Fintype.card I - 1) := by
  exact (Lagrange.coeff_eq_sum (s := Finset.univ) (v := t)
    (by intro i _ j _ h; exact inj h) (by simpa using deg)).symm

lemma sum_quotient_zero (t : I → K) (inj : Function.Injective t) (P : K[X])
    (deg : P.degree < Fintype.card I) (x : K) (apart : ∀ i, x ≠ t i)
    (root : P.eval x = 0) : (∑ i, weight t P i / (x - t i)) = 0 := by
  rw [partial_fractions t inj P deg x apart, root, zero_div]

end U1Barycentric
namespace U1Barycentric
open scoped BigOperators
open Polynomial

lemma denom_full {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (t : I → K) (i : I) :
    denom t i = ∏ j, if j=i then 1 else t i-t j := by
  symm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [eq_self,ite_true,one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  rw [if_neg (Finset.mem_erase.mp hj).1]

lemma denom_perm {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (t : I → K) (e : I ≃ I) (i : I) :
    denom (fun j => t (e j)) i = denom t (e i) := by
  rw [denom_full,denom_full]
  calc
    _ = ∏ j,if e j=e i then 1 else t (e i)-t (e j) := by simp only [e.injective.eq_iff]
    _ = _ := e.prod_comp (fun j => if j=e i then 1 else t (e i)-t j)

lemma denom_skip {K : Type*} [Field K] {n : Nat} (t : Fin (n+1) → K) (i : Fin (n+1)) :
    denom t i = Finset.univ.prod (fun a : Fin n => t i-t (i.succAbove a)) := by
  rw [denom_full,Fin.prod_univ_succAbove _ i]
  simp only [eq_self,ite_true,one_mul,Fin.succAbove_ne,ite_false]

lemma positive_interlaced {n : Nat} (t : Fin (n+1) → ℝ) (s : Fin n → ℝ)
    (mono : StrictMono t) (inter : ∀ a : Fin n,t a.castSucc < s a ∧ s a < t a.succ)
    (i : Fin (n+1)) :
    0 < (Finset.univ.prod (fun a : Fin n => t i-s a))/denom t i := by
  rw [denom_skip,← Finset.prod_div_distrib]
  apply Finset.prod_pos
  intro a _
  by_cases low : a.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ low]
    have high : a.succ ≤ i := by change a.val+1 ≤ i.val; exact low
    have num : 0 < t i-s a := by linarith [(inter a).2,mono.monotone high]
    have den : 0 < t i-t a.castSucc := sub_pos.mpr (mono low)
    exact div_pos num den
  · have hi : i ≤ a.castSucc := le_of_not_gt low
    rw [Fin.succAbove_of_le_castSucc _ _ hi]
    have num : t i-s a < 0 := by linarith [(inter a).1,mono.monotone hi]
    have den : t i-t a.succ < 0 := sub_neg.mpr (mono (lt_of_le_of_lt hi a.castSucc_lt_succ))
    exact div_pos_of_neg_of_neg num den

end U1Barycentric
namespace U1CauchyKernel
open scoped BigOperators
open Polynomial
variable {K I S : Type*} [Field K] [Fintype I] [Fintype S] [DecidableEq I]

noncomputable def num (t v : I → K) : K[X] := ∑ i, C (v i) * ∏ j ∈ Finset.univ.erase i, (X + C (t j))
noncomputable def roots (s : S → K) : K[X] := ∏ a, (X - C (s a))

lemma erased_monic (t : I → K) (i : I) :
    (∏ j ∈ Finset.univ.erase i, (X+C (t j))).Monic := by
  apply monic_prod_of_monic
  intro j _
  exact monic_X_add_C _

lemma erased_degree (t : I → K) (i : I) :
    (∏ j ∈ Finset.univ.erase i, (X+C (t j))).natDegree = Fintype.card I - 1 := by
  simpa [sub_neg_eq_add] using
    (natDegree_finsetProd_X_sub_C_eq_card (Finset.univ.erase i) (fun j => -t j))

lemma num_residue (t v : I → K) (i : I) :
    (num t v).eval (-t i) = v i * U1Barycentric.denom (fun j => -t j) i := by
  classical
  simp only [num, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  rw [Finset.sum_eq_single i]
  · congr 1
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [U1Barycentric.denom]
    ring
  · intro j _ hji
    have hp : i ∈ Finset.univ.erase j := by simp [hji.symm]
    rw [Finset.prod_eq_zero hp (by ring)]
    exact mul_zero _
  · simp

lemma num_eval (t v : I → K) (x : K) (apart : ∀ i,x+t i≠0) :
    (num t v).eval x = (∑ i,v i/(x+t i)) * ∏ i,(x+t i) := by
  simp only [num, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp [apart i]

lemma num_degree (t v : I → K) : (num t v).natDegree ≤ Fintype.card I - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (erased_degree t i).le

lemma num_top (t v : I → K) :
    (num t v).coeff (Fintype.card I-1) = ∑ i,v i := by
  simp only [num, finsetSum_coeff, coeff_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← erased_degree t i, (erased_monic t i).coeff_natDegree, mul_one]

lemma short_kernel (t : I → K) (s : S → K) (v : I → K)
    (size : Fintype.card I = Fintype.card S + 2)
    (ti : Function.Injective t) (si : Function.Injective s)
    (apart : ∀ a i,s a+t i≠0)
    (mass : (∑ i,v i)=0) (pole : ∀ a,(∑ i,v i/(s a+t i))=0) :
    ∃ c : K, ∀ i,v i = c * (roots s).eval (-t i) / U1Barycentric.denom (fun j => -t j) i := by
  classical
  let P := num t v
  have degree : P.natDegree ≤ Fintype.card S := by
    by_cases hz : P=0
    · simp [hz]
    have bd : P.natDegree ≤ Fintype.card I-1 := num_degree t v
    have top : P.coeff (Fintype.card I-1)=0 := (num_top t v).trans mass
    have ne : P.natDegree ≠ Fintype.card I-1 := by
      intro e
      exact (leadingCoeff_ne_zero.mpr hz) (by rw [leadingCoeff,e,top])
    omega
  have vanishes (a : S) : P.eval (s a)=0 := by
    rw [show P=num t v from rfl, num_eval t v (s a) (apart a), pole a, zero_mul]
  have divides : roots s ∣ P := by
    exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C si)
      (fun a => dvd_iff_isRoot.mpr (vanishes a))
  have fact : P=C P.leadingCoeff * roots s :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (monic_prod_X_sub_C s _) divides (by simpa [roots] using degree)
  refine ⟨P.leadingCoeff,?_⟩
  intro i
  have hn := U1Barycentric.denom_ne_zero (fun j => -t j) (neg_injective.comp ti) i
  apply (eq_div_iff hn).mpr
  rw [← num_residue t v i]
  change P.eval (-t i)=_
  conv_lhs => rw [fact]
  rw [eval_mul, eval_C]

lemma short_resolvent (t : I → K) (s : S → K) (v : I → K)
    (size : Fintype.card I = Fintype.card S + 2)
    (ti : Function.Injective t) (si : Function.Injective s)
    (apart : ∀ a i,s a+t i≠0)
    (mass : (∑ i,v i)=0) (pole : ∀ a,(∑ i,v i/(s a+t i))=0) :
    ∃ c : K, (∀ i,v i = c * (roots s).eval (-t i) / U1Barycentric.denom (fun j => -t j) i) ∧
      ∀ x : K,(∀ i,x+t i≠0) →
        (∑ i,v i/(x+t i))=c*(roots s).eval x/(∏ i,(x+t i)) := by
  obtain ⟨c,hc⟩ := short_kernel t s v size ti si apart mass pole
  refine ⟨c,hc,?_⟩
  intro x hx
  have dg : (roots s).degree < Fintype.card I := by
    apply lt_of_le_of_lt degree_le_natDegree
    have nd : (roots s).natDegree=Fintype.card S := by simp [roots]
    rw [nd]
    exact_mod_cast (show Fintype.card S < Fintype.card I by omega)
  have id := U1Barycentric.partial_fractions (fun i => -t i) (neg_injective.comp ti)
    (roots s) dg x (fun i e => hx i (by rw [e]; ring))
  simp only [U1Barycentric.nodal, sub_neg_eq_add] at id
  calc
    _ = c*(∑ i,U1Barycentric.weight (fun i => -t i) (roots s) i/(x+t i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc]
      simp only [U1Barycentric.weight, div_eq_mul_inv]
      ring
    _ = c*((roots s).eval x/(∏ i,(x+t i))) := congrArg (c*·) id
    _ = _ := by ring

end U1CauchyKernel
namespace U1Barycentric
open scoped BigOperators
open Polynomial
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

lemma monic_partial (t : I → K) (inj : Function.Injective t) (P : K[X])
    (monic : P.Monic) (size : P.natDegree=Fintype.card I)
    (x : K) (apart : ∀ i,x+t i≠0) :
    P.eval x/(∏ i,(x+t i)) = 1 +
      ∑ i, (P.eval (-t i)/denom (fun j => -t j) i)/(x+t i) := by
  classical
  let A : K[X] := ∏ i,(X-C (-t i))
  have am : A.Monic := monic_prod_X_sub_C _ _
  have ad : A.natDegree=Fintype.card I := by
    dsimp only [A]
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]
  have deg : (P-A).degree < Fintype.card I := by
    have same : P.degree=A.degree := by
      rw [degree_eq_natDegree monic.ne_zero,degree_eq_natDegree am.ne_zero,size,ad]
    have low := degree_sub_lt_left same monic.ne_zero (by rw [monic.leadingCoeff,am.leadingCoeff])
    simpa only [degree_eq_natDegree monic.ne_zero,size] using low
  have az (i : I) : A.eval (-t i)=0 := by
    simp only [A,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have id := partial_fractions (fun i => -t i) (neg_injective.comp inj) (P-A) deg x
    (fun i e => apart i (by rw [e]; ring))
  simp only [weight,eval_sub,az,sub_zero,sub_neg_eq_add,nodal,A,eval_prod,eval_X,eval_C] at id
  have ne : (∏ i,(x+t i))≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => apart i)
  rw [id]
  field_simp [ne]
  ring

lemma functional (t : I → K) (inj : Function.Injective t) (P : K[X])
    (monic : P.Monic) (size : P.natDegree=Fintype.card I)
    {B : Type*} [Fintype B] (x v : B → K)
    (apart : ∀ b i,x b+t i≠0) (mass : (∑ b,v b)=0) :
    (∑ b,v b*(P.eval (x b)/(∏ i,(x b+t i)))) =
      ∑ i,(P.eval (-t i)/denom (fun j => -t j) i)*(∑ b,v b/(x b+t i)) := by
  simp_rw [monic_partial t inj P monic size _ (apart _),mul_add,mul_one,Finset.mul_sum]
  rw [Finset.sum_add_distrib,mass,zero_add,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  ring

end U1Barycentric
namespace U1ConicScalar
open scoped BigOperators
open Polynomial
variable {K G J S : Type*} [Field K] [Fintype G] [Fintype J] [Fintype S]
variable [DecidableEq G] [DecidableEq J]

noncomputable def outside (t : G → J → K) (l : G) (k : J) : K[X] :=
  ∏ g ∈ Finset.univ.erase l,(X-C (t g k))

def plus (t : J → K) (x : K) : K := ∏ j,(x+t j)
noncomputable def rat (t : G → J → K) (l : G) (k : J) (x : K) : K :=
  (outside t l k).eval x/plus (t l) x
noncomputable def coeff (t : G → J → K) (l : G) (k j : J) : K :=
  (outside t l k).eval (-t l j)/U1Barycentric.denom (fun s => -t l s) j

def q (t : G → J → K) (s : S → K) (factor : J → S → K) (k : J) (a : S) : K :=
  factor k a/(∏ g,(s a-t g k))

lemma outside_monic (t : G → J → K) (l : G) (k : J) : (outside t l k).Monic := by
  apply monic_prod_of_monic
  intro g _
  exact monic_X_sub_C _

lemma outside_degree (t : G → J → K) (l : G) (k : J)
    (size : Fintype.card G=Fintype.card J+1) :
    (outside t l k).natDegree=Fintype.card J := by
  dsimp only [outside]
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ,size]
  omega

lemma outside_at (t : G → J → K) (l g : G) (k : J) (ne : g≠l) :
    (outside t l k).eval (t g k)=0 := by
  simp only [outside,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_eq_zero (by simp [ne]) (sub_self _)

lemma rat_expansion (t : G → J → K) (l : G) (k : J)
    (size : Fintype.card G=Fintype.card J+1) (inj : Function.Injective (t l))
    (x : K) (apart : ∀ j,x+t l j≠0) :
    rat t l k x = 1+∑ j,coeff t l k j/(x+t l j) := by
  exact U1Barycentric.monic_partial (t l) inj (outside t l k)
    (outside_monic t l k) (outside_degree t l k size) x apart

lemma compatibility (t : G → J → K) (s : S → K) (Q : J → S → K)
    (size : Fintype.card G=Fintype.card J+1) (l : G) (k : J)
    (inj : Function.Injective (t l))
    (ap : ∀ g j,t g k+t l j≠0) (sp : ∀ a j,s a+t l j≠0)
    (v : G → K) (w : S → K) (E : J → K)
    (mass : (∑ g,v g)+(∑ a,Q k a*w a)=0)
    (poles : ∀ j,(∑ g,v g/(t g k+t l j))+(∑ a,Q k a*w a/(s a+t l j))=E j) :
    v l*rat t l k (t l k) + (∑ a,Q k a*w a*rat t l k (s a)) =
      ∑ j,coeff t l k j*E j := by
  let x : G ⊕ S → K := Sum.elim (fun g => t g k) s
  let f : G ⊕ S → K := Sum.elim v (fun a => Q k a*w a)
  have h := U1Barycentric.functional (t l) inj (outside t l k) (outside_monic t l k)
    (outside_degree t l k size) x f
    (by rintro (g|a) j; exact ap g j; exact sp a j)
    (by simpa only [Fintype.sum_sum_type,x,f,Sum.elim_inl,Sum.elim_inr] using mass)
  change (∑ b,f b*rat t l k (x b)) = ∑ j,coeff t l k j*(∑ b,f b/(x b+t l j)) at h
  simp only [Fintype.sum_sum_type,x,f,Sum.elim_inl,Sum.elim_inr,poles] at h
  rw [Finset.sum_eq_single l] at h
  · exact h
  · intro g _ ne
    simp only [rat,outside_at t l g k ne,zero_div,mul_zero]
  · simp

lemma q_rat (t : G → J → K) (s : S → K) (factor : J → S → K)
    (l : G) (k : J) (a : S)
    (apart : ∀ g,s a≠t g k) (pole : ∀ j,s a+t l j≠0) :
    q t s factor k a*rat t l k (s a) =
      factor k a/(s a-t l k)/plus (t l) (s a) := by
  have out : (outside t l k).eval (s a) = ∏ g ∈ Finset.univ.erase l,(s a-t g k) := by
    simp only [outside,eval_prod,eval_sub,eval_X,eval_C]
  have onz : (outside t l k).eval (s a)≠0 := by
    rw [out]
    exact Finset.prod_ne_zero_iff.mpr (fun g _ => sub_ne_zero.mpr (apart g))
  have pnz : plus (t l) (s a)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pole j)
  have factorization : (∏ g,(s a-t g k))=(s a-t l k)*(outside t l k).eval (s a) := by
    rw [out]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  dsimp only [q,rat]
  rw [factorization]
  field_simp [onz,pnz,sub_ne_zero.mpr (apart l)]

end U1ConicScalar
namespace U1Barycentric
open scoped BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

lemma denom_neg (t : I → K) (i : I) :
    denom (fun j => -t j) i = (-1:K)^(Fintype.card I-1)*denom t i := by
  unfold denom
  simp_rw [show ∀ j,-t i-(-t j)=-(t i-t j) from fun j => by ring]
  rw [Finset.prod_neg,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]

lemma nodal_neg (t : I → K) (x : K) :
    nodal t (-x)=(-1:K)^Fintype.card I*(∏ i,(x+t i)) := by
  unfold nodal
  simp_rw [show ∀ j,-x-t j=-(x+t j) from fun j => by ring]
  rw [Finset.prod_neg,Finset.card_univ]

end U1Barycentric

namespace U1ConicScalar
open scoped BigOperators
open Polynomial
variable {K G J S : Type*} [Field K] [Fintype G] [Fintype J] [Fintype S]
variable [DecidableEq G] [DecidableEq J]

lemma outside_neg (t : G → J → K) (l : G) (k : J) (x : K) :
    (outside t l k).eval (-x)=(-1:K)^(Fintype.card G-1)*(∏ g ∈ Finset.univ.erase l,(x+t g k)) := by
  simp only [outside,eval_prod,eval_sub,eval_X,eval_C]
  simp_rw [show ∀ g,-x-t g k=-(x+t g k) from fun g => by ring]
  rw [Finset.prod_neg,Finset.card_erase_of_mem (Finset.mem_univ l),Finset.card_univ]

lemma coeff_resolvent (t : G → J → K) (l : G) (k j : J) (P : K[X])
    (size : Fintype.card G=Fintype.card J+1) (inj : Function.Injective (t l))
    (pole : ∀ g,t l j+t g k≠0) :
    coeff t l k j * (P.eval (t l j)/(∏ g,(t l j+t g k))) =
      -(U1Barycentric.weight (t l) P j)/(t l j+t l k) := by
  let sig : K := (-1:K)^(Fintype.card J-1)
  have cp : Fintype.card J=Fintype.card J-1+1 := by
    have pos := Fintype.card_pos_iff.mpr (Nonempty.intro j)
    omega
  have sn : sig≠0 := pow_ne_zero _ (by norm_num)
  have hn := U1Barycentric.denom_ne_zero (t l) inj j
  have on : (∏ g ∈ Finset.univ.erase l,(t l j+t g k))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun g _ => pole g)
  have factor : (∏ g,(t l j+t g k))=(t l j+t l k)*(∏ g ∈ Finset.univ.erase l,(t l j+t g k)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
  have poweq : (-1:K)^(Fintype.card G-1) = -sig := by
    rw [size,Nat.add_sub_cancel,cp,pow_succ]
    dsimp only [sig]
    ring
  dsimp only [coeff,U1Barycentric.weight]
  rw [outside_neg,poweq,U1Barycentric.denom_neg,factor]
  change ((-sig)*(∏ g ∈ Finset.univ.erase l,(t l j+t g k)) /
    (sig*U1Barycentric.denom (t l) j)) * (P.eval (t l j)/
      ((t l j+t l k)*(∏ g ∈ Finset.univ.erase l,(t l j+t g k)))) = _
  field_simp [sn,hn,on,pole l] <;> ring

lemma residue_self (t : G → J → K) (l : G) (k : J) (P : K[X])
    (size : Fintype.card G=Fintype.card J+1)
    (colinj : Function.Injective (fun g => t g k)) (rowinj : Function.Injective (t l))
    (pole : ∀ j,t l k+t l j≠0) (deg : P.degree < Fintype.card J) :
    (P.eval (-t l k)/U1Barycentric.denom (fun g => -t g k) l)*rat t l k (t l k) =
      -(∑ j,U1Barycentric.weight (t l) P j/(t l k+t l j)) := by
  have on : (outside t l k).eval (t l k)≠0 := by
    simp only [outside,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun g hg => sub_ne_zero.mpr (colinj.ne (Finset.mem_erase.mp hg).1.symm))
  have pn : plus (t l) (t l k)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => pole j)
  have dn : U1Barycentric.denom (fun g => t g k) l=(outside t l k).eval (t l k) := by
    simp only [U1Barycentric.denom,outside,eval_prod,eval_sub,eval_X,eval_C]
  have sn : (-1:K)^Fintype.card J≠0 := pow_ne_zero _ (by norm_num)
  have fraction : (P.eval (-t l k)/U1Barycentric.denom (fun g => -t g k) l)*rat t l k (t l k) =
      P.eval (-t l k)/U1Barycentric.nodal (t l) (-t l k) := by
    rw [U1Barycentric.denom_neg,dn,U1Barycentric.nodal_neg,size,Nat.add_sub_cancel]
    dsimp only [rat,plus]
    field_simp [sn,on,pn]
  rw [fraction,← U1Barycentric.partial_fractions (t l) rowinj P deg (-t l k)
    (fun j e => pole j (by linear_combination -e))]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -t l k-t l j=-(t l k+t l j) by ring,div_neg]

end U1ConicScalar
namespace U1CauchyKernel
open scoped BigOperators
open Polynomial
variable {K L T : Type*} [Field K] [Fintype L] [Fintype T]

lemma separates (row : T → K) (col : L → K) (ri : Function.Injective row)
    (ci : Function.Injective col) (apart : ∀ r a,row r≠col a)
    (room : Fintype.card L ≤ Fintype.card T) (v : L → K)
    (zero : ∀ r,(∑ a,v a/(row r-col a))=0) : v=0 := by
  classical
  funext a
  have pos : 0<Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
  let P := num (fun l => -col l) v
  have roots (r : T) : P.eval (row r)=0 := by
    rw [show P=num (fun l => -col l) v from rfl,num_eval]
    · simpa only [← sub_eq_add_neg,zero,zero_mul]
    · intro l
      simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr (apart r l)
  have deg : P.natDegree<Fintype.card T := lt_of_le_of_lt
    (num_degree (fun l => -col l) v) (by omega)
  have id : P=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P ri roots deg
  have pole := num_residue (fun l => -col l) v a
  simp only [neg_neg] at pole
  change P.eval (col a)=_ at pole
  rw [id,eval_zero] at pole
  exact (mul_eq_zero.mp pole.symm).resolve_right (U1Barycentric.denom_ne_zero col ci a)

end U1CauchyKernel

namespace U1ConicScalar
open scoped BigOperators
variable {K G J S T : Type*} [Field K] [Fintype G] [Fintype J] [Fintype S] [Fintype T]
variable [DecidableEq G] [DecidableEq J]

lemma inject_compatibility (t : G → J → K) (s : S → K) (factor : J → S → K)
    (l : G) (E : T → J) (ei : Function.Injective E)
    (ti : Function.Injective (t l)) (si : Function.Injective s)
    (apart : ∀ a g k,s a≠t g k) (pole : ∀ a j,s a+t l j≠0)
    (room : Fintype.card S ≤ Fintype.card T) (inactive : ∀ r a,factor (E r) a=1)
    (w : S → K) (eq : ∀ k,(∑ a,(q t s factor k a*rat t l k (s a))*w a)=0) : w=0 := by
  classical
  have pn (a : S) : plus (t l) (s a)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pole a j)
  have hz : (fun a => w a/plus (t l) (s a))=0 := by
    apply U1CauchyKernel.separates (fun r => t l (E r)) s (ti.comp ei) si
      (fun r a => (apart a l (E r)).symm) room
    intro r
    have h := eq (E r)
    have cq (a : S) := q_rat t s factor l (E r) a (fun g => apart a g (E r)) (pole a)
    simp_rw [cq,inactive] at h
    have neg : (∑ a,(w a/plus (t l) (s a))/(t l (E r)-s a)) =
        -(∑ a,(1/(s a-t l (E r))/plus (t l) (s a))*w a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [show t l (E r)-s a=-(s a-t l (E r)) by ring,div_neg]
      ring
    rw [neg,h,neg_zero]
  funext a
  have h := congrFun hz a
  exact (div_eq_zero_iff.mp h).resolve_right (pn a)

end U1ConicScalar
namespace U1CauchyKernel
open scoped BigOperators
open Polynomial
variable {K G J : Type*} [Field K] [Fintype G] [Fintype J] [DecidableEq G]

lemma one_zero (t : G → K) (row : J → K) (l : G) (ti : Function.Injective t)
    (ri : Function.Injective row) (apart : ∀ j g,row j+t g≠0)
    (size : Fintype.card G=Fintype.card J+1) (v : G → K)
    (vl : v l=0) (zero : ∀ j,(∑ g,v g/(t g+row j))=0) : v=0 := by
  classical
  let P := num t v
  let nodes : Option J → K := Option.elim' (-t l) row
  have ni : Function.Injective nodes := by
    intro i j eq
    cases i with
    | none => cases j with
      | none => rfl
      | some j => exact False.elim (apart j l (by change -t l=row j at eq; rw [← eq]; ring))
    | some i => cases j with
      | none => exact False.elim (apart i l (by change row i=-t l at eq; rw [eq]; ring))
      | some j => exact congrArg some (ri eq)
  have roots : ∀ j,P.eval (nodes j)=0 := by
    rintro (_|j)
    · change (num t v).eval (-t l)=0
      rw [num_residue,vl,zero_mul]
    · change (num t v).eval (row j)=0
      rw [num_eval t v (row j) (apart j)]
      simpa only [add_comm,zero,zero_mul]
  have deg : P.natDegree < Fintype.card (Option J) := by
    have bound : P.natDegree ≤ Fintype.card G-1 := num_degree t v
    rw [size] at bound
    rw [Fintype.card_option]
    omega
  have id : P=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P ni roots deg
  funext g
  have h := num_residue t v g
  change P.eval (-t g)=_ at h
  rw [id,eval_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right
    (U1Barycentric.denom_ne_zero (fun g => -t g) (neg_injective.comp ti) g)

end U1CauchyKernel

namespace U1StrictRepair
open scoped BigOperators

lemma real_zero {I : Type*} [Fintype I] [Nontrivial I]
    (w rho : I → I → ℝ) (c : I → ℝ)
    (hw : ∀ i j, i ≠ j → 0 < w i j)
    (hr : ∀ i j, 0 < rho i j)
    (hd : ∀ i j, i ≠ j → rho i j < rho i i)
    (eq : ∀ i, (∑ j, w i j * (rho i j * c j - rho i i * c i)) = 0) : c = 0 := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |c j|) Finset.univ_nonempty
  have mx (j : I) : |c j| ≤ |c i| := hi j (Finset.mem_univ j)
  by_cases hz : c i = 0
  · funext j
    exact abs_eq_zero.mp (le_antisymm (by simpa [hz] using mx j) (abs_nonneg _))
  have pos : 0 < |c i| := abs_pos.mpr hz
  let s := Finset.univ.erase i
  have heq : (∑ j ∈ s, w i j * rho i j * c j) =
      (∑ j ∈ s, w i j * rho i i) * c i := by
    have h := eq i
    have hh : (∑ j ∈ s, w i j * (rho i j * c j - rho i i * c i)) = 0 := by
      simpa [s, Finset.sum_erase_eq_sub] using h
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    simpa only [Finset.sum_mul] using (sub_eq_zero.mp hh)
  have wnn (j : I) (hj : j ∈ s) : 0 ≤ w i j := (hw i j (Finset.mem_erase.mp hj).1.symm).le
  have dn : 0 ≤ ∑ j ∈ s, w i j * rho i i :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (wnn j hj) (hr i i).le)
  have bound : (∑ j ∈ s, w i j * rho i i) * |c i| ≤
      (∑ j ∈ s, w i j * rho i j) * |c i| := by
    calc
      _ = |(∑ j ∈ s, w i j * rho i i) * c i| := by rw [abs_mul, abs_of_nonneg dn]
      _ = |∑ j ∈ s, w i j * rho i j * c j| := congrArg abs heq.symm
      _ ≤ ∑ j ∈ s, |w i j * rho i j * c j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ s, w i j * rho i j * |c j| := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul, abs_of_nonneg (mul_nonneg (wnn j hj) (hr i j).le)]
      _ ≤ ∑ j ∈ s, w i j * rho i j * |c i| := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (mx j) (mul_nonneg (wnn j hj) (hr i j).le)
      _ = _ := (Finset.sum_mul ..).symm
  obtain ⟨j, hji⟩ := exists_ne i
  have strict : (∑ j ∈ s, w i j * rho i j) < ∑ j ∈ s, w i j * rho i i := by
    apply Finset.sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_left (hd i j (Finset.mem_erase.mp hj).1.symm).le (wnn j hj)
    · exact ⟨j, by simp [s, hji], mul_lt_mul_of_pos_left (hd i j hji.symm) (hw i j hji.symm)⟩
  exact False.elim ((not_lt_of_ge bound) (mul_lt_mul_of_pos_right strict pos))

lemma complex_zero {I : Type*} [Fintype I] [Nontrivial I]
    (w rho : I → I → ℝ) (c : I → ℂ)
    (hw : ∀ i j, i ≠ j → 0 < w i j)
    (hr : ∀ i j, 0 < rho i j)
    (hd : ∀ i j, i ≠ j → rho i j < rho i i)
    (eq : ∀ i, (∑ j, (w i j : ℂ) * ((rho i j : ℂ) * c j - (rho i i : ℂ) * c i)) = 0) :
    c = 0 := by
  have re : (fun i => (c i).re) = 0 := real_zero w rho _ hw hr hd (fun i => by
    have h := congrArg Complex.reAddGroupHom (eq i)
    rw [map_sum, map_zero] at h
    change (∑ j, ((w i j : ℂ) * ((rho i j : ℂ) * c j - (rho i i : ℂ) * c i)).re) = 0 at h
    simpa only [ Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re] using h)
  have im : (fun i => (c i).im) = 0 := real_zero w rho _ hw hr hd (fun i => by
    have h := congrArg Complex.imAddGroupHom (eq i)
    rw [map_sum, map_zero] at h
    change (∑ j, ((w i j : ℂ) * ((rho i j : ℂ) * c j - (rho i i : ℂ) * c i)).im) = 0 at h
    simpa only [ Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, add_zero, zero_add, Complex.zero_im] using h)
  funext i
  apply Complex.ext
  · exact congrFun re i
  · exact congrFun im i

end U1StrictRepair
namespace U1StrictRepair
open scoped BigOperators

lemma expand {K I : Type*} [Field K] [Fintype I]
    (w r c d : I → K) (i : I) :
    (w i*r i)*(-(∑ j,w j/d j))*c i+w i*(∑ j,w j*r j*c j/d j) =
      w i*(∑ j,(w j/d j)*(r j*c j-r i*c i)) := by
  calc
    _ = w i*((∑ j,w j*r j*c j/d j)-(∑ j,w j/d j)*(r i*c i)) := by ring
    _ = w i*(∑ j,(w j*r j*c j/d j-(w j/d j)*(r i*c i))) := by
      rw [Finset.sum_sub_distrib,Finset.sum_mul]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma reduce_equations {I : Type*} [Fintype I]
    (w r d : I → I → ℂ) (c : I → ℂ) (wn : ∀ i,w i i≠0)
    (raw : ∀ i,(w i i*r i i)*(-(∑ j,w i j/d i j))*c i+
      w i i*(∑ j,w i j*r i j*c j/d i j)=0) :
    ∀ i,(∑ j,(w i j/d i j)*(r i j*c j-r i i*c i))=0 := by
  intro i
  have h := raw i
  rw [expand (w i) (r i) c (d i) i] at h
  exact (mul_eq_zero.mp h).resolve_left (wn i)

end U1StrictRepair

namespace U1NullVector
open scoped BigOperators
variable {K J S : Type*} [Field K] [Fintype J] [DecidableEq J]

lemma two_poles (x y z c : K) (hy : x ≠ y) (hz : x ≠ z) (apart : y ≠ z) :
    ((x-c)/(x-y))/(z-x) =
      (1+(y-c)/(z-y))/(z-x) + ((y-c)/(z-y))/(x-y) := by
  field_simp [sub_ne_zero.mpr hy, sub_ne_zero.mpr hz,
    sub_ne_zero.mpr apart.symm, sub_ne_zero.mpr hz.symm]
  ring

lemma one_pole (x y c : K) (hy : x ≠ y) :
    ((x-c)/(x-y))/(y-x) = 1/(y-x) - (y-c)/(y-x)^2 := by
  field_simp [sub_ne_zero.mpr hy, sub_ne_zero.mpr hy.symm]
  ring

lemma ratio_sum_other (t : J → K) (w : J → K) (s z c : K)
    (hts : ∀ j, t j ≠ s) (htz : ∀ j, t j ≠ z) (hsz : s ≠ z)
    (hs : (∑ j, w j/(s-t j))=0) (hz : (∑ j, w j/(z-t j))=0) :
    (∑ j, w j*((t j-c)/(t j-s))/(z-t j))=0 := by
  have hs' : (∑ j, w j/(t j-s))=0 := by
    have h : (∑ j, w j/(t j-s)) = -(∑ j, w j/(s-t j)) := by
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← neg_sub (t j) s, div_neg, neg_neg]
    rw [h, hs, neg_zero]
  calc
    _ = ∑ j, ((1+(s-c)/(z-s))*(w j/(z-t j)) +
        ((s-c)/(z-s))*(w j/(t j-s))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_assoc, two_poles (t j) s z c (hts j) (htz j) hsz]
      ring
    _ = (1+(s-c)/(z-s))*(∑ j,w j/(z-t j)) +
        ((s-c)/(z-s))*(∑ j,w j/(t j-s)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 0 := by rw [hz, hs']; ring

lemma ratio_sum_self (t : J → K) (w : J → K) (s c : K)
    (hts : ∀ j,t j ≠ s) (hs : (∑ j,w j/(s-t j))=0) :
    (∑ j,w j*((t j-c)/(t j-s))/(s-t j)) =
      -(s-c)*(∑ j,w j/(s-t j)^2) := by
  calc
    _ = ∑ j, (w j/(s-t j) - (s-c)*(w j/(s-t j)^2)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_assoc, one_pole (t j) s c (hts j)]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; ring

lemma changed_null (t : J → K) (s : S → K) (w : J → K) (j0 : J) (a0 : S)
    [DecidableEq S] (delta : K)
    (apart : ∀ j a,t j ≠ s a) (si : Function.Injective s)
    (old : ∀ a,(∑ j,w j/(s a-t j))=0)
    (nz : (∑ j,w j/(s a0-t j)^2)≠0) :
    let a := (w j0/(s a0-t j0)^2)/(∑ j,w j/(s a0-t j)^2)
    let eta := delta*a
    let rho (j : J) := 1+eta*((t j-t j0)/(t j-s a0))
    ∀ a', (∑ j, (w j*rho j)*((1+(if j=j0 ∧ a'=a0 then delta else 0))/(s a'-t j)))=0 := by
  classical
  intro a eta rho a'
  have row0 : rho j0 = 1 := by simp [rho]
  have expand : (∑ j,(w j*rho j)/(s a'-t j)) =
      (∑ j,w j/(s a'-t j)) + eta*(∑ j,w j*((t j-t j0)/(t j-s a0))/(s a'-t j)) := by
    simp only [rho, mul_add, mul_one, add_div, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (·+·) rfl
    apply Finset.sum_congr rfl
    intro j _
    ring
  by_cases same : a'=a0
  · subst a'
    have ex : (∑ j, (w j*rho j)*((1+(if j=j0 ∧ a0=a0 then delta else 0))/(s a0-t j))) =
        (∑ j,(w j*rho j)/(s a0-t j)) + delta*w j0/(s a0-t j0) := by
      have term (j : J) : (w j*rho j)*((1+(if j=j0 then delta else 0))/(s a0-t j)) =
          (w j*rho j)/(s a0-t j) + (if j=j0 then delta*w j0/(s a0-t j0) else 0) := by
        by_cases hit : j=j0
        · subst j
          simp only [eq_self, ite_true, row0, mul_one] <;> ring
        · simp only [if_neg hit, add_zero, one_div, mul_zero]
          ring
      simp only [and_true, term, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [ex, expand, old, ratio_sum_self t w (s a0) (t j0)
      (fun j => apart j a0) (old a0)]
    dsimp only [eta,a]
    field_simp [nz, sub_ne_zero.mpr (apart j0 a0).symm]
    ring
  · have ex : (∑ j, (w j*rho j)*((1+(if j=j0 ∧ a'=a0 then delta else 0))/(s a'-t j))) =
        (∑ j,(w j*rho j)/(s a'-t j)) := by simp [same, div_eq_mul_inv]
    rw [ex, expand, old, ratio_sum_other t w (s a0) (s a') (t j0)
      (fun j => apart j a0) (fun j => apart j a') (si.ne (Ne.symm same)) (old a0) (old a')]
    ring

end U1NullVector

namespace U1RealRepair
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]

lemma scale_bounds (w t : J → ℝ) (s : ℝ) (j0 : J)
    (positive : ∀ j,0 < w j) (apart : ∀ j,s ≠ t j) :
    let gamma (j : J) := w j/(s-t j)^2
    let total := ∑ j,gamma j
    0 < total ∧ 0 < gamma j0/total ∧ gamma j0/total ≤ 1 := by
  intro gamma total
  have gp (j : J) : 0 < gamma j := div_pos (positive j) (sq_pos_of_ne_zero (sub_ne_zero.mpr (apart j)))
  have tp : 0 < total := lt_of_lt_of_le (gp j0)
    (Finset.single_le_sum (fun j _ => (gp j).le) (Finset.mem_univ j0))
  refine ⟨tp, div_pos (gp j0) tp, ?_⟩
  exact (div_le_one tp).mpr (Finset.single_le_sum (fun j _ => (gp j).le) (Finset.mem_univ j0))

lemma repaired_bounds (H a : ℝ) (r : J → J → ℝ)
    (hp : 0 < H) (ap : 0 < a) (ale : a ≤ 1)
    (bound : ∀ i j,r i j ≤ 3*H)
    (pivot : ∀ i j,i ≠ j → r i i < r i j) :
    let eta := -(1/(6*H))*a
    let rho (i j : J) := 1+eta*r i j
    (∀ i j,0 < rho i j) ∧ (∀ i j,i ≠ j → rho i j < rho i i) := by
  intro eta rho
  have dp : 0 < 1/(6*H) := one_div_pos.mpr (by positivity)
  have en : eta < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos dp) ap
  have el : -(1/(6*H)) ≤ eta := by
    have h := mul_le_mul_of_nonpos_left ale (le_of_lt (neg_neg_of_pos dp))
    simpa [eta] using h
  have fixed : -(1/(6*H))*(3*H)=-(1/2:ℝ) := by
    field_simp [hp.ne']
    ring
  constructor
  · intro i j
    have h1 := mul_le_mul_of_nonpos_left (bound i j) en.le
    have h2 := mul_le_mul_of_nonneg_right el (show 0 ≤ 3*H by positivity)
    dsimp only [rho]
    rw [fixed] at h2
    linarith
  · intro i j hij
    have h := mul_lt_mul_of_neg_left (pivot i j hij) en
    dsimp only [rho]
    linarith

lemma ratio_positive (x s t0 : ℝ) (st : s < t0) (out : x < s ∨ t0 < x) :
    0 < (x-t0)/(x-s) := by
  rcases out with low|high
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)

lemma ratio_negative (x s t0 : ℝ) (sx : s < x) (xt : x < t0) :
    (x-t0)/(x-s) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)

lemma ratio_bound (x s t0 H : ℝ) (hp : 1 ≤ H) (xp : 0 ≤ x)
    (st : s ≤ t0) (top : t0 ≤ 3*H)
    (sep : x ≤ s-1 ∨ s+1 ≤ x) : (x-t0)/(x-s) ≤ 3*H := by
  rcases sep with low|high
  · have dn : 0 < s-x := by linarith
    have h : t0-x ≤ (3*H)*(s-x) := by
      have prod := mul_le_mul_of_nonneg_left (show 1 ≤ s-x by linarith) (show 0 ≤ 3*H by positivity)
      nlinarith
    have neg : (x-t0)/(x-s)=(t0-x)/(s-x) := by
      rw [show x-t0=-(t0-x) by ring, show x-s=-(s-x) by ring, neg_div_neg_eq]
    rw [neg]
    exact (div_le_iff₀ dn).mpr h
  · have dn : 0 < x-s := by linarith
    have h : (x-t0)/(x-s) ≤ 1 := (div_le_one dn).mpr (by linarith)
    linarith

end U1RealRepair
namespace U1RealRepair
open scoped BigOperators
variable {J : Type*} [Fintype J] [DecidableEq J]
lemma repaired_row (H a : ℝ) (r : J → ℝ) (i : J)
    (hp : 0 < H) (ap : 0 < a) (ale : a ≤ 1)
    (bound : ∀ j,r j ≤ 3*H)
    (pivot : ∀ j,i ≠ j → r i < r j) :
    let eta := -(1/(6*H))*a
    let rho (j : J) := 1+eta*r j
    (∀ j,0 < rho j) ∧ (∀ j,i ≠ j → rho j < rho i) := by
  intro eta rho
  have dp : 0 < 1/(6*H) := one_div_pos.mpr (by positivity)
  have en : eta < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos dp) ap
  have el : -(1/(6*H)) ≤ eta := by
    have h := mul_le_mul_of_nonpos_left ale (le_of_lt (neg_neg_of_pos dp))
    simpa [eta] using h
  have fixed : -(1/(6*H))*(3*H)=-(1/2:ℝ) := by
    field_simp [hp.ne']
    ring
  constructor
  · intro j
    have h1 := mul_le_mul_of_nonpos_left (bound j) en.le
    have h2 := mul_le_mul_of_nonneg_right el (show 0 ≤ 3*H by positivity)
    dsimp only [rho]
    rw [fixed] at h2
    linarith
  · intro j hij
    have h := mul_lt_mul_of_neg_left (pivot j hij) en
    dsimp only [rho]
    linarith

end U1RealRepair
namespace U1ConicNodes

noncomputable def ratio (k : Nat) (i j : J k) : ℝ :=
  ((long k (some i) j : ℝ)-(long k (some i) 0 : ℝ))/
    ((long k (some i) j : ℝ)-(k+5 : Nat))

lemma outside_forward (k : Nat) (i j : J k) (ji : j≠i) (jz : j≠0) :
    long k (some i) j < k+5 ∨ long k (some i) 0 < long k (some i) j := by
  have v1 : (1 : J k).val=1 := by
    change 1 % (k+3)=1
    exact Nat.mod_eq_of_lt (by omega)
  have v2 : (2 : J k).val=2 := by
    change 2 % (k+3)=2
    exact Nat.mod_eq_of_lt (by omega)
  have n1 : (perm k (some i) j).val ≠ 1 := by
    intro eq
    apply ji
    apply (perm k (some i)).injective
    apply Fin.ext
    rw [perm_pivot,v1]
    exact eq
  have n2 (iz : i≠0) : (perm k (some i) j).val ≠ 2 := by
    intro eq
    apply jz
    apply (perm k (some i)).injective
    apply Fin.ext
    rw [perm_zero,if_neg iz,v2]
    exact eq
  by_cases zero : (perm k (some i) j).val=0
  · left
    have ii := i.isLt
    simp only [long,zero,Nat.zero_mul,idx,Option.elim']
    omega
  · right
    have ranklt : (perm k (some i) 0).val < (perm k (some i) j).val := by
      rw [perm_zero]
      by_cases iz : i=0
      · rw [if_pos iz,v1]
        omega
      · rw [if_neg iz,v2]
        have := n2 iz
        omega
    have inc := Nat.mul_lt_mul_of_pos_right ranklt (by omega : 0<k+5)
    dsimp only [long]
    omega

lemma ratio_minimum (k : Nat) (i j : J k) (ij : i≠j) : ratio k i i < ratio k i j := by
  have st : (k+5 : ℝ) < (long k (some i) 0 : ℝ) := by exact_mod_cast (used_zero_bounds k i).1
  by_cases iz : i=0
  · subst i
    have self : ratio k 0 0=0 := by simp [ratio]
    rw [self]
    unfold ratio
    simp only [Nat.cast_add,Nat.cast_ofNat]
    apply U1RealRepair.ratio_positive _ _ _ st
    rcases outside_forward k 0 j ij.symm ij.symm with low|high
    · left
      exact_mod_cast low
    · right
      exact_mod_cast high
  · have v1 : (1 : J k).val=1 := by
      change 1 % (k+3)=1
      exact Nat.mod_eq_of_lt (by omega)
    have v2 : (2 : J k).val=2 := by
      change 2 % (k+3)=2
      exact Nat.mod_eq_of_lt (by omega)
    have own : k+5 < long k (some i) i ∧ long k (some i) i < long k (some i) 0 := by
      dsimp only [long,idx,Option.elim']
      rw [perm_pivot,perm_zero,if_neg iz,v1,v2]
      omega
    have neg : ratio k i i < 0 := U1RealRepair.ratio_negative _ _ _
      (by exact_mod_cast own.1) (by exact_mod_cast own.2)
    by_cases jz : j=0
    · subst j
      simpa [ratio] using neg
    · have pos : 0 < ratio k i j := by
        unfold ratio
        simp only [Nat.cast_add,Nat.cast_ofNat]
        apply U1RealRepair.ratio_positive _ _ _ st
        rcases outside_forward k i j ij.symm jz with low|high
        · left
          exact_mod_cast low
        · right
          exact_mod_cast high
      exact neg.trans pos

lemma ratio_upper (k : Nat) (i j : J k) : ratio k i j ≤ 3*(k+5 : Nat) := by
  have nt : long k (some i) j≠k+5 := by
    simpa [short] using long_ne_short k (some i) j (0 : S k)
  have sep : (long k (some i) j : ℝ) ≤ (k+5 : Nat)-1 ∨
      (k+5 : Nat)+1 ≤ (long k (some i) j : ℝ) := by
    rcases (show long k (some i) j+1≤k+5 ∨ k+5+1≤long k (some i) j by omega) with lo|hi
    · left
      have h : (long k (some i) j : ℝ)+1≤(k+5 : Nat) := by exact_mod_cast lo
      linarith
    · right
      exact_mod_cast hi
  apply U1RealRepair.ratio_bound _ _ _ (k+5 : Nat)
    (by exact_mod_cast (show 1≤k+5 by omega)) (Nat.cast_nonneg _) _ _ sep
  · exact (by exact_mod_cast (used_zero_bounds k i).1.le)
  · exact (by exact_mod_cast (used_zero_bounds k i).2.le)

end U1ConicNodes
namespace U1ConicNodes
open scoped BigOperators
open Polynomial

noncomputable def tr (k : Nat) (g : G k) (j : J k) : ℝ := long k g j
noncomputable def sr (k : Nat) (a : S k) : ℝ := short k a
noncomputable def ordered (k : Nat) (g : G k) (j : J k) : ℝ := j.val*(k+5)+idx k g+1
noncomputable def w (k : Nat) (g : G k) (j : J k) : ℝ :=
  (Finset.univ.prod (fun a : S k => tr k g j-sr k a))/U1Barycentric.denom (tr k g) j

lemma tr_ordered (k : Nat) (g : G k) (j : J k) : tr k g j=ordered k g (perm k g j) := by
  simp only [tr,long,ordered,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]

lemma ordered_mono (k : Nat) (g : G k) : StrictMono (ordered k g) := by
  intro i j lt
  have h := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<k+5)
  have raw : i.val*(k+5)+idx k g+1<j.val*(k+5)+idx k g+1 := by omega
  dsimp only [ordered]
  exact_mod_cast raw

lemma ordered_interlaces (k : Nat) (g : G k) :
    ∀ a : S k,ordered k g a.castSucc < sr k a ∧ sr k a < ordered k g a.succ := by
  intro a
  have bound := idx_le k g
  constructor
  · have raw : a.val*(k+5)+idx k g+1<(a.val+1)*(k+5) := by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    dsimp only [ordered,sr,short,Fin.val_castSucc]
    push_cast
    exact_mod_cast raw
  · have raw : (a.val+1)*(k+5)<(a.val+1)*(k+5)+idx k g+1 := by omega
    dsimp only [ordered,sr,short,Fin.val_succ]
    push_cast
    exact_mod_cast raw

lemma w_positive (k : Nat) (g : G k) (j : J k) : 0 < w k g j := by
  have eq : tr k g=fun j => ordered k g (perm k g j) := funext (tr_ordered k g)
  unfold w
  rw [eq,U1Barycentric.denom_perm]
  exact U1Barycentric.positive_interlaced (ordered k g) (sr k)
    (ordered_mono k g) (ordered_interlaces k g) (perm k g j)

lemma tr_injective (k : Nat) (g : G k) : Function.Injective (tr k g) := by
  exact Nat.cast_injective.comp (long_injective k g)

lemma sr_injective (k : Nat) : Function.Injective (sr k) := by
  exact Nat.cast_injective.comp (short_injective k)

lemma tr_ne_sr (k : Nat) (g : G k) (j : J k) (a : S k) : tr k g j≠sr k a := by
  dsimp only [tr,sr]
  exact_mod_cast long_ne_short k g j a

lemma tr_positive (k : Nat) (g : G k) (j : J k) : 0 < tr k g j := by
  dsimp only [tr]
  exact_mod_cast long_pos k g j

lemma sr_positive (k : Nat) (a : S k) : 0 < sr k a := by
  have raw : 0<short k a := Nat.mul_pos (by omega) (by omega)
  dsimp only [sr]
  exact_mod_cast raw

lemma roots_degree {K T : Type*} [Field K] [Fintype T] (s : T → K) :
    (U1CauchyKernel.roots s).degree=Fintype.card T := by
  let P := U1CauchyKernel.roots s
  have monic : P.Monic := monic_prod_X_sub_C s _
  rw [degree_eq_natDegree monic.ne_zero]
  change ((∏ a,(X-C (s a))).natDegree : WithBot Nat)=_
  rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ]

lemma w_null (k : Nat) (g : G k) (a : S k) :
    (∑ j,w k g j/(sr k a-tr k g j))=0 := by
  have deg : (U1CauchyKernel.roots (sr k)).degree < Fintype.card (J k) := by
    rw [roots_degree,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast (show k+2<k+3 by omega)
  have root : (U1CauchyKernel.roots (sr k)).eval (sr k a)=0 := by
    simp only [U1CauchyKernel.roots,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
  have h := U1Barycentric.sum_quotient_zero (tr k g) (tr_injective k g)
    (U1CauchyKernel.roots (sr k)) deg (sr k a) (fun j => (tr_ne_sr k g j a).symm) root
  simpa only [U1Barycentric.weight,U1CauchyKernel.roots,eval_prod,eval_sub,eval_X,eval_C,w] using h

end U1ConicNodes



namespace U1SparseConic
open scoped BigOperators
variable (J S : Type*)
abbrev Group := Option J
abbrev Point := (Group J × J) ⊕ S
abbrev Frame := Option (Group J)

structure Scheme [Fintype J] [Fintype S] where
  t : Group J → J → ℂ
  s : S → ℂ
  Q : J → S → ℂ
  W : Group J → J → ℂ
  R : J → ℂ → ℂ
  C : Group J → J → S → ℂ
  coeff : Group J → J → J → ℂ
  self : Group J → J → ℂ
  lam : Group J → J → ℂ
  lam0 : Group J → J → ℂ
  short : ∀ k (v : Group J → ℂ), (∑ g,v g)=0 →
    (∀ a,(∑ g,v g/(s a+t g k))=0) → ∃ c : ℂ,
      (∀ g,v g=c*W g k) ∧ ∀ l j,(∑ g,v g/(t g k+t l j))=c*R k (t l j)
  injectC : ∀ l (w : S → ℂ), (∀ k,(∑ a,C l k a*w a)=0) → w=0
  nullC : ∀ l a,(∑ k,lam l k*C l k a)=0
  separate : ∀ l k (v : Group J → ℂ), v l=0 →
    (∀ j,(∑ g,v g/(t g k+t l j))=0) → v=0
  compatibility : ∀ l k (v : Group J → ℂ) (w : S → ℂ) (E : J → ℂ),
    (∑ g,v g)+(∑ a,Q k a*w a)=0 →
    (∀ j,(∑ g,v g/(t g k+t l j))+(∑ a,Q k a*w a/(s a+t l j))=E j) →
    v l*self l k+(∑ a,C l k a*w a)=(∑ j,coeff l k j*E j)
  self_identity : ∀ l k,W l k*self l k=-(∑ j,lam0 l j/(t l k+t l j))
  coeff_identity : ∀ l k j,coeff l k j*R k (t l j)=-lam0 l j/(t l j+t l k)
  repair : ∀ c : J → ℂ,
    (∀ i,lam (some i) i*(-(∑ j,lam0 (some i) j/(t (some i) i+t (some i) j)))*c i +
      lam0 (some i) i*(∑ k,lam (some i) k*c k/(t (some i) i+t (some i) k))=0) → c=0

variable {J S} [Fintype J] [Fintype S] [DecidableEq J]

def base (b : Point J S) (a : Frame J) : ℂ :=
  match b,a with
  | .inl (g,_), some h => if h=g then 1 else 0
  | .inr _,none => 1
  | _,_ => 0

def mix (b : Point J S) (a : Frame J) : ℂ :=
  match b,a with
  | .inl (g,j),none => if g=some j then 1 else 0
  | _,_ => 0

noncomputable def Dnode (D : Scheme J S) : Point J S → ℂ :=
  Sum.elim (fun p => D.t p.1 p.2) D.s

noncomputable def DQ (D : Scheme J S) (k : J) : Point J S → ℂ :=
  Sum.elim (fun p => if k=p.2 then 1 else 0) (D.Q k)

def Diag (M : Point J S → Frame J → ℂ) (f : Point J S → Frame J → ℂ) : Prop :=
  ∀ b,(∑ a,M b a*f b a)=0

def Mass (D : Scheme J S) (f : Point J S → Frame J → ℂ) : Prop :=
  ∀ k a,(∑ b,DQ D k b*f b a)=0

def Poles (D : Scheme J S) (M : Point J S → Frame J → ℂ)
    (f : Point J S → Frame J → ℂ) : Prop :=
  ∀ k b,(∑ i,DQ D k i*(∑ a,M b a*f i a)/(Dnode D i+Dnode D b))=0

lemma base_diag_long (f : Point J S → Frame J → ℂ) (g : Group J) (j : J) :
    (∑ a,base (S := S) (.inl (g,j)) a*f (.inl (g,j)) a)=f (.inl (g,j)) (some g) := by
  simp [base,Fintype.sum_option]

lemma base_diag_short (f : Point J S → Frame J → ℂ) (a : S) :
    (∑ z,base (.inr a) z*f (.inr a) z)=f (.inr a) none := by
  simp [base,Fintype.sum_option]

lemma mass_eval (D : Scheme J S) (f : Point J S → Frame J → ℂ) (k : J) (a : Frame J) :
    (∑ b,DQ D k b*f b a)=(∑ g,f (.inl (g,k)) a)+(∑ b,D.Q k b*f (.inr b) a) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [DQ,ite_mul,Finset.sum_ite_eq]

lemma pole_long (D : Scheme J S) (f : Point J S → Frame J → ℂ) (k : J) (l : Group J) (j : J) :
    (∑ i,DQ D k i*(∑ a,base (S := S) (.inl (l,j)) a*f i a)/(Dnode D i+Dnode D (.inl (l,j)))) =
      (∑ g,f (.inl (g,k)) (some l)/(D.t g k+D.t l j)) +
      (∑ a,D.Q k a*f (.inr a) (some l)/(D.s a+D.t l j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [DQ,Dnode,base,Fintype.sum_option,ite_mul,ite_div,Finset.sum_ite_eq]

lemma pole_short (D : Scheme J S) (f : Point J S → Frame J → ℂ) (k : J) (a : S) :
    (∑ i,DQ D k i*(∑ z,base (.inr a) z*f i z)/(Dnode D i+Dnode D (.inr a))) =
      (∑ g,f (.inl (g,k)) none/(D.t g k+D.s a)) +
      (∑ b,D.Q k b*f (.inr b) none/(D.s b+D.s a)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [DQ,Dnode,base,Fintype.sum_option,ite_mul,ite_div,Finset.sum_ite_eq]

lemma base_kernel (D : Scheme J S) (f : Point J S → Frame J → ℂ)
    (diag : Diag base f) (mass : Mass D f) (poles : Poles D base f) :
    ∃ c : J → ℂ,
      (∀ a,f (.inr a) none=0) ∧
      (∀ b g,f b (some g)=0) ∧
      (∀ g k,f (.inl (g,k)) none=c k*D.W g k) ∧
      ∀ k l j,(∑ g,f (.inl (g,k)) none/(D.t g k+D.t l j))=c k*D.R k (D.t l j) := by
  classical
  have ds (a : S) : f (.inr a) none=0 := by
    have h := diag (.inr a)
    rwa [base_diag_short] at h
  have dl (g : Group J) (j : J) : f (.inl (g,j)) (some g)=0 := by
    have h := diag (.inl (g,j))
    rwa [base_diag_long] at h
  have long_zero (l : Group J) : ∀ b,f b (some l)=0 := by
    have wzero : (fun a => f (.inr a) (some l))=0 := by
      apply D.injectC l
      intro k
      have m := mass k (some l)
      rw [mass_eval] at m
      have p (j : J) := poles k (.inl (l,j))
      simp only [pole_long] at p
      have h := D.compatibility l k (fun g => f (.inl (g,k)) (some l))
        (fun a => f (.inr a) (some l)) 0 m p
      simpa only [dl,mul_zero,zero_mul,zero_add,Pi.zero_apply,Finset.sum_const_zero] using h
    have vals (k : J) : (fun g => f (.inl (g,k)) (some l))=0 := by
      apply D.separate l k _ (dl l k)
      intro j
      have p := poles k (.inl (l,j))
      rw [pole_long] at p
      have wz (a : S) : f (.inr a) (some l)=0 := congrFun wzero a
      simpa only [wz,mul_zero,zero_div,Finset.sum_const_zero,add_zero] using p
    rintro (⟨g,k⟩|a)
    · exact congrFun (vals k) g
    · exact congrFun wzero a
  have short_data (k : J) := D.short k (fun g => f (.inl (g,k)) none)
    (by have h := mass k none; rw [mass_eval] at h; simpa [ds] using h)
    (by intro a; have h := poles k (.inr a); rw [pole_short] at h; simpa [ds,add_comm] using h)
  choose c cv cr using short_data
  exact ⟨c,ds,fun b g => long_zero g b,fun g k => cv k g,cr⟩

end U1SparseConic
namespace U1SparseConic
open scoped BigOperators
variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J]

lemma mix_at (f : Point J S → Frame J → ℂ) (b : Point J S) (g : Group J) (j : J) :
    (∑ a,mix (S := S) (.inl (g,j)) a*f b a) = if g=some j then f b none else 0 := by
  simp [mix,Fintype.sum_option]

lemma mix_short (f : Point J S → Frame J → ℂ) (b : Point J S) (s : S) :
    (∑ a,mix (.inr s) a*f b a)=0 := by simp [mix]

lemma mix_pole (D : Scheme J S) (f : Point J S → Frame J → ℂ) (k : J) (l : Group J) (j : J) :
    (∑ b,DQ D k b*(∑ a,mix (S := S) (.inl (l,j)) a*f b a)/(Dnode D b+Dnode D (.inl (l,j)))) =
      if l=some j then
        (∑ g,f (.inl (g,k)) none/(D.t g k+D.t l j))+
        (∑ a,D.Q k a*f (.inr a) none/(D.s a+D.t l j)) else 0 := by
  simp_rw [mix_at]
  by_cases hit : l=some j
  · rw [if_pos hit]
    simp only [if_pos hit]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [DQ,Dnode,ite_mul,ite_div,Finset.sum_ite_eq]
  · simp [hit]

lemma weighted_compatibility (D : Scheme J S) (l : Group J) (w : S → ℂ)
    (i : J) (a : ℂ) (E : J → ℂ)
    (eq : ∀ k,(if k=i then a else 0)+(∑ s,D.C l k s*w s)=E k) :
    D.lam l i*a=∑ k,D.lam l k*E k := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun k _ => congrArg (D.lam l k*·) (eq k))
  simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h
  have side : (∑ k,D.lam l k*(∑ s,D.C l k s*w s))=0 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,D.nullC,zero_mul,Finset.sum_const_zero]
  simpa only [side,add_zero] using h

lemma first_order_kernel (D : Scheme J S) (f g : Point J S → Frame J → ℂ)
    (fd : Diag base f) (fm : Mass D f) (fp : Poles D base f)
    (dg : ∀ b,(∑ a,base b a*g b a)=(∑ a,mix b a*f b a))
    (mg : Mass D g)
    (pg : ∀ k b,(∑ z,DQ D k z*(∑ a,base b a*g z a)/(Dnode D z+Dnode D b)) =
      ∑ z,DQ D k z*(∑ a,mix b a*f z a)/(Dnode D z+Dnode D b)) : f=0 := by
  classical
  obtain ⟨c,fs,fl,cv,cr⟩ := base_kernel D f fd fm fp
  have zero : c=0 := by
    apply D.repair
    intro i
    let l : Group J := some i
    have gd (k : J) : g (.inl (l,k)) (some l) = if k=i then c i*D.W l i else 0 := by
      have h := dg (.inl (l,k))
      rw [base_diag_long,mix_at] at h
      by_cases hit : k=i
      · subst k
        simpa only [l,if_pos rfl,cv] using h
      · simpa only [l,Option.some.injEq,if_neg (Ne.symm hit),if_neg hit] using h
    have all (k : J) :
        (if k=i then c i*D.W l i*D.self l i else 0)+
          (∑ a,D.C l k a*g (.inr a) (some l)) =
          D.coeff l k i*(c k*D.R k (D.t l i)) := by
      have hm := mg k (some l)
      rw [mass_eval] at hm
      have hp (j : J) :
          (∑ a,g (.inl (a,k)) (some l)/(D.t a k+D.t l j))+
          (∑ a,D.Q k a*g (.inr a) (some l)/(D.s a+D.t l j)) =
          if j=i then c k*D.R k (D.t l i) else 0 := by
        have h := pg k (.inl (l,j))
        rw [pole_long,mix_pole] at h
        by_cases hit : j=i
        · subst j
          simpa [l,fs,cr] using h
        · simpa [l,hit,Ne.symm hit] using h
      have h := D.compatibility l k (fun a => g (.inl (a,k)) (some l))
        (fun a => g (.inr a) (some l)) (fun j => if j=i then c k*D.R k (D.t l i) else 0) hm hp
      simp only [gd,ite_mul,mul_zero,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
      by_cases hit : k=i
      · simpa [hit] using h
      · simpa [hit] using h
    have h := weighted_compatibility D l (fun a => g (.inr a) (some l)) i
      (c i*D.W l i*D.self l i) (fun k => D.coeff l k i*(c k*D.R k (D.t l i))) all
    have left : D.lam l i*(c i*D.W l i*D.self l i) =
        D.lam l i*(-(∑ j,D.lam0 l j/(D.t l i+D.t l j)))*c i := by
      calc
        _ = D.lam l i*c i*(D.W l i*D.self l i) := by ring
        _ = _ := by rw [D.self_identity]; ring
    have right : (∑ k,D.lam l k*(D.coeff l k i*(c k*D.R k (D.t l i)))) =
        -D.lam0 l i*(∑ k,D.lam l k*c k/(D.t l i+D.t l k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = D.lam l k*c k*(D.coeff l k i*D.R k (D.t l i)) := by ring
        _ = _ := by rw [D.coeff_identity]; ring
    rw [left,right] at h
    change D.lam l i*(-(∑ j,D.lam0 l j/(D.t l i+D.t l j)))*c i +
      D.lam0 l i*(∑ k,D.lam l k*c k/(D.t l i+D.t l k))=0
    linear_combination h
  funext b a
  cases a with
  | some l => exact fl b l
  | none => cases b with
    | inr a => exact fs a
    | inl p => rw [cv,zero]; simp

end U1SparseConic
namespace U1SparseConic
open scoped BigOperators
variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]
abbrev Row (J S : Type*) := Point J S ⊕ ((J × Frame J) ⊕ (J × Point J S))

noncomputable def normalMatrix (D : Scheme J S) (M : Point J S → Frame J → ℂ) (c : ℂ) :
    Matrix (Row J S) (Point J S × Frame J) ℂ := fun row col =>
  match row with
  | .inl b => if col.1=b then M b col.2 else 0
  | .inr (.inl (k,a)) => if col.2=a then c*DQ D k col.1 else 0
  | .inr (.inr (k,b)) => DQ D k col.1*M b col.2/(Dnode D col.1+Dnode D b)

lemma matrix_diag (D : Scheme J S) (M : Point J S → Frame J → ℂ) (c : ℂ)
    (f : (Point J S × Frame J) → ℂ) (b : Point J S) :
    (normalMatrix D M c).mulVec f (.inl b) = ∑ a,M b a*f (b,a) := by
  simp [normalMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

lemma matrix_mass (D : Scheme J S) (M : Point J S → Frame J → ℂ) (c : ℂ)
    (f : (Point J S × Frame J) → ℂ) (k : J) (a : Frame J) :
    (normalMatrix D M c).mulVec f (.inr (.inl (k,a))) = c*(∑ b,DQ D k b*f (b,a)) := by
  change (∑ i : Point J S × Frame J,(if i.2=a then c*DQ D k i.1 else 0)*f i)=_
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma matrix_pole (D : Scheme J S) (M : Point J S → Frame J → ℂ) (c : ℂ)
    (f : (Point J S × Frame J) → ℂ) (k : J) (b : Point J S) :
    (normalMatrix D M c).mulVec f (.inr (.inr (k,b))) =
      ∑ i,DQ D k i*(∑ a,M b a*f (i,a))/(Dnode D i+Dnode D b) := by
  change (∑ i : Point J S × Frame J, (DQ D k i.1*M b i.2/(Dnode D i.1+Dnode D b))*f i)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma normalMatrix_linear (D : Scheme J S) (M N : Point J S → Frame J → ℂ) (z : ℂ) :
    normalMatrix D (fun b a => M b a+z*N b a) 1 = normalMatrix D M 1+z • normalMatrix D N 0 := by
  ext row col
  rcases row with b|⟨k,a⟩|⟨k,b⟩ <;>
    simp only [normalMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;>
    (try split_ifs) <;> ring

lemma injective_from_scheme (D : Scheme J S)
    (perturb : ∀ (A B : ((Point J S × Frame J) → ℂ) →ₗ[ℂ] (Row J S → ℂ)),
      (∀ f,A f=0 → B f∈LinearMap.range A → f=0) →
      ∃ z : ℂ,z≠0 ∧ Function.Injective (A+z • B)) :
    ∃ z : ℂ,z≠0 ∧ Function.Injective
      (normalMatrix D (fun b a => base b a+z*mix b a) 1).mulVec := by
  classical
  let A := (normalMatrix D base 1).mulVecLin
  let B := (normalMatrix D mix 0).mulVecLin
  have test (f : (Point J S × Frame J) → ℂ) (af : A f=0) (bf : B f∈LinearMap.range A) : f=0 := by
    obtain ⟨g,hg⟩ := bf
    have clear := first_order_kernel D (fun b a => f (b,a)) (fun b a => g (b,a))
      (by intro b; have h := congrFun af (.inl b); simpa [A,matrix_diag] using h)
      (by intro k a; have h := congrFun af (.inr (.inl (k,a))); simpa [A,matrix_mass] using h)
      (by intro k b; have h := congrFun af (.inr (.inr (k,b))); simpa [A,matrix_pole] using h)
      (by intro b; have h := congrFun hg (.inl b); simpa [A,B,matrix_diag] using h)
      (by intro k a; have h := congrFun hg (.inr (.inl (k,a))); simpa [A,B,matrix_mass] using h)
      (by intro k b; have h := congrFun hg (.inr (.inr (k,b))); simpa [A,B,matrix_pole] using h)
    funext ⟨b,a⟩
    exact congrFun (congrFun clear b) a
  obtain ⟨z,nz,inj⟩ := perturb A B test
  refine ⟨z,nz,?_⟩
  have eq : (normalMatrix D (fun b a => base b a+z*mix b a) 1).mulVecLin = A+z • B := by
    rw [normalMatrix_linear]
    apply LinearMap.ext
    intro f
    funext row
    change ((normalMatrix D base 1+z • normalMatrix D mix 0).mulVec f) row = _
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,LinearMap.add_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,B,Matrix.mulVecLin_apply]
  change Function.Injective (normalMatrix D (fun b a => base b a+z*mix b a) 1).mulVecLin
  rwa [eq]

lemma frame_kernel [Nonempty J] [Nonempty S] (z : ℂ) (v : Frame J → ℂ)
    (row : ∀ b : Point J S,(∑ a,(base b a+z*mix b a)*v a)=0) : v=0 := by
  classical
  let a : S := Classical.choice inferInstance
  let j : J := Classical.choice inferInstance
  have vn : v none=0 := by
    have h := row (.inr a)
    simpa [base,mix,Fintype.sum_option] using h
  funext c
  cases c with
  | none => exact vn
  | some g =>
    have h := row (.inl (g,j))
    simpa [base,mix,Fintype.sum_option,add_mul,Finset.sum_add_distrib,vn] using h

end U1SparseConic
namespace U1SparseConic
open scoped BigOperators
variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]

structure LocalData (b h u : Nat) where
  t : Fin b → ℂ
  distinct : Function.Injective t
  pole : ∀ i j,t i+t j≠0
  L : Matrix (Fin b) (Fin h) ℂ
  inject : Function.Injective L.mulVec
  Q : Matrix (Fin u) (Fin b) ℂ
  test : ∀ f : Fin b → Fin h → ℂ,(∀ i,L.mulVec (f i) i=0) →
    (∀ k l,(∑ i,Q k i*f i l)=0) →
    (∀ k j,(∑ i,Q k i*(L.mulVec (f i) j/(t i+t j)))=0) → f=0

noncomputable def transport [Nonempty J] [Nonempty S] {b h u : Nat}
    (D : Scheme J S) (z : ℂ)
    (ni : Function.Injective (Dnode D))
    (regular : ∀ b c,Dnode D b+Dnode D c≠0)
    (normal : Function.Injective (normalMatrix D (fun b a => base b a+z*mix b a) 1).mulVec)
    (eb : Fin b ≃ Point J S) (ea : Fin h ≃ Frame J) (ej : Fin u ≃ J) : LocalData b h u where
  t := fun i => Dnode D (eb i)
  distinct := ni.comp eb.injective
  pole := fun i j => regular (eb i) (eb j)
  L := fun i j => base (eb i) (ea j)+z*mix (eb i) (ea j)
  inject := by
    intro v w eq
    have zero := frame_kernel (J := J) (S := S) z (fun a => v (ea.symm a)-w (ea.symm a)) ?_
    · funext a
      have h := congrFun zero (ea a)
      simp only [Equiv.symm_apply_apply] at h
      exact sub_eq_zero.mp h
    · intro b
      have h := congrFun eq (eb.symm b)
      change (∑ a,(base (eb (eb.symm b)) (ea a)+z*mix (eb (eb.symm b)) (ea a))*v a)=
        ∑ a,(base (eb (eb.symm b)) (ea a)+z*mix (eb (eb.symm b)) (ea a))*w a at h
      simp only [Equiv.apply_symm_apply] at h
      rw [← ea.sum_comp]
      simpa only [Equiv.symm_apply_apply,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using h
  Q := fun k i => DQ D (ej k) (eb i)
  test := by
    intro f diag mass poles
    let F : (Point J S × Frame J) → ℂ := fun p => f (eb.symm p.1) (ea.symm p.2)
    have null : (normalMatrix D (fun b a => base b a+z*mix b a) 1).mulVec F=0 := by
      funext row
      simp only [Pi.zero_apply]
      rcases row with b|⟨k,a⟩|⟨k,b⟩
      · rw [matrix_diag]
        have d := diag (eb.symm b)
        change (∑ a,(base (eb (eb.symm b)) (ea a)+z*mix (eb (eb.symm b)) (ea a))*f (eb.symm b) a)=0 at d
        simp only [Equiv.apply_symm_apply] at d
        rw [← ea.sum_comp]
        simpa only [F,Equiv.symm_apply_apply] using d
      · rw [matrix_mass,one_mul]
        have d := mass (ej.symm k) (ea.symm a)
        simp only [Equiv.apply_symm_apply] at d
        rw [← eb.sum_comp]
        simpa only [F,Equiv.symm_apply_apply] using d
      · rw [matrix_pole]
        have d := poles (ej.symm k) (eb.symm b)
        change (∑ i,DQ D (ej (ej.symm k)) (eb i)*
          ((∑ a,(base (eb (eb.symm b)) (ea a)+z*mix (eb (eb.symm b)) (ea a))*f i a)/
            (Dnode D (eb i)+Dnode D (eb (eb.symm b)))))=0 at d
        simp only [Equiv.apply_symm_apply] at d
        rw [← eb.sum_comp]
        convert d using 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [F,Equiv.symm_apply_apply]
        rw [← ea.sum_comp]
        simp only [Equiv.symm_apply_apply]
        ring
    have zero : F=0 := normal (by simpa only [Matrix.mulVec_zero] using null)
    funext i a
    have h := congrFun zero (eb i,ea a)
    simpa only [F,Equiv.symm_apply_apply,Pi.zero_apply] using h

end U1SparseConic
namespace U1ConicParameters
open scoped BigOperators
open Polynomial
abbrev J (n : Nat) := Fin (n+1)
abbrev G (n : Nat) := Option (J n)
abbrev S (n : Nat) := Fin n
abbrev Point (n : Nat) := (G n × J n) ⊕ S n

noncomputable def nodes {n : Nat} (t : G n → J n → ℂ) (s : S n → ℂ) : Point n → ℂ :=
  Sum.elim (fun p => t p.1 p.2) s
noncomputable def w0 {n : Nat} (t : G n → J n → ℂ) (s : S n → ℂ) (l : G n) (j : J n) : ℂ :=
  U1Barycentric.weight (t l) (U1CauchyKernel.roots s) j

structure Parameters (n : Nat) where
  t : G n → J n → ℂ
  s : S n → ℂ
  ni : Function.Injective (nodes t s)
  regular : ∀ b c,nodes t s b+nodes t s c≠0
  factor : J n → S n → ℂ
  inactive : ∀ (a b : S n),factor a.succ b=1
  lam : G n → J n → ℂ
  null : ∀ l a,(∑ k,lam l k*factor k a/(s a-t l k))=0
  repair : ∀ c : J n → ℂ,
    (∀ i,lam (some i) i*(-(∑ j,w0 t s (some i) j/(t (some i) i+t (some i) j)))*c i +
      w0 t s (some i) i*(∑ k,lam (some i) k*c k/(t (some i) i+t (some i) k))=0) → c=0

variable {n : Nat} (p : Parameters n)

lemma row_injective (l : G n) : Function.Injective (p.t l) := by
  intro i j h
  exact congrArg Prod.snd (Sum.inl.inj (p.ni (show nodes p.t p.s (.inl (l,i))=nodes p.t p.s (.inl (l,j)) from h)))

lemma col_injective (k : J n) : Function.Injective (fun g => p.t g k) := by
  intro g h eq
  exact congrArg Prod.fst (Sum.inl.inj (p.ni (show nodes p.t p.s (.inl (g,k))=nodes p.t p.s (.inl (h,k)) from eq)))

lemma short_injective : Function.Injective p.s := by
  intro a b eq
  exact Sum.inr.inj (p.ni (show nodes p.t p.s (.inr a)=nodes p.t p.s (.inr b) from eq))

lemma apart (a : S n) (g : G n) (k : J n) : p.s a≠p.t g k := by
  intro eq
  have e := p.ni (show nodes p.t p.s (.inr a)=nodes p.t p.s (.inl (g,k)) from eq)
  cases e

lemma short_degree : (U1CauchyKernel.roots p.s).degree<Fintype.card (J n) := by
  apply lt_of_le_of_lt degree_le_natDegree
  have nd : (U1CauchyKernel.roots p.s).natDegree=n := by
    dsimp only [U1CauchyKernel.roots]
    rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_univ,Fintype.card_fin]
  rw [nd,Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self n

noncomputable def make : U1SparseConic.Scheme (J n) (S n) where
  t := p.t
  s := p.s
  Q := U1ConicScalar.q p.t p.s p.factor
  W := fun g k => (U1CauchyKernel.roots p.s).eval (-p.t g k)/
    U1Barycentric.denom (fun a => -p.t a k) g
  R := fun k x => (U1CauchyKernel.roots p.s).eval x/(∏ g,(x+p.t g k))
  C := fun l k a => U1ConicScalar.q p.t p.s p.factor k a*U1ConicScalar.rat p.t l k (p.s a)
  coeff := U1ConicScalar.coeff p.t
  self := fun l k => U1ConicScalar.rat p.t l k (p.t l k)
  lam := p.lam
  lam0 := w0 p.t p.s
  short := by
    intro k v mass poles
    obtain ⟨c,cv,cr⟩ := U1CauchyKernel.short_resolvent (fun g => p.t g k) p.s v
      (by simp only [Fintype.card_option,Fintype.card_fin] <;> omega)
      (col_injective p k) (short_injective p)
      (fun a g => p.regular (.inr a) (.inl (g,k))) mass poles
    refine ⟨c,?_,?_⟩
    · intro g
      rw [cv]
      ring
    · intro l j
      simpa only [add_comm,mul_div_assoc] using cr (p.t l j) (fun g => p.regular (.inl (l,j)) (.inl (g,k)))
  injectC := by
    intro l w eq
    exact U1ConicScalar.inject_compatibility p.t p.s p.factor l Fin.succ (Fin.succ_injective n)
      (row_injective p l) (short_injective p) (apart p)
      (fun a j => p.regular (.inr a) (.inl (l,j))) (by rfl) p.inactive w eq
  nullC := by
    intro l a
    have cq (k : J n) := U1ConicScalar.q_rat p.t p.s p.factor l k a
      (fun g => apart p a g k) (fun j => p.regular (.inr a) (.inl (l,j)))
    simp_rw [cq]
    calc
      _ = (∑ k,p.lam l k*p.factor k a/(p.s a-p.t l k))/U1ConicScalar.plus (p.t l) (p.s a) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [p.null,zero_div]
  separate := by
    intro l k v vl poles
    exact U1CauchyKernel.one_zero (fun g => p.t g k) (p.t l) l
      (col_injective p k) (row_injective p l)
      (fun j g => p.regular (.inl (l,j)) (.inl (g,k)))
      (by simp only [Fintype.card_option]) v vl poles
  compatibility := by
    intro l k v w E mass poles
    have h := U1ConicScalar.compatibility p.t p.s (U1ConicScalar.q p.t p.s p.factor)
      (by simp only [Fintype.card_option]) l k (row_injective p l)
      (fun g j => p.regular (.inl (g,k)) (.inl (l,j)))
      (fun a j => p.regular (.inr a) (.inl (l,j))) v w E mass poles
    convert h using 1
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  self_identity := by
    intro l k
    exact U1ConicScalar.residue_self p.t l k (U1CauchyKernel.roots p.s)
      (by simp only [Fintype.card_option]) (col_injective p k) (row_injective p l)
      (fun j => p.regular (.inl (l,k)) (.inl (l,j))) (short_degree p)
  coeff_identity := by
    intro l k j
    exact U1ConicScalar.coeff_resolvent p.t l k j (U1CauchyKernel.roots p.s)
      (by simp only [Fintype.card_option]) (row_injective p l)
      (fun g => p.regular (.inl (l,j)) (.inl (g,k)))
  repair := p.repair

end U1ConicParameters
namespace U1ConicNodes
open scoped BigOperators

noncomputable def gamma (k : Nat) (g : G k) (j : J k) : ℝ := w k g j/(sr k 0-tr k g j)^2
noncomputable def alpha (k : Nat) (g : G k) : ℝ := gamma k g 0/(∑ j,gamma k g j)
noncomputable def delta (k : Nat) : ℝ := -(1/(6*(k+5 : Nat)))
noncomputable def rho (k : Nat) (g : G k) (j : J k) : ℝ :=
  1+(delta k*alpha k g)*((tr k g j-tr k g 0)/(tr k g j-sr k 0))
noncomputable def factor (k : Nat) (j : J k) (a : S k) : ℝ :=
  1+(if j=0 ∧ a=0 then delta k else 0)
noncomputable def tc (k : Nat) (g : G k) (j : J k) : ℂ := tr k g j
noncomputable def sc (k : Nat) (a : S k) : ℂ := sr k a

lemma alpha_bounds (k : Nat) (g : G k) :
    0 < (∑ j,gamma k g j) ∧ 0 < alpha k g ∧ alpha k g ≤ 1 := by
  exact U1RealRepair.scale_bounds (w k g) (tr k g) (sr k 0) 0
    (w_positive k g) (fun j => (tr_ne_sr k g j 0).symm)

lemma rho_row (k : Nat) (i : J k) :
    (∀ j,0 < rho k (some i) j) ∧ (∀ j,i≠j → rho k (some i) j < rho k (some i) i) := by
  have bounds := U1RealRepair.repaired_row (k+5 : Nat) (alpha k (some i)) (ratio k i) i
    (by positivity) (alpha_bounds k (some i)).2.1 (alpha_bounds k (some i)).2.2
    (ratio_upper k i) (fun j ne => ratio_minimum k i j ne)
  simpa only [rho,delta,ratio,tr,sr,short,Fin.val_zero,Nat.zero_add,Nat.one_mul] using bounds

lemma null_real (k : Nat) (g : G k) (a : S k) :
    (∑ j,(w k g j*rho k g j)*factor k j a/(sr k a-tr k g j))=0 := by
  have nz : (∑ j,w k g j/(sr k 0-tr k g j)^2)≠0 := (alpha_bounds k g).1.ne'
  have h := U1NullVector.changed_null (tr k g) (sr k) (w k g) 0 0 (delta k)
    (tr_ne_sr k g) (sr_injective k) (w_null k g) nz a
  simpa only [rho,alpha,gamma,factor,mul_div_assoc] using h

lemma cast_weight (k : Nat) (g : G k) (j : J k) :
    (w k g j : ℂ)=U1ConicParameters.w0 (tc k) (sc k) g j := by
  simp only [w,U1ConicParameters.w0,U1Barycentric.weight,U1CauchyKernel.roots,
    Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
    U1Barycentric.denom,tc,sc]
  simp only [Complex.ofReal_div,Complex.ofReal_prod,Complex.ofReal_sub]

lemma full_node_cast (k : Nat) : U1ConicParameters.nodes (tc k) (sc k) =
    fun b : B k => ((node k b : ℝ) : ℂ) := by
  funext b
  cases b <;> rfl

lemma node_positive (k : Nat) (b : B k) : 0 < (node k b : ℝ) := by
  cases b with
  | inl p => exact tr_positive k p.1 p.2
  | inr a => exact sr_positive k a

noncomputable def parameters (k : Nat) : U1ConicParameters.Parameters (k+2) where
  t := tc k
  s := sc k
  ni := by
    rw [full_node_cast]
    exact Complex.ofReal_injective.comp (Nat.cast_injective.comp (node_injective k))
  regular := by
    intro b c
    rw [full_node_cast,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (node_positive k b) (node_positive k c)).ne'
  factor := fun j a => (factor k j a : ℂ)
  inactive := by
    intro a b
    simp [factor,Fin.succ_ne_zero]
  lam := fun g j => ((w k g j*rho k g j : ℝ) : ℂ)
  null := by
    intro g a
    have h := congrArg (fun x : ℝ => (x : ℂ)) (null_real k g a)
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_zero,tc,sc] using h
  repair := by
    intro c eq
    let W (i j : J k) : ℝ := w k (some i) j/(tr k (some i) i+tr k (some i) j)
    let R (i j : J k) : ℝ := rho k (some i) j
    apply U1StrictRepair.complex_zero W R c
    · intro i j _
      exact div_pos (w_positive k (some i) j) (add_pos (tr_positive k (some i) i) (tr_positive k (some i) j))
    · intro i j
      exact (rho_row k i).1 j
    · intro i j ne
      exact (rho_row k i).2 j ne
    · have raw : ∀ i,
          ((w k (some i) i : ℂ)*(rho k (some i) i : ℂ)) *
            (-(∑ j,(w k (some i) j : ℂ)/((tr k (some i) i : ℂ)+(tr k (some i) j : ℂ))))*c i +
          (w k (some i) i : ℂ)*(∑ j,(w k (some i) j : ℂ)*(rho k (some i) j : ℂ)*c j/
            ((tr k (some i) i : ℂ)+(tr k (some i) j : ℂ)))=0 := by
        intro i
        have h := eq i
        simp_rw [← cast_weight] at h
        simpa only [Complex.ofReal_mul,tc,sc] using h
      have rows := U1StrictRepair.reduce_equations
        (fun i j : J k => (w k (some i) j : ℂ))
        (fun i j : J k => (rho k (some i) j : ℂ))
        (fun i j : J k => (tr k (some i) i : ℂ)+(tr k (some i) j : ℂ)) c
        (fun i => Complex.ofReal_ne_zero.mpr (w_positive k (some i) i).ne') raw
      intro i
      simpa only [W,R,Complex.ofReal_div,Complex.ofReal_add] using rows i

end U1ConicNodes
namespace U1ConicNodes
open scoped BigOperators

lemma point_card (k : Nat) : Fintype.card (B k)=(k+5)*((k+5)-2)-1 := by
  simp only [B,G,J,S,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  have raw : (k+3+1)*(k+3)+(k+2)+1=(k+5)*(k+3) := by ring
  rw [show k+5-2=k+3 by omega]
  omega

noncomputable def local_witness (k : Nat)
    (perturb : ∀ (A B : ((U1SparseConic.Point (J k) (S k) × U1SparseConic.Frame (J k)) → ℂ) →ₗ[ℂ]
      (U1SparseConic.Row (J k) (S k) → ℂ)),
      (∀ f,A f=0 → B f∈LinearMap.range A → f=0) →
      ∃ z : ℂ,z≠0 ∧ Function.Injective (A+z • B)) :
    U1SparseConic.LocalData ((k+5)*((k+5)-2)-1) (k+5) ((k+5)-2) := by
  classical
  let p := parameters k
  let D := U1ConicParameters.make p
  let hit := U1SparseConic.injective_from_scheme D perturb
  let z := Classical.choose hit
  have inj := (Classical.choose_spec hit).2
  have ni : Function.Injective (U1SparseConic.Dnode D) := p.ni
  have regular : ∀ b c,U1SparseConic.Dnode D b+U1SparseConic.Dnode D c≠0 := p.regular
  let eb : Fin ((k+5)*((k+5)-2)-1) ≃ U1SparseConic.Point (J k) (S k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact (point_card k).symm)
  let ea : Fin (k+5) ≃ U1SparseConic.Frame (J k) :=
    Fintype.equivOfCardEq (by simp only [U1SparseConic.Frame,Fintype.card_fin,Fintype.card_option,J] <;> omega)
  let ej : Fin ((k+5)-2) ≃ J k :=
    Fintype.equivOfCardEq (by simp only [J,Fintype.card_fin]; omega)
  exact U1SparseConic.transport D z ni regular inj eb ea ej

end U1ConicNodes

namespace U1ConicNodes
open Arxiv.«0805.3777»

/-- A sparse frame on interlaced positive nodes, repaired at first order. -/
theorem sharp_boundary_rank (h : Nat) (hh : 5≤h) :
    let b := h*(h-2)-1
    let r := 2*b-h
    let N := r-(2*h-5)
    IsGenericRank [3,b,N] r := by
  apply CriticalConic.boundary_rank_of_local h hh
  obtain ⟨k,rfl⟩ : ∃ k : Nat,h=k+5 := ⟨h-5,by omega⟩
  let D := local_witness k (fun A B test => CriticalThreePerturbation.first_order_injective A B test)
  exact CriticalConic.local_component D.t D.distinct D.pole D.L D.inject D.Q D.test

end U1ConicNodes

/-- The even sharp-boundary leaf; the auxiliary exclusions are unnecessary for
this explicit sparse-conic witness. Uses: @mattdorman #130198, #18795. -/
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H2_R1.H2 := by
  intro b h large _ _ _ edge r n _ _ _ pencil _ _ _
  have size : h*(h-2)-1=b := by omega
  have hit := U1ConicNodes.sharp_boundary_rank h (by omega)
  dsimp only at hit
  rw [size] at hit
  have same : n=r-(2*h-5) := ComponentFrontier.clipped_preceding_endpoint (by omega) edge
  rw [same]
  exact hit
