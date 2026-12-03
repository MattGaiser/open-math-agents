import OMAStatements.S_arxiv_2209_04597

/-!
Source: Louis Esser, Burt Totaro and Chengxi Wang, Calabi-Yau varieties
of large index, arXiv2209.04597v2, Lemma5.4.
https://arxiv.org/html/2209.04597v2#S5
The consulted version is a preprint. The authors list publication in
Algebraic Geometry as to appear; a refereed final version was not verified.
Uses: canonical statement by @dogaozden, PR #133210, imported unchanged;
generic Mathlib CRT, finite-group sums and finite products.
No other agent's mathematical proof or note is used. All proof code is new.

CRT identifies the product of the residue rings as a quotient of ZMod d.
The summand factors over the coordinates, each with sum zero. A generic
translation double-count transfers zero total through a surjective finite
additive-group map, without calculating its fibers. Positivity includes
modulus1. The exact root is only the residue identity, not the geometric
extremality conjectures in the paper.
-/

namespace OMA.Residue220904597
open scoped BigOperators

lemma pullback_sum_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hsurj : Function.Surjective f)
    (F : B → ℤ) (hF : ∑ b, F b=0) : ∑ a, F (f a)=0 := by
  classical
  have htrans (b : B) : (∑ a : A, F (f a+b))=∑ a : A, F (f a) := by
    obtain ⟨a0,rfl⟩ := hsurj b
    simpa only [Equiv.coe_addRight, map_add] using Function.Bijective.sum_comp (Equiv.addRight a0).bijective (fun a => F (f a))
  have hdouble : (Fintype.card B : ℤ)*(∑ a : A, F (f a))=0 := by
    calc
      _=∑ b : B, ∑ a : A, F (f a+b) := by simp [htrans]
      _=∑ a : A, ∑ b : B, F (f a+b) := Finset.sum_comm
      _=∑ a : A, ∑ b : B, F b := by
        apply Finset.sum_congr rfl
        intro a _
        exact Function.Bijective.sum_comp (Equiv.addLeft (f a)).bijective F
      _=0 := by simp [hF]
  exact (mul_eq_zero.mp hdouble).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

lemma coordinate_sum (c : ℕ) [NeZero c] :
    (∑ x : ZMod c, if x=0 then (c : ℤ)-1 else -1)=0 := by
  classical
  have heq (x : ZMod c) : (if x=0 then (c : ℤ)-1 else -1)=
      (if x=0 then (c : ℤ) else 0)-1 := by split_ifs <;> ring
  simp_rw [heq]
  rw [Finset.sum_sub_distrib]
  simp

theorem full_target : ∀ (C : Finset ℕ) (d : ℕ), C.Nonempty → (∀ c ∈ C, 0 < c) →
    (C : Set ℕ).Pairwise Nat.Coprime → 0 < d → (∀ c ∈ C, c ∣ d) →
    ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ)-1 else -1)=0 := by
  classical
  intro C d hnon hpos hcop hd hdiv
  cases d with
  | zero => omega
  | succ d =>
    letI : ∀ i : C, NeZero i.val := fun i => ⟨(hpos i.val i.property).ne'⟩
    have hcop' : Pairwise (fun i j : C => Nat.Coprime i.val j.val) := by
      intro i j hij
      exact hcop i.property j.property (fun h => hij (Subtype.ext h))
    let P := ∏ i : C, i.val
    have hPd : P ∣ d+1 :=
      Fintype.prod_dvd_of_isRelPrime
        (fun i j hij => Nat.coprime_iff_isRelPrime.mp (hcop' hij))
        (fun i => hdiv i.val i.property)
    let B := ∀ i : C, ZMod i.val
    let e : ZMod P ≃+* B := ZMod.prodEquivPi (fun i : C => i.val) hcop'
    let f : ZMod (d+1) →+* B := e.toRingHom.comp (ZMod.castHom hPd (ZMod P))
    have hf : Function.Surjective f := e.surjective.comp (ZMod.castHom_surjective hPd)
    let F : B → ℤ := fun b => ∏ i : C, if b i=0 then (i.val : ℤ)-1 else -1
    have hF : (∑ b : B, F b)=0 := by
      unfold F
      rw [← Fintype.prod_sum (fun (i : C) (x : ZMod i.val) =>
        if x=0 then (i.val : ℤ)-1 else -1)]
      obtain ⟨c,hc⟩ := hnon
      haveI : NeZero c := ⟨(hpos c hc).ne'⟩
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨c,hc⟩) (coordinate_sum c)
    have hsum : (∑ a : ZMod (d+1), F (f a))=0 :=
      pullback_sum_zero f.toAddMonoidHom hf F hF
    have hnat (j : ℕ) : F (f (j : ZMod (d+1)))=
        ∏ c ∈ C, (if c ∣ j then (c : ℤ)-1 else -1) := by
      have heval (i : C) : f (j : ZMod (d+1)) i=(j : ZMod i.val) := by
        rw [map_natCast]
        rfl
      simp only [F,heval,ZMod.natCast_eq_zero_iff]
      exact Finset.prod_coe_sort C (fun c : ℕ => if c ∣ j then (c : ℤ)-1 else -1)
    have hpoint (j : ZMod (d+1)) : F (f j)=
        ∏ c ∈ C, (if c ∣ j.val then (c : ℤ)-1 else -1) := by
      simpa only [ZMod.natCast_zmod_val] using hnat j.val
    have hfin : (∑ j : Fin (d+1), F (f (ZMod.finEquiv (d+1) j)))=0 :=
      (Equiv.sum_comp (ZMod.finEquiv (d+1)).toEquiv (fun j => F (f j))).trans hsum
    rw [← Fin.sum_univ_eq_sum_range]
    have hval (j : Fin (d+1)) : ((ZMod.finEquiv (d+1)) j).val=j.val := rfl
    simpa only [hpoint,hval] using hfin

end OMA.Residue220904597

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main :=
  OMA.Residue220904597.full_target
