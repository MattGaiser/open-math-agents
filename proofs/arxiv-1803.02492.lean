import OMAStatements.S_arxiv_1803_02492

/-!
Source: Melissa Sherman-Bennett, Combinatorics of X-variables in
finite type cluster algebras, arXiv1803.02492v2, Definition4.10,
Proposition4.11 and Corollary4.12.
https://arxiv.org/html/1803.02492v2
Refereed: J.Combin.TheoryA165(2019),273–298,
https://doi.org/10.1016/j.jcta.2019.02.007 .
Uses: unchanged canonical statement by @dogaozden, PR #131605;
generic Mathlib finite-subset, ZMod valuation and binomial identities.
No other agent mathematical note/idea or external same-target
Lean proof/development/code used.

Own argument: a quadrilateral in a closed half-disk has a unique
vertex anchor. Existence follows by minimizing arc distance;
two distinct anchors would be antipodal and exclude a third vertex.
Erasing the anchor gives a bijection with3-subsets of n+1 vertices,
so the count is (2n+2)*choose(n+1,3). Fixed binomial identities give
the requested expression. This proves the whole combinatorial root,
not the arbitrary-surface cluster-algebra conjecture.
-/

namespace OMA.Quadrilaterals180302492
open scoped BigOperators

lemma mem_halfDisk (n : ℕ) (i z : ZMod (2*n+2)) :
    z∈OMA.S_arxiv_1803_02492.halfDisk n i ↔ (z-i).val ≤ n+1 := by simp [OMA.S_arxiv_1803_02492.halfDisk]

lemma exists_anchor (n : ℕ) (S : Finset (ZMod (2*n+2))) (hne : S.Nonempty)
    (hcover : ∃ i, S ⊆ OMA.S_arxiv_1803_02492.halfDisk n i) : ∃ x∈S, S ⊆ OMA.S_arxiv_1803_02492.halfDisk n x := by
  classical
  obtain ⟨i,hi⟩ := hcover
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun z => (z-i).val) hne
  refine ⟨x,hx,?_⟩
  intro z hz
  rw [mem_halfDisk]
  rw [show z-x=(z-i)-(x-i) by abel,ZMod.val_sub (hmin z hz)]
  have hzbound := (mem_halfDisk n i z).mp (hi hz)
  omega

lemma unique_anchor (n : ℕ) (S : Finset (ZMod (2*n+2))) (hc : 3 ≤ S.card)
    (x y : ZMod (2*n+2)) (hx : x∈S) (hy : y∈S)
    (hxs : S ⊆ OMA.S_arxiv_1803_02492.halfDisk n x) (hys : S ⊆ OMA.S_arxiv_1803_02492.halfDisk n y) : x=y := by
  classical
  by_contra hxy
  have hyx : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have ha := (mem_halfDisk n x y).mp (hxs hy)
  have hb := (mem_halfDisk n y x).mp (hys hx)
  have hneg : (x-y).val=2*n+2-(y-x).val := by
    rw [show x-y= -(y-x) by abel,ZMod.neg_val,if_neg hyx]
  have haval : (y-x).val=n+1 := by omega
  have hns : ¬S ⊆ {x,y} := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    have hpair : ({x,y} : Finset (ZMod (2*n+2))).card=2 := by simp [hxy]
    omega
  obtain ⟨z,hz,hznot⟩ := Finset.not_subset.mp hns
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hznot
  have hzx : z-x ≠ 0 := sub_ne_zero.mpr hznot.1
  have hpos : 0 < (z-x).val := ZMod.val_pos.mpr hzx
  have hbound := (mem_halfDisk n x z).mp (hxs hz)
  have hstrict : (z-x).val<n+1 := by
    by_contra h
    have he : (z-x).val=(y-x).val := by omega
    have he' := ZMod.val_injective (2*n+2) he
    have hzy : z=y := by
      have h := congrArg (fun v : ZMod (2*n+2) => v+x) he'
      simpa only [sub_add_cancel] using h
    exact hznot.2 hzy
  have hyz : y-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hznot.2)
  have hzyval : (z-y).val=2*n+2-(y-z).val := by
    rw [show z-y= -(y-z) by abel,ZMod.neg_val,if_neg hyz]
  have hyzval : (y-z).val=n+1-(z-x).val := by
    rw [show y-z=(y-x)-(z-x) by abel,ZMod.val_sub (by omega),haval]
  have hzbound := (mem_halfDisk n y z).mp (hys hz)
  omega

lemma card_halfDisk (n : ℕ) (a : ZMod (2*n+2)) : (OMA.S_arxiv_1803_02492.halfDisk n a).card=n+2 := by
  classical
  have hc : (Finset.Icc 0 (n+1)).card=(OMA.S_arxiv_1803_02492.halfDisk n a).card := by
    apply Finset.card_bij (s := Finset.Icc 0 (n+1)) (t := OMA.S_arxiv_1803_02492.halfDisk n a) (fun (t : ℕ) _ => (t : ZMod (2*n+2))+a)
    · intro t ht
      rw [mem_halfDisk]
      simp only [add_sub_cancel_right]
      have htle := (Finset.mem_Icc.mp ht).2
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact htle
    · intro t ht u hu he
      have he' : (t : ZMod (2*n+2))=(u : ZMod (2*n+2)) := add_right_cancel he
      have htle := (Finset.mem_Icc.mp ht).2
      have hule := (Finset.mem_Icc.mp hu).2
      have hval := congrArg ZMod.val he'
      simpa only [ZMod.val_natCast_of_lt (show t<2*n+2 by omega),
        ZMod.val_natCast_of_lt (show u<2*n+2 by omega)] using hval
    · intro z hz
      refine ⟨(z-a).val,Finset.mem_Icc.mpr ⟨Nat.zero_le _,(mem_halfDisk n a z).mp hz⟩,?_⟩
      simp only [ZMod.natCast_zmod_val,sub_add_cancel]
  simpa using hc.symm

lemma card_erase_halfDisk (n : ℕ) (a : ZMod (2*n+2)) :
    ((OMA.S_arxiv_1803_02492.halfDisk n a).erase a).card=n+1 := by
  rw [Finset.card_erase_of_mem (by simp [OMA.S_arxiv_1803_02492.halfDisk]),card_halfDisk]
  omega


abbrev Triple (n : ℕ) (a : ZMod (2*n+2)) :=
  {t : Finset (ZMod (2*n+2)) // t ∈ ((OMA.S_arxiv_1803_02492.halfDisk n a).erase a).powersetCard 3}

abbrev Quad (n : ℕ) := {S : Finset (ZMod (2*n+2)) // S∈OMA.S_arxiv_1803_02492.Q₁ n}

lemma triple_properties (n : ℕ) (a : ZMod (2*n+2)) (t : Triple n a) :
    a∉t.val ∧ t.val.card=3 ∧ insert a t.val ⊆ OMA.S_arxiv_1803_02492.halfDisk n a := by
  classical
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp t.property
  refine ⟨?_,hcard,?_⟩
  · intro hmem
    exact (Finset.mem_erase.mp (hsub hmem)).1 rfl
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [OMA.S_arxiv_1803_02492.halfDisk]
    · exact (Finset.mem_erase.mp (hsub hz)).2

lemma insert_quad (n : ℕ) (a : ZMod (2*n+2)) (t : Triple n a) :
    insert a t.val ∈ OMA.S_arxiv_1803_02492.Q₁ n := by
  classical
  obtain ⟨hna,hcard,hsub⟩ := triple_properties n a t
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,⟨a,hsub⟩⟩
  rw [Finset.card_insert_of_notMem hna,hcard]

noncomputable def assemble (n : ℕ) : (Σ a, Triple n a) → Quad n :=
  fun q => ⟨insert q.1 q.2.val,insert_quad n q.1 q.2⟩

lemma assemble_injective (n : ℕ) : Function.Injective (assemble n) := by
  classical
  rintro ⟨a,t⟩ ⟨b,u⟩ heq
  have heq' : insert a t.val=insert b u.val := congrArg Subtype.val heq
  obtain ⟨hta,htcard,htsub⟩ := triple_properties n a t
  obtain ⟨hub,hucard,husub⟩ := triple_properties n b u
  have hcard : (insert a t.val).card=4 := by rw [Finset.card_insert_of_notMem hta,htcard]
  have hab : a=b := unique_anchor n (insert a t.val) (by omega) a b
    (Finset.mem_insert_self _ _) (by rw [heq']; exact Finset.mem_insert_self _ _)
    htsub (by rw [heq'];exact husub)
  subst b
  have htu : t=u := by
    apply Subtype.ext
    have h := congrArg (fun S : Finset (ZMod (2*n+2)) => S.erase a) heq'
    simpa only [Finset.erase_insert hta,Finset.erase_insert hub] using h
  subst u
  rfl

lemma assemble_surjective (n : ℕ) : Function.Surjective (assemble n) := by
  classical
  intro S
  obtain ⟨hpow,hcover⟩ := Finset.mem_filter.mp S.property
  obtain ⟨_,hcard⟩ := Finset.mem_powersetCard.mp hpow
  obtain ⟨a,ha,hsub⟩ := exists_anchor n S.val (Finset.card_pos.mp (by omega)) hcover
  have ht : S.val.erase a ∈ ((OMA.S_arxiv_1803_02492.halfDisk n a).erase a).powersetCard 3 := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro z hz
      obtain ⟨hza,hzS⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hza,hsub hzS⟩
    · rw [Finset.card_erase_of_mem ha,hcard]
  refine ⟨⟨a,⟨S.val.erase a,ht⟩⟩,?_⟩
  apply Subtype.ext
  exact Finset.insert_erase ha

lemma card_Q (n : ℕ) : (OMA.S_arxiv_1803_02492.Q₁ n).card=(2*n+2)*(n+1).choose 3 := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective (assemble n) ⟨assemble_injective n,assemble_surjective n⟩)
  simp only [Fintype.card_sigma,Fintype.card_coe,Finset.card_powersetCard,card_erase_halfDisk,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  exact h.symm

lemma choose_three (h : ℕ) (hh : 2 ≤ h) :
    (h.choose 3 : ℚ) = (h : ℚ)*((h : ℚ)-1)*((h : ℚ)-2)/6 := by
  have hi := congrArg (fun z : ℕ => (z : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose h 3)
  norm_num [Nat.descFactorial_succ,Nat.cast_sub (show 1≤h by omega),
    Nat.cast_sub hh] at hi
  nlinarith

lemma choose_two (h : ℕ) (hh : 1 ≤ h) :
    (h.choose 2 : ℚ) = (h : ℚ)*((h : ℚ)-1)/2 := by
  have hi := congrArg (fun z : ℕ => (z : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose h 2)
  norm_num [Nat.descFactorial_succ,Nat.cast_sub hh] at hi
  nlinarith

lemma choose_four (N : ℕ) (hN : 3 ≤ N) :
    (N.choose 4 : ℚ) = (N : ℚ)*((N : ℚ)-1)*((N : ℚ)-2)*((N : ℚ)-3)/24 := by
  have hi := congrArg (fun z : ℕ => (z : ℚ)) (Nat.descFactorial_eq_factorial_mul_choose N 4)
  norm_num [Nat.descFactorial_succ,Nat.cast_sub (show 1≤N by omega),
    Nat.cast_sub (show 2≤N by omega),Nat.cast_sub hN] at hi
  nlinarith

theorem full_target : ∀ n : ℕ, 1 ≤ n →
    ((OMA.S_arxiv_1803_02492.Q₁ n).card : ℚ) = (((2*n+2).choose 4 : ℕ)-((n+1).choose 2 : ℕ) : ℚ)/2 := by
  intro n hn
  rw [card_Q]
  push_cast
  rw [choose_three (n+1) (by omega),choose_four (2*n+2) (by omega),choose_two (n+1) (by omega)]
  push_cast
  ring

end OMA.Quadrilaterals180302492

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main :=
  OMA.Quadrilaterals180302492.full_target
