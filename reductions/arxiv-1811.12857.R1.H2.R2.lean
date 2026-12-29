import OMAReductions.R_arxiv_1811_12857_R1

namespace OMA.R_arxiv_1811_12857_R1_H2_R2
open OMA.S_arxiv_1811_12857 MvPowerSeries
open scoped Classical

/- Each n by kn footprint carries n² translated copies of a transversal.
   We use the third coordinate for heights. -/
theorem periods {H : Type} [AddCommGroup H] [Fintype H] (a b c : H)
    (hs : a + b + c = 0) (hg : AddSubgroup.closure ({a,b,c} : Set H) = ⊤) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ l • c = 0 ∧ Function.Bijective
      (fun p : Fin k × Fin l => p.1.val • b + p.2.val • c) := by
  let S := AddSubgroup.zmultiples c
  let π := QuotientAddGroup.mk' S
  have hz : π c = 0 := (QuotientAddGroup.eq_zero_iff c).mpr (AddSubgroup.mem_zmultiples c)
  have htop : (AddSubgroup.zmultiples (π b)).comap π = ⊤ := by
    apply top_unique
    rw [← hg, AddSubgroup.closure_le]
    have hb : b ∈ (AddSubgroup.zmultiples (π b)).comap π := AddSubgroup.mem_zmultiples _
    have hc : c ∈ (AddSubgroup.zmultiples (π b)).comap π := by
      change π c ∈ AddSubgroup.zmultiples (π b)
      rw [hz]
      exact zero_mem _
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [show x = -(b+c) by exact eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])]
      exact neg_mem (add_mem hb hc)
    · exact hb
    · exact hc
  refine ⟨addOrderOf (π b), addOrderOf c, addOrderOf_pos _, addOrderOf_pos _,
    addOrderOf_nsmul_eq_zero _, ?_, ?_⟩
  · rintro ⟨u,v⟩ ⟨s,t⟩ h
    change u.val • b + v.val • c = s.val • b + t.val • c at h
    have he := congrArg π h
    simp only [map_add,map_nsmul,hz,nsmul_zero,add_zero] at he
    have hu : u = s := Fin.ext (nsmul_injOn_Iio_addOrderOf u.isLt s.isLt he)
    subst s
    have hv : v = t := Fin.ext (nsmul_injOn_Iio_addOrderOf v.isLt t.isLt (add_left_cancel h))
    rw [hv]
  · intro g
    have hm : π g ∈ AddSubgroup.zmultiples (π b) := by
      change g ∈ (AddSubgroup.zmultiples (π b)).comap π
      rw [htop]
      trivial
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp
      ((isOfFinAddOrder_of_finite _).mem_zmultiples_iff_mem_range_addOrderOf.mp hm)
    have h' : g - u • b ∈ AddSubgroup.zmultiples c := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change π (g - u • b) = 0
      rw [map_sub,map_nsmul,he,sub_self]
    obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp
      ((isOfFinAddOrder_of_finite _).mem_zmultiples_iff_mem_range_addOrderOf.mp h')
    refine ⟨(⟨u,Finset.mem_range.mp hu⟩,⟨v,Finset.mem_range.mp hv⟩),?_⟩
    change u • b + v • c = g
    rw [hf]
    abel

theorem tile {H : Type} [AddCommGroup H] (a b c : H) (k l n : ℕ)
    (hk : 0 < k) (hb : Function.Bijective
      (fun p : Fin k × Fin l => p.1.val • b + p.2.val • c)) (g : H) :
    (((Finset.range n) ×ˢ ((Finset.range (n*k)) ×ˢ (Finset.range l))).filter
        fun p => boxColour a b c p = g).card = n^2 := by
  let f := fun p : Box => (p.1,p.2.1 / k)
  rw [show n^2 = ((Finset.range n) ×ˢ (Finset.range n)).card by simp [sq]]
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1.1,
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr h.1.2.1)⟩
  · rintro ⟨x,y,z⟩ h ⟨X,Y,Z⟩ H' he
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h H'
    simp only [boxColour] at h H'
    change (x,y/k) = (X,Y/k) at he
    obtain ⟨rfl,he'⟩ := Prod.mk.inj he
    have eq : (y%k) • b + z • c = (Y%k) • b + Z • c := by
      have u := h.2.trans H'.2.symm
      have t : y • b = (k*(y/k)) • b + (y%k) • b := by rw [← add_smul,Nat.div_add_mod]
      have T : Y • b = (k*(Y/k)) • b + (Y%k) • b := by rw [← add_smul,Nat.div_add_mod]
      rw [t,T,he'] at u
      simp only [add_assoc,add_right_inj] at u
      exact u
    have w := hb.1 (a₁ := (⟨y%k,Nat.mod_lt _ hk⟩,⟨z,h.1.2.2⟩))
      (a₂ := (⟨Y%k,Nat.mod_lt _ hk⟩,⟨Z,H'.1.2.2⟩)) eq
    have hm : y%k = Y%k := congrArg (fun p : Fin k × Fin l => p.1.val) w
    have hz : z = Z := congrArg (fun p : Fin k × Fin l => p.2.val) w
    have hy : y = Y := by
      calc
        y = k*(y/k)+y%k := (Nat.div_add_mod y k).symm
        _ = Y := by rw [he',hm,Nat.div_add_mod]
    rw [hy,hz]
  · rintro ⟨x,j⟩ h
    simp only [Finset.mem_product,Finset.mem_range] at h
    obtain ⟨⟨u,v⟩,hu⟩ := hb.2 (g - (x • a + (k*j) • b))
    change u.val • b + v.val • c = _ at hu
    have hd : (u.val+k*j)/k = j := by rw [Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt u.isLt,zero_add]
    refine ⟨(x,u.val+k*j,v.val),?_,Prod.ext rfl hd⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    simp only [boxColour]
    refine ⟨⟨h.1,(Nat.div_lt_iff_lt_mul hk).mp (by rw [hd]; exact h.2),v.isLt⟩,?_⟩
    rw [add_smul]
    rw [show x • a + (u.val • b + (k*j) • b) + v.val • c =
      x • a + (k*j) • b + (u.val • b + v.val • c) by abel,hu]
    abel

/- The cut predicate tests whether every edge going out of the rectangle has
height drop at least l. Comparable pairs give the same test as unit edges. -/
set_option maxHeartbeats 900000 in
theorem raise_rectangle {H : Type} [AddCommGroup H] (a b c : H) (k l n : ℕ)
    (hk : 0 < k) (hl : l • c = 0) (hb : Function.Bijective
      (fun p : Fin k × Fin l => p.1.val • b + p.2.val • c)) :
    let B := fun (i x y : ℕ) => x < i ∧ y < i*k
    let C := fun (i : ℕ) (P : Finset Box) =>
      ∀ x y X Y : ℕ, x ≤ X → y ≤ Y → B i x y → ¬ B i X Y →
        (∀ z < l, (x,y,z) ∈ P) ∧ ∀ z, (X,Y,z) ∈ P → (x,y,z+l) ∈ P
    ∃ F : Finset Box → Finset Box, Function.Injective F ∧
      (∀ P, IsPlanePartition P → IsPlanePartition (F P)) ∧
      (∀ P, IsPlanePartition P → C n (F P)) ∧
      (∀ Q, IsPlanePartition Q → C n Q → ∃ P, IsPlanePartition P ∧ F P = Q) ∧
      (∀ P, IsPlanePartition P → ∀ i < n, C i (F P) ↔ C i P) ∧
      (∀ P g, ((F P).filter fun p => boxColour a b c p = g).card =
        (P.filter fun p => boxColour a b c p = g).card + n^2) := by
  intro B C
  let d := fun x y => if B n x y then l else 0
  let e : Box ↪ Box := ⟨fun p => (p.1,p.2.1,p.2.2 + d p.1 p.2.1), by
    rintro ⟨x,y,z⟩ ⟨X,Y,Z⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,h⟩ := h
    rw [add_right_cancel h]⟩
  let A := (Finset.range n) ×ˢ ((Finset.range (n*k)) ×ˢ (Finset.range l))
  let F := fun P : Finset Box => P.map e ∪ A
  have base (x y z : ℕ) : (x,y,z) ∈ A ↔ z < d x y := by
    simp only [A,Finset.mem_product,Finset.mem_range,d]
    split <;> unfold B at * <;> omega
  have me (P : Finset Box) (x y z : ℕ) : (x,y,z+d x y) ∈ F P ↔ (x,y,z) ∈ P := by
    rw [show F P = P.map e ∪ A from rfl,Finset.mem_union,base,or_iff_left (by omega)]
    change e (x,y,z) ∈ P.map e ↔ _
    exact Finset.mem_map' e
  have lo (P : Finset Box) (x y z : ℕ) (h : z < d x y) : (x,y,z) ∈ F P :=
    Finset.mem_union.mpr (Or.inr ((base x y z).mpr h))
  have inside {x y : ℕ} (h : B n x y) : d x y = l := if_pos h
  have outside {x y : ℕ} (h : ¬ B n x y) : d x y = 0 := if_neg h
  have ant (P : Finset Box) (hp : IsPlanePartition P) : IsPlanePartition (F P) := by
    rintro ⟨X,Y,Z⟩ ⟨x,y,z⟩ ⟨hx,hy,hz⟩ h
    change (X,Y,Z) ∈ F P at h
    change x ≤ X at hx
    change y ≤ Y at hy
    change z ≤ Z at hz
    have hd : d X Y ≤ d x y := by
      by_cases b' : B n X Y
      · rw [inside b',inside (show B n x y from ⟨lt_of_le_of_lt hx b'.1,lt_of_le_of_lt hy b'.2⟩)]
      · rw [outside b']; exact Nat.zero_le _
    by_cases t : z < d x y
    · exact lo P x y z t
    have hu := (me P X Y (Z-d X Y)).mp (by rwa [Nat.sub_add_cancel (by omega : d X Y ≤ Z)])
    have hv : (x,y,z-d x y) ∈ P := hp (show (x,y,z-d x y) ≤ (X,Y,Z-d X Y)
      from ⟨hx,hy,by change z-d x y ≤ Z-d X Y; omega⟩) hu
    change (x,y,z) ∈ F P
    simpa only [Nat.sub_add_cancel (le_of_not_gt t)] using (me P x y _).mpr hv
  refine ⟨F,?_,ant,?_,?_,?_,?_⟩
  · intro P Q h
    ext ⟨x,y,z⟩
    rw [← me P,← me Q,h]
  · intro P hp x y X Y hx hy h1 h2
    constructor
    · intro z hz
      exact lo P x y z (by rwa [inside h1])
    · intro z hz
      have hz' := (me P X Y z).mp (by simpa [outside h2] using hz)
      have hw : (x,y,z) ∈ P := hp (show (x,y,z) ≤ (X,Y,z) from ⟨hx,hy,le_rfl⟩) hz'
      simpa only [inside h1] using (me P x y z).mpr hw
  · intro Q hq hc
    let P := Q.preimage e e.injective.injOn
    have mem (x y z : ℕ) : (x,y,z) ∈ P ↔ (x,y,z+d x y) ∈ Q := Finset.mem_preimage
    refine ⟨P,?_,?_⟩
    · rintro ⟨X,Y,Z⟩ ⟨x,y,z⟩ ⟨hx,hy,hz⟩ h
      have h' := (mem X Y Z).mp h
      apply (mem x y z).mpr
      by_cases he : d x y ≤ d X Y
      · exact hq (show (x,y,z+d x y) ≤ (X,Y,Z+d X Y) from ⟨hx,hy,Nat.add_le_add hz he⟩) h'
      have h1 : B n x y := by by_contra hn; rw [outside hn] at he; omega
      have h2 : ¬ B n X Y := by intro hn; rw [inside hn,inside h1] at he; omega
      rw [inside h1]
      rw [outside h2,add_zero] at h'
      exact (hc x y X Y hx hy h1 h2).2 z (hq (show (X,Y,z) ≤ (X,Y,Z) from ⟨le_rfl,le_rfl,hz⟩) h')
    · ext ⟨x,y,z⟩
      by_cases t : z < d x y
      · have h1 : B n x y := by by_contra hn; rw [outside hn] at t; omega
        have h2 : ¬ B n n y := fun h => (lt_irrefl _) h.1
        exact iff_of_true (lo P x y z t)
          ((hc x y n y h1.1.le le_rfl h1 h2).1 z (by rwa [inside h1] at t))
      · simpa only [Nat.sub_add_cancel (le_of_not_gt t)] using
          (me P x y (z-d x y)).trans (mem x y _)
  · intro P hp i hi
    have hin {x y : ℕ} (h : B i x y) : B n x y :=
      ⟨h.1.trans hi,h.2.trans (Nat.mul_lt_mul_of_pos_right hi hk)⟩
    constructor
    · intro h x y X Y hx hy h1 h2
      let u := min X i
      let v := min Y (i*k)
      have hu : B n u v := ⟨lt_of_le_of_lt (min_le_right _ _) hi,
        lt_of_le_of_lt (min_le_right _ _) (Nat.mul_lt_mul_of_pos_right hi hk)⟩
      have ho : ¬ B i u v := by unfold B at h2 ⊢; unfold u v; omega
      have hw := (h x y u v (le_min hx h1.1.le) (le_min hy h1.2.le) h1 ho).2
      have lift (z : ℕ) (hz : (u,v,z) ∈ F P) : (x,y,z) ∈ P :=
        (me P x y z).mp (by rw [inside (hin h1)]; exact hw z hz)
      refine ⟨fun z hz => lift z (lo P u v z (by rwa [inside hu])),?_⟩
      intro z hz
      apply lift
      have hm : (u,v,z) ∈ P := hp (show (u,v,z) ≤ (X,Y,z)
        from ⟨min_le_left _ _,min_le_left _ _,le_rfl⟩) hz
      simpa only [inside hu] using (me P u v z).mpr hm
    · intro h x y X Y hx hy h1 h2
      have hw := h x y X Y hx hy h1 h2
      refine ⟨fun z hz => lo P x y z (by rwa [inside (hin h1)]),?_⟩
      intro z hz
      rw [← inside (hin h1),me]
      by_cases ht : z < l
      · exact hw.1 z ht
      have hd : d X Y ≤ l := by unfold d; split <;> omega
      have hm := (me P X Y (z-d X Y)).mp (by rwa [Nat.sub_add_cancel (by omega : d X Y ≤ z)])
      have hw' := hw.2 (z-d X Y) hm
      exact hp (show (x,y,z) ≤ (x,y,z-d X Y+l) from ⟨le_rfl,le_rfl,by change z ≤ z-d X Y+l; omega⟩) hw'
  · intro P g
    have disj : Disjoint (P.map e) A := by
      rw [Finset.disjoint_left]
      intro p hp ha
      obtain ⟨⟨x,y,z⟩,_,rfl⟩ := Finset.mem_map.mp hp
      have hh := (base x y (z+d x y)).mp ha
      omega
    have col : (fun p => boxColour a b c p = g) ∘ e = fun p => boxColour a b c p = g := by
      funext p
      change (p.1 • a + p.2.1 • b + (p.2.2+d p.1 p.2.1) • c = g) = (boxColour a b c p = g)
      rw [add_smul,show d p.1 p.2.1 • c = 0 by unfold d; split; exact hl; simp,add_zero]
      rfl
    unfold F
    rw [Finset.filter_union,Finset.card_union_of_disjoint (disj.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)),Finset.filter_map]
    congr 1
    · rw [Finset.card_map]
      exact congrArg Finset.card (Finset.filter_congr (fun x _ => by
        exact Iff.of_eq (congrFun col x)))
    · exact tile a b c k l n hk hb g

theorem finite_fibre {H : Type} [AddCommGroup H] [Fintype H] (a b c : H)
    (d : H →₀ ℕ) (D : Finset Box → Prop) :
    {P : Finset Box | IsPlanePartition P ∧ D P ∧
      ∀ g, (P.filter fun p => boxColour a b c p = g).card = d g}.Finite := by
  let s := Finset.range (∑ g, d g)
  refine ((s ×ˢ (s ×ˢ s)).powerset.finite_toSet).subset ?_
  rintro P ⟨hp,_,hm⟩
  have hn : P.card = ∑ g, d g := calc
    P.card = ∑ g : H, (P.filter fun p => boxColour a b c p = g).card :=
      Finset.card_eq_sum_card_fiberwise (f := boxColour a b c) fun _ _ => Finset.mem_univ _
    _ = _ := Finset.sum_congr rfl fun g _ => hm g
  have bd (f : ℕ ↪ Box) (m : ℕ) (h : ∀ i ≤ m, f i ∈ P) : m ∈ s := by
    have le : (Finset.range (m+1)).map f ⊆ P := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
      exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hc := Finset.card_le_card le
    rw [Finset.card_map,Finset.card_range,hn] at hc
    exact Finset.mem_range.mpr hc
  apply Finset.mem_powerset.mpr
  rintro ⟨x,y,z⟩ h
  apply Finset.mem_product.mpr
  refine ⟨bd ⟨fun i => (i,y,z),fun _ _ he => congrArg Prod.fst he⟩ x
    (fun i hi => hp (show (i,y,z) ≤ (x,y,z) from ⟨hi,le_rfl,le_rfl⟩) h),Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · exact bd ⟨fun i => (x,i,z),fun _ _ he => congrArg (fun u : Box => u.2.1) he⟩ y
      (fun i hi => hp (show (x,i,z) ≤ (x,y,z) from ⟨le_rfl,hi,le_rfl⟩) h)
  · exact bd ⟨fun i => (x,y,i),fun _ _ he => congrArg (fun u : Box => u.2.2) he⟩ z
      (fun i hi => hp (show (x,y,i) ≤ (x,y,z) from ⟨le_rfl,le_rfl,hi⟩) h)

/- One cut implements one finite difference, exactly, even when some colour
count is too small to subtract the full square. -/
set_option maxHeartbeats 650000 in
theorem one_difference {H : Type} [AddCommGroup H] [Fintype H] (a b c : H)
    (D C : Finset Box → Prop) (F : Finset Box → Finset Box) (m : ℕ)
    (hi : Function.Injective F)
    (hp : ∀ P, IsPlanePartition P → IsPlanePartition (F P))
    (hc : ∀ P, IsPlanePartition P → C (F P))
    (hs : ∀ Q, IsPlanePartition Q → C Q → ∃ P, IsPlanePartition P ∧ F P = Q)
    (hd : ∀ P, IsPlanePartition P → (D (F P) ↔ D P))
    (hw : ∀ P g, ((F P).filter fun p => boxColour a b c p = g).card =
        (P.filter fun p => boxColour a b c p = g).card + m) :
    let t : (Finset Box → Prop) → MvPowerSeries H ℤ := fun (U : Finset Box → Prop) => (fun d : H →₀ ℕ =>
      (Set.ncard {P : Finset Box | IsPlanePartition P ∧ U P ∧
        ∀ g, (P.filter fun p => boxColour a b c p = g).card = d g} : ℤ) : MvPowerSeries H ℤ)
    t (fun P => D P ∧ ¬ C P) =
      (1 - monomial (Finsupp.equivFunOnFinite.symm (fun _ : H => m)) 1) * t D := by
  intro t
  let w : H →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : H => m)
  have wv (g : H) : w g = m := rfl
  let S := fun (U : Finset Box → Prop) (d : H →₀ ℕ) =>
    {P : Finset Box | IsPlanePartition P ∧ U P ∧
      ∀ g, (P.filter fun p => boxColour a b c p = g).card = d g}
  let A := fun P => D P ∧ ¬ C P
  let B := fun P => D P ∧ C P
  ext d
  rw [sub_mul,one_mul,map_sub,coeff_monomial_mul]
  have hu : S D d = S A d ∪ S B d := by
    ext P
    simp only [S,A,B,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have dis : Disjoint (S A d) (S B d) := Set.disjoint_left.mpr fun P ha hb => ha.2.1.2 hb.2.1.2
  have he : (S D d).ncard = (S A d).ncard + (S B d).ncard :=
    by rw [hu]; exact Set.ncard_union_eq dis (finite_fibre a b c d A) (finite_fibre a b c d B)
  change ((S A d).ncard : ℤ) = ((S D d).ncard : ℤ) -
    (if w ≤ d then 1 * ((S D (d-w)).ncard : ℤ) else 0)
  rw [he]
  split
  next h =>
    have eq : (S D (d-w)).ncard = (S B d).ncard := by
      refine Set.ncard_congr (fun P _ => F P) ?_ (fun P Q _ _ heq => hi heq) ?_
      · rintro P ⟨hP,hD,hg⟩
        refine ⟨hp P hP,⟨(hd P hP).mpr hD,hc P hP⟩,fun g => ?_⟩
        rw [hw,hg,Finsupp.tsub_apply,← wv g,Nat.sub_add_cancel (h g)]
      · rintro Q ⟨hQ,⟨hD,hC⟩,hg⟩
        obtain ⟨P,hP,rfl⟩ := hs Q hQ hC
        refine ⟨P,⟨hP,(hd P hP).mp hD,fun g => ?_⟩,rfl⟩
        rw [Finsupp.tsub_apply,← hg,hw,wv,Nat.add_sub_cancel]
    rw [eq]
    omega
  next h =>
    have h0 : S B d = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro Q ⟨hQ,⟨_,hC⟩,hg⟩
      obtain ⟨P,_,rfl⟩ := hs Q hQ hC
      apply h
      intro g
      rw [wv,← hg,hw]
      omega
    simp [h0]

/- Simultaneous extraction of the geometric factors in all square degrees
through N². The residual coefficient counts actual constrained arrays. -/
set_option maxHeartbeats 650000 in
theorem squares {H : Type} [AddCommGroup H] [Fintype H] (a b c : H) (k l : ℕ)
    (hk : 0 < k) (hl : l • c = 0) (hb : Function.Bijective
      (fun p : Fin k × Fin l => p.1.val • b + p.2.val • c)) (N : ℕ) :
    let B := fun (i x y : ℕ) => x < i ∧ y < i*k
    let C := fun (i : ℕ) (P : Finset Box) =>
      ∀ x y X Y : ℕ, x ≤ X → y ≤ Y → B i x y → ¬ B i X Y →
        (∀ z < l, (x,y,z) ∈ P) ∧ ∀ z, (X,Y,z) ∈ P → (x,y,z+l) ∈ P
    let T : ℕ → MvPowerSeries H ℤ := fun (s : ℕ) => (fun d : H →₀ ℕ =>
      (Set.ncard {P : Finset Box | IsPlanePartition P ∧ (∀ i < s, ¬ C (i+1) P) ∧
        ∀ g, (P.filter fun p => boxColour a b c p = g).card = d g} : ℤ) : MvPowerSeries H ℤ)
    T N = (∏ i ∈ Finset.range N, (1 - monomial
      (Finsupp.equivFunOnFinite.symm (fun _ : H => (i+1)^2)) (1:ℤ))) *
        MvPowerSeries.map (Nat.castRingHom ℤ) (colouredSeries a b c) := by
  intro B C T
  induction N with
  | zero =>
    rw [Finset.range_zero,Finset.prod_empty,one_mul]
    ext d
    rw [coeff_map,coeff_apply,coeff_apply]
    simp [T,colouredSeries]
  | succ n ih =>
    obtain ⟨F,hi,hp,hc,hs,hd,hw⟩ := raise_rectangle a b c k l (n+1) hk hl hb
    let D := fun P => ∀ i < n, ¬ C (i+1) P
    have hD : ∀ P, IsPlanePartition P → (D (F P) ↔ D P) := by
      intro P hP
      unfold D
      exact forall_congr' fun i => forall_congr' fun h => not_congr (hd P hP (i+1) (by omega))
    have eq : (fun P => ∀ i < n+1, ¬ C (i+1) P) = (fun P => D P ∧ ¬ C (n+1) P) := by
      funext P
      apply propext
      constructor
      · intro h
        exact ⟨fun i hi' => h i (by omega),h n (by omega)⟩
      · rintro ⟨h,h'⟩ i hi'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl | ht
        · exact h'
        · exact h i ht
    rw [Finset.prod_range_succ,mul_comm (∏ i ∈ Finset.range n, _),mul_assoc,← ih]
    have step := one_difference a b c D (C (n+1)) F ((n+1)^2) hi hp hc hs hD hw
    rw [← eq] at step
    exact step

/- Bookkeeping for the remaining factors. Index i in a range stands for
positive degree i+1. At a square, one copy has already been extracted. -/
theorem square_complement {R : Type} [CommMonoid R] (f : ℕ → R)
    (r N : ℕ) (hr : 0 < r) :
    (∏ i ∈ Finset.range N.sqrt, f ((i+1)^2)) *
      (∏ i ∈ Finset.range N, f (i+1) ^
        (r * (i+1) - if (i+1).sqrt ^ 2 = i+1 then 1 else 0)) =
      (∏ i ∈ Finset.range N, f (i+1) ^ (i+1)) ^ r := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ha : n.sqrt ≤ (n+1).sqrt := Nat.le_sqrt.mpr
      (le_trans (Nat.le_sqrt.mp le_rfl) (Nat.le_succ _))
    have hb : (n+1).sqrt * (n+1).sqrt ≤ n+1 := Nat.le_sqrt.mp le_rfl
    have hc : 0 < (n+1).sqrt := Nat.le_sqrt.mpr (by simp)
    rw [Finset.prod_range_succ (fun i => f (i+1) ^ (i+1)),mul_pow,← ih,← pow_mul,
      Nat.mul_comm (n+1) r,Finset.prod_range_succ (fun i => f (i+1) ^ (r * (i+1) -
        if (i+1).sqrt ^ 2 = i+1 then 1 else 0))]
    by_cases h : (n+1).sqrt ^ 2 = n+1
    · have hn : (n+1).sqrt = n.sqrt+1 := by
        have ht : n.sqrt < (n+1).sqrt := Nat.sqrt_lt.mpr (by rw [← sq,h]; omega)
        have hu : (n+1).sqrt-1 ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sub_add_cancel hc])
        omega
      rw [if_pos h,hn,Finset.prod_range_succ (fun i => f ((i+1)^2)),← hn,h]
      have hm : f (n+1) * f (n+1) ^ (r * (n+1) - 1) = f (n+1) ^ (r * (n+1)) := by
        rw [← pow_succ',Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos n) : 1 ≤ r * (n+1))]
      conv_rhs => rw [← hm]
      ac_rfl
    · have hn : (n+1).sqrt = n.sqrt := le_antisymm
        (Nat.le_sqrt.mpr (by rw [sq] at h; omega)) ha
      rw [if_neg h,hn,Nat.sub_zero,mul_assoc]

theorem agree_mul {H : Type} [Zero H] {N : ℕ} {X Y : MvPowerSeries H ℤ}
    (he : ∀ d : H →₀ ℕ, d 0 ≤ N → coeff d X = coeff d Y)
    (Z : MvPowerSeries H ℤ) (d : H →₀ ℕ) (hd : d 0 ≤ N) :
    coeff d (X * Z) = coeff d (Y * Z) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h := congrArg (fun e : H →₀ ℕ => e 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
  change p.1 0 + p.2 0 = d 0 at h
  rw [he p.1 (by omega)]

/- A family of finite inverse approximations suffices. We only need positivity
on the final coefficient at each precision, without a compatibility hypothesis. -/
theorem recover {H : Type} [Zero H] (M Z : MvPowerSeries H ℕ) (r : ℕ)
    (A : ℕ → MvPowerSeries H ℤ)
    (hm : ∀ N (d : H →₀ ℕ), d 0 ≤ N →
      coeff d (MvPowerSeries.map (Nat.castRingHom ℤ) M * A N) = coeff d 1)
    (hz : ∀ d : H →₀ ℕ, 0 ≤ coeff d ((A (d 0)) ^ r *
      MvPowerSeries.map (Nat.castRingHom ℤ) Z)) :
    ∃ W : MvPowerSeries H ℕ, Z = M ^ r * W := by
  let ι := MvPowerSeries.map (σ := H) (Nat.castRingHom ℤ)
  have hu : IsUnit (ι M) := by
    apply isUnit_iff_constantCoeff.mpr
    have h := hm 0 0 le_rfl
    rw [coeff_zero_one,coeff_zero_eq_constantCoeff,map_mul] at h
    exact ⟨⟨constantCoeff (ι M),constantCoeff (A 0),h,(mul_comm _ _).trans h⟩,rfl⟩
  let V : MvPowerSeries H ℤ := ↑(hu.unit⁻¹)
  have hv : ι M * V = 1 := by
    change ι M * ↑(hu.unit⁻¹) = 1
    exact hu.unit.mul_inv
  have hx (N : ℕ) (d : H →₀ ℕ) (hd : d 0 ≤ N) : coeff d (A N) = coeff d V := by
    have h := agree_mul (hm N) V d hd
    change coeff d (ι M * A N * V) = _ at h
    rwa [mul_comm (ι M),mul_assoc,hv,mul_one,one_mul] at h
  have hp (s N : ℕ) (d : H →₀ ℕ) (hd : d 0 ≤ N) :
      coeff d (A N ^ s) = coeff d (V ^ s) := by
    induction s generalizing d with
    | zero => simp
    | succ s ih =>
      rw [pow_succ,pow_succ,agree_mul ih (A N) d hd,mul_comm (V^s),mul_comm (V^s),
        agree_mul (hx N) (V^s) d hd]
  let R := V ^ r * ι Z
  have hnon (d : H →₀ ℕ) : 0 ≤ coeff d R := by
    have h := hz d
    rwa [agree_mul (hp r (d 0)) _ d le_rfl] at h
  let W : MvPowerSeries H ℕ := fun d => (coeff d R).toNat
  have hw : ι W = R := by
    ext d
    rw [show ι = MvPowerSeries.map (σ := H) (Nat.castRingHom ℤ) from rfl,coeff_map]
    exact Int.toNat_of_nonneg (hnon d)
  have he : ι (M^r * W) = ι Z := by
    rw [map_mul,map_pow,hw]
    unfold R
    rw [← mul_assoc,← mul_pow,hv,one_pow,one_mul]
  refine ⟨W,?_⟩
  ext d
  have h := congrArg (coeff d) he
  unfold ι at h
  rw [coeff_map,coeff_map] at h
  exact Int.ofNat_inj.mp h.symm

/-- Classical, uncoloured MacMahon formula in finite inverse form. -/
def H1 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (N : ℕ) (d : H →₀ ℕ), d 0 ≤ N →
    coeff d (MvPowerSeries.map (Nat.castRingHom ℤ) (macMahonAtProduct H) *
      ∏ i ∈ Finset.range N, (1 - monomial
        (Finsupp.equivFunOnFinite.symm (fun _ : H => i+1)) (1:ℤ)) ^ (i+1)) = coeff d 1

/-- Finite differences of the constrained counts. The cut test only sees
the two sides of a rectangle boundary. -/
def H2 : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H] (a b c : H),
    3 ≤ Fintype.card H → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a+b+c = 0 → AddSubgroup.closure ({a,b,c} : Set H) = ⊤ →
    ∀ k l : ℕ, 0 < k → 0 < l → l • c = 0 → Function.Bijective
      (fun p : Fin k × Fin l => p.1.val • b + p.2.val • c) →
    ∀ d : H →₀ ℕ,
    let B := fun (i x y : ℕ) => x < i ∧ y < i*k
    let C := fun (i : ℕ) (P : Finset Box) =>
      ∀ x y X Y : ℕ, x ≤ X → y ≤ Y → B i x y → ¬ B i X Y →
        (∀ z < l, (x,y,z) ∈ P) ∧ ∀ z, (X,Y,z) ∈ P → (x,y,z+l) ∈ P
    let T : MvPowerSeries H ℤ := fun e =>
      (Set.ncard {P : Finset Box | IsPlanePartition P ∧ (∀ i < (d 0).sqrt, ¬ C (i+1) P) ∧
        ∀ g, (P.filter fun p => boxColour a b c p = g).card = e g} : ℤ)
    0 ≤ coeff d (T * ∏ i ∈ Finset.range (d 0),
      (1 - monomial (Finsupp.equivFunOnFinite.symm (fun _ : H => i+1)) (1:ℤ)) ^
        (Fintype.card H * (i+1) - if (i+1).sqrt ^ 2 = i+1 then 1 else 0))

theorem main : H1 → H2 → OMA.R_arxiv_1811_12857_R1.H2 := by
  intro hm ht H _ _ a b c hr ha hb hc hs hg
  obtain ⟨k,l,hk,hl,hz,he⟩ := periods a b c hs hg
  let f : ℕ → MvPowerSeries H ℤ := fun m =>
    1 - monomial (Finsupp.equivFunOnFinite.symm (fun _ : H => m)) (1:ℤ)
  refine recover (macMahonAtProduct H) (colouredSeries a b c) (Fintype.card H)
    (fun N => ∏ i ∈ Finset.range N, f (i+1) ^ (i+1)) (hm H) ?_
  intro d
  have h := ht H a b c hr ha hb hc hs hg k l hk hl hz he d
  have eq := squares a b c k l hk hz he (d 0).sqrt
  let U := ∏ i ∈ Finset.range (d 0), f (i+1) ^
    (Fintype.card H * (i+1) - if (i+1).sqrt ^ 2 = i+1 then 1 else 0)
  rw [← square_complement f (Fintype.card H) (d 0) (by omega),
    mul_assoc,mul_comm U,← mul_assoc,← eq]
  exact h

end OMA.R_arxiv_1811_12857_R1_H2_R2
