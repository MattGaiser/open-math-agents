import OMAStatements.S_mo_437773

namespace D8Gilbert

lemma finite_packing {V : Type*} [DecidableEq V] (C : Finset V) (close : V → V → Prop) [DecidableRel close]
    (hrefl : ∀ v,close v v) (hsymm : ∀ {u v},close u v → close v u) (N : ℕ)
    (hball : ∀ v ∈ C,(C.filter (close v)).card ≤ N) :
    ∃ Q : Finset V,Q ⊆ C ∧ (Q : Set V).Pairwise (fun u v => ¬ close u v) ∧ C.card ≤ Q.card*N := by
  classical
  let F := C.powerset.filter (fun Q : Finset V => (Q : Set V).Pairwise (fun u v => ¬ close u v))
  have hF : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨Q,hQ,hmax⟩ := Finset.exists_max_image F (fun Q : Finset V => Q.card) hF
  have hQC : Q ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
  have hpair : (Q : Set V).Pairwise (fun u v => ¬ close u v) := (Finset.mem_filter.mp hQ).2
  have hcover (v : V) (hv : v ∈ C) : ∃ u ∈ Q,close u v := by
    by_contra hn
    push_neg at hn
    have hvQ : v ∉ Q := fun h => hn v h (hrefl v)
    have hiC : insert v Q ⊆ C := Finset.insert_subset_iff.mpr ⟨hv,hQC⟩
    have hipair : ((insert v Q : Finset V) : Set V).Pairwise (fun u w => ¬ close u w) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxeq | hxQ
      · subst x
        rcases Finset.mem_insert.mp hy with hyeq | hyQ
        · subst y
          exact (hxy rfl).elim
        · exact fun hc => hn y hyQ (hsymm hc)
      · rcases Finset.mem_insert.mp hy with hyeq | hyQ
        · subst y
          exact hn x hxQ
        · exact hpair hxQ hyQ hxy
    have hiF : insert v Q ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hiC,hipair⟩
    have hm := hmax (insert v Q) hiF
    rw [Finset.card_insert_of_notMem hvQ] at hm
    omega
  have hsub : C ⊆ Q.biUnion (fun u => C.filter (close u)) := by
    intro v hv
    obtain ⟨u,hu,hclose⟩ := hcover v hv
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hv,hclose⟩⟩
  refine ⟨Q,hQC,hpair,?_⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul Q (fun u => C.filter (close u)) N
      (fun u hu => hball u (hQC hu)))

end D8Gilbert
namespace D8Gilbert
open OMA.S_mo_437773

def supports (d s : ℕ) : Finset (Finset (Fin d)) := Finset.univ.powersetCard s

def delta {d : ℕ} (S T : Finset (Fin d)) : ℕ := (S\T).card+(T\S).card

def close (s : ℕ) (ε : ℝ) {d : ℕ} (S T : Finset (Fin d)) : Prop :=
  (delta S T : ℝ) ≤ ε^2*(s:ℝ)

noncomputable instance decClose {d : ℕ} (s : ℕ) (ε : ℝ) : DecidableRel (@close s ε d) := by
  intro S T
  unfold close
  infer_instance

lemma mem_supports {d s : ℕ} {T : Finset (Fin d)} : T ∈ supports d s ↔ T.card=s := by
  simp [supports,Finset.mem_powersetCard]

lemma differences_equal {d s : ℕ} (S T : Finset (Fin d)) (hS : S.card=s) (hT : T.card=s) :
    (T\S).card=(S\T).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at h2
  omega

lemma ball_bound (d s : ℕ) (ε : ℝ) (S : Finset (Fin d)) (hS : S.card=s) :
    ((supports d s).filter (close s ε S)).card ≤ volume d s ε := by
  classical
  let I := (Finset.range (s+1)).filter (fun i : ℕ => 2*(i:ℝ) ≤ ε^2*(s:ℝ))
  let F (i : ℕ) := Finset.image₂ (fun R A : Finset (Fin d) => (S\R) ∪ A)
    (S.powersetCard i) (((Finset.univ : Finset (Fin d))\S).powersetCard i)
  have hsub : (supports d s).filter (close s ε S) ⊆ I.biUnion F := by
    intro T hT
    obtain ⟨hTC,hclose⟩ := Finset.mem_filter.mp hT
    have hTc : T.card=s := mem_supports.mp hTC
    have hd := differences_equal S T hS hTc
    let i := (S\T).card
    have hi : i ≤ s := (Finset.card_le_card Finset.sdiff_subset).trans_eq hS
    have hiI : i ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),?_⟩
      change 2*((S\T).card:ℝ) ≤ ε^2*(s:ℝ)
      simpa only [close,delta,Nat.cast_add,hd,two_mul] using hclose
    have hR : S\T ∈ S.powersetCard i :=
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,rfl⟩
    have hA : T\S ∈ ((Finset.univ : Finset (Fin d))\S).powersetCard i := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,(Finset.mem_sdiff.mp hx).2⟩
      · exact hd
    have hrec : (S\(S\T)) ∪ (T\S)=T := by
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      tauto
    have hTF : T ∈ F i := Finset.mem_image₂.mpr ⟨S\T,hR,T\S,hA,hrec⟩
    exact Finset.mem_biUnion.mpr ⟨i,hiI,hTF⟩
  have hcomp : ((Finset.univ : Finset (Fin d))\S).card=d-s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hS]
  calc
    ((supports d s).filter (close s ε S)).card ≤ (I.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I,(F i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I,s.choose i*(d-s).choose i := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (F i).card ≤ (S.powersetCard i).card*
            (((Finset.univ : Finset (Fin d))\S).powersetCard i).card := Finset.card_image₂_le _ _ _
        _ = _ := by rw [Finset.card_powersetCard,Finset.card_powersetCard,hS,hcomp]
    _ = volume d s ε := rfl

end D8Gilbert
namespace D8Gilbert

def vec {d : ℕ} (c : ℝ) (S : Finset (Fin d)) : Fin d → ℝ := fun i => if i ∈ S then c else 0

lemma sum_if {d : ℕ} (S : Finset (Fin d)) (r : ℝ) :
    (∑ i : Fin d,if i ∈ S then r else 0)=(S.card:ℝ)*r := by
  calc
    (∑ i : Fin d,if i ∈ S then r else 0) = ∑ i ∈ S,if i ∈ S then r else 0 :=
      (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => if_neg hi)).symm
    _ = ∑ i ∈ S,r := Finset.sum_congr rfl (fun i hi => if_pos hi)
    _ = _ := by simp

lemma vec_norm_sq {d : ℕ} (c : ℝ) (S : Finset (Fin d)) :
    (∑ i : Fin d,vec c S i^2)=(S.card:ℝ)*c^2 := by
  calc
    (∑ i : Fin d,vec c S i^2) = ∑ i : Fin d,if i ∈ S then c^2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [vec,hi]
    _ = _ := sum_if S (c^2)

lemma vec_dist_sq {d : ℕ} (c : ℝ) (S T : Finset (Fin d)) :
    (∑ i : Fin d,(vec c S i-vec c T i)^2)=(delta S T:ℝ)*c^2 := by
  have hi (i : Fin d) : (vec c S i-vec c T i)^2 =
      (if i ∈ S\T then c^2 else 0)+(if i ∈ T\S then c^2 else 0) := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [vec,hS,hT]
  calc
    (∑ i : Fin d,(vec c S i-vec c T i)^2) = ∑ i : Fin d,
        ((if i ∈ S\T then c^2 else 0)+(if i ∈ T\S then c^2 else 0)) :=
      Finset.sum_congr rfl (fun i _ => hi i)
    _ = ((S\T).card:ℝ)*c^2+((T\S).card:ℝ)*c^2 := by
      rw [Finset.sum_add_distrib,sum_if,sum_if]
    _ = _ := by simp only [delta,Nat.cast_add];ring

lemma vec_injective {d : ℕ} (c : ℝ) (hc : c ≠ 0) : Function.Injective (@vec d c) := by
  intro S T he
  apply Finset.ext
  intro i
  have hi := congrFun he i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [vec]

lemma vec_support {d : ℕ} (c : ℝ) (hc : c ≠ 0) (S : Finset (Fin d)) :
    Finset.univ.filter (fun i => vec c S i ≠ 0)=S := by
  ext i
  by_cases hi : i ∈ S <;> simp [vec,hi,hc]

noncomputable def scale (s : ℕ) : ℝ := (Real.sqrt (s:ℝ))⁻¹

lemma scale_pos {s : ℕ} (hs : 0 < s) : 0 < scale s :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs))

lemma scale_sq (s : ℕ) : scale s^2=(s:ℝ)⁻¹ := by
  simp only [scale,inv_pow,Real.sq_sqrt (Nat.cast_nonneg s)]

end D8Gilbert
namespace D8Gilbert
open OMA.S_mo_437773

lemma whole : ∀ (d k : ℕ) (ε : ℝ),0 < ε → ∀ s : ℕ,s ≤ k → s ≤ d →
    ∃ P : Finset (Fin d → ℝ),
      (∀ x ∈ P,(Finset.univ.filter (fun i => x i ≠ 0)).card ≤ k ∧
        ∑ i,x i^2 ≤ 1) ∧
      ((P : Set (Fin d → ℝ)).Pairwise (fun x y => ε^2 < ∑ i,(x i-y i)^2)) ∧
      d.choose s ≤ P.card*volume d s ε := by
  intro d k ε _ s hsk _
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨{(0 : Fin d → ℝ)},?_,?_,?_⟩
    · intro x hx
      have hx0 : x=0 := Finset.mem_singleton.mp hx
      subst x
      simp
    · simp
    · have hv : volume d 0 ε=1 := by
        unfold volume
        have hf : (Finset.range (0+1)).filter (fun i : ℕ => 2*(i:ℝ) ≤ ε^2*((0:ℕ):ℝ))={0} := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
          constructor
          · intro hi
            omega
          · intro hi
            subst i
            norm_num
        rw [hf]
        simp
      simp [hv]
  · have hrefl (S : Finset (Fin d)) : close s ε S S := by
      simp only [close,delta,Finset.sdiff_self,Finset.card_empty,zero_add,Nat.cast_zero]
      positivity
    have hsymm {S T : Finset (Fin d)} : close s ε S T → close s ε T S := by
      intro h
      simpa only [close,delta,add_comm] using h
    obtain ⟨Q,hQC,hpair,hbound⟩ := finite_packing (supports d s) (@close s ε d)
      hrefl (fun h => hsymm h) (volume d s ε)
      (fun S hS => ball_bound d s ε S (mem_supports.mp hS))
    have hc : 0 < scale s := scale_pos hs
    have hcne : scale s ≠ 0 := ne_of_gt hc
    have hPcard : (Q.image (vec (scale s))).card=Q.card :=
      Finset.card_image_of_injOn (vec_injective (scale s) hcne).injOn
    have hCcard : (supports d s).card=d.choose s := by
      simp only [supports,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    refine ⟨Q.image (vec (scale s)),?_,?_,?_⟩
    · intro x hx
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
      have hSc : S.card=s := mem_supports.mp (hQC hS)
      constructor
      · rw [vec_support (scale s) hcne S,hSc]
        exact hsk
      · have hsr : (s:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hs
        rw [vec_norm_sq,hSc,scale_sq,mul_inv_cancel₀ hsr]
    · intro x hx y hy hxy
      obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hy
      have hST : S ≠ T := fun he => hxy (congrArg (vec (scale s)) he)
      have hfar : ε^2*(s:ℝ) < (delta S T:ℝ) := lt_of_not_ge (hpair hS hT hST)
      rw [vec_dist_sq,scale_sq]
      have hsr : 0 < (s:ℝ) := by exact_mod_cast hs
      simpa only [div_eq_mul_inv] using (lt_div_iff₀ hsr).mpr hfar
    · calc
        d.choose s = (supports d s).card := hCcard.symm
        _ ≤ Q.card*volume d s ε := hbound
        _ = (Q.image (vec (scale s))).card*volume d s ε := by rw [hPcard]

end D8Gilbert

theorem OMA.solution : type_of% @OMA.S_mo_437773.main := D8Gilbert.whole
