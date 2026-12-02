import OMAStatements.S_mo_44799

/-! Independent central-entry cancellation and multilinearity proof. -/

namespace D8StandardShift

lemma ofFn_update {R : Type*} {r : ℕ} (v : Fin r → R) (i : Fin r) (a : R) :
    List.ofFn (Function.update v i a)=(List.ofFn v).set i.val a := by
  simp [List.ofFn_eq_map,(List.nodup_finRange r).map_update]

lemma prod_set_adjacent {R : Type*} [Monoid R] (l : List R) (i : ℕ) (hi : i+1 < l.length)
    (hc : Commute l[i] l[i+1]) :
    ((l.set i l[i+1]).set (i+1) l[i]).prod=l.prod := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      cases l with
      | nil => simp at hi
      | cons b t =>
        have hab : Commute a b := hc
        change b*(a*t.prod)=a*(b*t.prod)
        rw [← mul_assoc,hab.eq.symm,mul_assoc]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a t =>
      have ht : i+1 < t.length := by simp only [List.length_cons] at hi;omega
      have hc' : Commute t[i] t[i+1] := hc
      have hh := ih t ht hc'
      change a*(((t.set i t[i+1]).set (i+1) t[i]).prod)=a*t.prod
      exact congrArg (fun z : R => a*z) hh

lemma ofFn_comp_swap {R : Type*} {r : ℕ} (v : Fin r → R) (i j : Fin r) (hij : i ≠ j) :
    List.ofFn (v ∘ Equiv.swap i j)=((List.ofFn v).set i.val (v j)).set j.val (v i) := by
  have hf : v ∘ Equiv.swap i j=Function.update (Function.update v i (v j)) j (v i) := by
    funext a
    by_cases hai : a=i <;> by_cases haj : a=j <;>
      simp_all [Function.comp_apply,Equiv.swap_apply_def,Function.update_apply]
  rw [hf,ofFn_update,ofFn_update]

lemma prod_comp_swap_adjacent {R : Type*} [Monoid R] {r : ℕ} (v : Fin r → R)
    (i j : Fin r) (hij : j.val=i.val+1) (hc : Commute (v i) (v j)) :
    (List.ofFn (v ∘ Equiv.swap i j)).prod=(List.ofFn v).prod := by
  have hne : i ≠ j := by intro h;have he := congrArg Fin.val h;omega
  rw [ofFn_comp_swap v i j hne]
  have hp : i.val+1 < (List.ofFn v).length := by simp only [List.length_ofFn];omega
  have hvi : (List.ofFn v)[i.val]=v i := by simp
  have hvj : (List.ofFn v)[i.val+1]=v j := by simpa only [← hij] using (show (List.ofFn v)[j.val]=v j by simp)
  have hc' : Commute (List.ofFn v)[i.val] (List.ofFn v)[i.val+1] := by rw [hvi,hvj];exact hc
  have hh := prod_set_adjacent (List.ofFn v) i.val hp hc'
  simpa only [hvi,hvj,hij] using hh

abbrev blocks (m : ℕ) : Fin m × Fin 2 ≃ Fin (m*2) := finProdFinEquiv

def partner (m : ℕ) (p : Fin (m*2)) : Fin (m*2) :=
  blocks m ((blocks m |>.symm p).1,(blocks m |>.symm p).2.rev)

lemma partner_apply (m : ℕ) (a : Fin m) (b : Fin 2) :
    partner m (blocks m (a,b))=blocks m (a,b.rev) := by
  simp only [partner,Equiv.symm_apply_apply]

lemma partner_partner (m : ℕ) (p : Fin (m*2)) : partner m (partner m p)=p := by
  simp only [partner,Equiv.symm_apply_apply,Fin.rev_rev,Prod.mk.eta,Equiv.apply_symm_apply]

lemma partner_ne (m : ℕ) (p : Fin (m*2)) : partner m p ≠ p := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (blocks m).surjective p
  rw [partner_apply]
  intro h
  have hb : b.rev=b := congrArg Prod.snd ((blocks m).injective h)
  have hrev : ∀ b : Fin 2,b.rev ≠ b := by decide +kernel
  exact hrev b hb

lemma prod_partner {R : Type*} [Monoid R] (m : ℕ) (v : Fin (m*2) → R) (p : Fin (m*2))
    (hc : Commute (v p) (v (partner m p))) :
    (List.ofFn (v ∘ Equiv.swap p (partner m p))).prod=(List.ofFn v).prod := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (blocks m).surjective p
  fin_cases b
  · simp only [partner_apply,show (0:Fin 2).rev=1 from rfl] at hc ⊢
    have hadj : (blocks m (a,1)).val=(blocks m (a,0)).val+1 := by
      change 1+2*a.val=(0+2*a.val)+1
      omega
    exact prod_comp_swap_adjacent v _ _ hadj hc
  · simp only [partner_apply,show (1:Fin 2).rev=0 from rfl] at hc ⊢
    rw [Equiv.swap_comm]
    have hadj : (blocks m (a,1)).val=(blocks m (a,0)).val+1 := by
      change 1+2*a.val=(0+2*a.val)+1
      omega
    exact prod_comp_swap_adjacent v _ _ hadj hc.symm

end D8StandardShift

namespace D8StandardShift
open OMA.S_mo_44799

noncomputable def flip (m : ℕ) (i : Fin (m*2)) (σ : Equiv.Perm (Fin (m*2))) :
    Equiv.Perm (Fin (m*2)) := σ*Equiv.swap (σ⁻¹ i) (partner m (σ⁻¹ i))

lemma position_flip (m : ℕ) (i : Fin (m*2)) (σ : Equiv.Perm (Fin (m*2))) :
    (flip m i σ)⁻¹ i=partner m (σ⁻¹ i) := by
  apply (flip m i σ).injective
  change (flip m i σ) ((flip m i σ).symm i)=
    (flip m i σ) (partner m (σ.symm i))
  rw [Equiv.apply_symm_apply]
  change i=σ (Equiv.swap (σ.symm i) (partner m (σ.symm i)) (partner m (σ.symm i)))
  rw [Equiv.swap_apply_right,Equiv.apply_symm_apply]

lemma flip_flip (m : ℕ) (i : Fin (m*2)) (σ : Equiv.Perm (Fin (m*2))) :
    flip m i (flip m i σ)=σ := by
  let p := σ⁻¹ i
  calc
    flip m i (flip m i σ)=flip m i σ*Equiv.swap (partner m p) p := by
      change flip m i σ*Equiv.swap ((flip m i σ)⁻¹ i) (partner m ((flip m i σ)⁻¹ i))=_
      simp only [position_flip,partner_partner,p]
    _ = (σ*Equiv.swap p (partner m p))*Equiv.swap (partner m p) p := rfl
    _ = σ := by
      rw [Equiv.swap_comm (partner m p) p]
      apply Equiv.ext
      intro a
      simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_self]

lemma flip_ne (m : ℕ) (i : Fin (m*2)) (σ : Equiv.Perm (Fin (m*2))) : flip m i σ ≠ σ := by
  intro h
  have he := congrArg (fun τ : Equiv.Perm (Fin (m*2)) => τ⁻¹ i) h
  rw [position_flip] at he
  exact partner_ne m (σ⁻¹ i) he

lemma sign_flip (m : ℕ) (i : Fin (m*2)) (σ : Equiv.Perm (Fin (m*2))) :
    ((Equiv.Perm.sign (flip m i σ) : ℤˣ) : ℤ)= -((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  have hp : σ⁻¹ i ≠ partner m (σ⁻¹ i) := Ne.symm (partner_ne m (σ⁻¹ i))
  rw [flip,map_mul,Equiv.Perm.sign_swap hp]
  change ((Equiv.Perm.sign σ : ℤˣ) : ℤ)*(-1)= -((Equiv.Perm.sign σ : ℤˣ) : ℤ)
  ring

lemma product_flip {R : Type*} [Monoid R] (m : ℕ) (v : Fin (m*2) → R) (i : Fin (m*2))
    (hc : ∀ y : R,Commute (v i) y) (σ : Equiv.Perm (Fin (m*2))) :
    (List.ofFn (fun j => v (flip m i σ j))).prod=(List.ofFn (fun j => v (σ j))).prod := by
  have hc' : Commute ((v ∘ σ) (σ⁻¹ i)) ((v ∘ σ) (partner m (σ⁻¹ i))) := by
    change Commute (v (σ (σ.symm i))) (v (σ (partner m (σ.symm i))))
    rw [Equiv.apply_symm_apply]
    exact hc _
  change (List.ofFn ((v ∘ σ) ∘ Equiv.swap (σ⁻¹ i) (partner m (σ⁻¹ i)))).prod=
    (List.ofFn (v ∘ σ)).prod
  exact prod_partner m (v ∘ σ) (σ⁻¹ i) hc'

lemma central_zero_twice {R : Type*} [Ring R] (m : ℕ) (v : Fin (m*2) → R) (i : Fin (m*2))
    (hc : ∀ y : R,Commute (v i) y) : stdPoly v=0 := by
  classical
  unfold stdPoly
  apply Finset.sum_involution (fun σ _ => flip m i σ)
  · intro σ _
    rw [product_flip m v i hc σ,sign_flip]
    simp
  · intro σ _ _
    exact flip_ne m i σ
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    exact flip_flip m i σ

noncomputable def alt {R : Type*} [Ring R] (r : ℕ) :=
  (MultilinearMap.mkPiAlgebraFin ℤ r R).alternatization

lemma alt_apply {R : Type*} [Ring R] {r : ℕ} (v : Fin r → R) : alt r v=stdPoly v := by
  classical
  simp only [alt,MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.mkPiAlgebraFin_apply,stdPoly,Units.smul_def]

end D8StandardShift

namespace D8StandardShift
open OMA.S_mo_44799

lemma central_zero {R : Type*} [Ring R] {r : ℕ} (hr : Even r) (v : Fin r → R) (i : Fin r)
    (hc : ∀ y : R,Commute (v i) y) : stdPoly v=0 := by
  obtain ⟨m,hm⟩ := hr
  have heq : r=m*2 := by omega
  clear hm
  subst r
  exact central_zero_twice m v i hc

lemma add_central {R : Type*} [Ring R] {r : ℕ} (hr : Even r) (v w : Fin r → R)
    (hc : ∀ i : Fin r,∀ y : R,Commute (w i) y) : stdPoly (fun i => v i+w i)=stdPoly v := by
  classical
  let f := alt (R := R) r
  let shift (S : Finset (Fin r)) (i : Fin r) := if i ∈ S then v i+w i else v i
  have hz (u : Fin r → R) (i : Fin r) : f (Function.update u i (w i))=0 := by
    have hz' : stdPoly (Function.update u i (w i))=0 := by
      apply central_zero hr _ i
      intro y
      simpa using hc i y
    simpa only [f,alt_apply] using hz'
  have hS (S : Finset (Fin r)) : f (shift S)=f v := by
    induction S using Finset.induction_on with
    | empty => simp [shift]
    | @insert i S hi ih =>
      let cur := shift S
      have hci : cur i=v i := by simp [cur,shift,hi]
      have hcur : Function.update cur i (v i)=cur := by
        funext j
        by_cases hji : j=i
        · subst j
          simpa using hci.symm
        · simp [hji,Ne.symm hji]
      have heNew : shift (insert i S)=Function.update cur i (v i+w i) := by
        funext j
        by_cases hji : j=i
        · subst j
          simp [shift]
        · simp [shift,cur,Function.update_apply,hji,Ne.symm hji]
      calc
        f (shift (insert i S))=f (Function.update cur i (v i+w i)) := congrArg f heNew
        _ = f (Function.update cur i (v i))+f (Function.update cur i (w i)) :=
          f.toMultilinearMap.map_update_add cur i (v i) (w i)
        _ = f cur+0 := by rw [hcur,hz]
        _ = f v := by simpa only [add_zero,cur] using ih
  have hall := hS Finset.univ
  have heAll : shift Finset.univ=(fun i => v i+w i) := by funext i;simp [shift]
  rw [heAll] at hall
  simpa only [f,alt_apply] using hall

lemma whole : ∀ (k : Type) [Field k] (n r : ℕ),Even r →
    ∀ (A : Fin r → Matrix (Fin n) (Fin n) k) (α : Fin r → k),
      stdPoly (fun i => A i+α i • (1 : Matrix (Fin n) (Fin n) k))=stdPoly A := by
  intro k _ n r hr A α
  apply add_central hr A (fun i => α i • (1 : Matrix (Fin n) (Fin n) k))
  intro i y
  change (α i • (1 : Matrix (Fin n) (Fin n) k))*y=y*(α i • 1)
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]

end D8StandardShift

theorem OMA.solution : type_of% @OMA.S_mo_44799.main := D8StandardShift.whole
