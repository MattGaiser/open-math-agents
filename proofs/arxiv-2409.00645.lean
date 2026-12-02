import OMAStatements.S_arxiv_2409_00645

namespace D8Cayley
open OMA.S_arxiv_2409_00645
variable {G : Type*} [Group G]
lemma R_apply (m : ℕ) (g : G) (i : Fin m) (x : G) : R m g (i,x)=(i,x*g) := rfl
lemma covariance {m : ℕ} (n : Equiv.Perm (Fin m × G)) (a g : G)
    (h : n*R m g*n⁻¹=R m a) (i : Fin m) (x : G) :
    n (i,x*g)=((n (i,x)).1,(n (i,x)).2*a) := by
  have hh := congrArg (fun p : Equiv.Perm (Fin m × G) => p (n (i,x))) h
  simpa [Equiv.Perm.mul_apply,R,Prod.map] using hh
lemma forward_form [Fintype G] (m : ℕ) (hm : 0 < m)
    (n : Equiv.Perm (Fin m × G)) (hn : Normalizes m n) :
    ∃ α : G ≃* G,∃ σ : Equiv.Perm (Fin m),∃ h : Fin m → G,
      ∀ i x,n (i,x)=(σ i,h i*α x) := by
  classical
  have hex (g : G) : ∃ a : G,n*R m g*n⁻¹=R m a := by
    obtain ⟨a,ha⟩ := (hn (R m g)).mp ⟨g,rfl⟩
    exact ⟨a,ha.symm⟩
  choose a ha using hex
  let psi : Fin m → Fin m := fun i => (n (i,1)).1
  let h : Fin m → G := fun i => (n (i,1)).2
  have hc (i : Fin m) (x g : G) : n (i,x*g)=((n (i,x)).1,(n (i,x)).2*a g) :=
    covariance n (a g) g (ha g) i x
  have hf (i : Fin m) (x : G) : n (i,x)=(psi i,h i*a x) := by
    simpa only [one_mul] using hc i 1 x
  let i0 : Fin m := ⟨0,hm⟩
  have ham (x y : G) : a (x*y)=a x*a y := by
    have hh := hc i0 x y
    rw [hf i0 (x*y),hf i0 x] at hh
    have hh2 := congrArg Prod.snd hh
    exact mul_left_cancel (hh2.trans (mul_assoc _ _ _))
  have hai : Function.Injective a := by
    intro x y hxy
    have hh : n (i0,x)=n (i0,y) := by rw [hf i0 x,hf i0 y,hxy]
    exact congrArg Prod.snd (n.injective hh)
  let alpha : G ≃* G := { Equiv.ofBijective a ⟨hai,Finite.injective_iff_surjective.mp hai⟩ with
    map_mul' := ham }
  have hps : Function.Surjective psi := by
    intro j
    obtain ⟨⟨i,x⟩,hi⟩ := n.surjective (j,1)
    refine ⟨i,?_⟩
    have hh := congrArg Prod.fst hi
    simpa only [hf,Prod.fst] using hh
  let sigma : Equiv.Perm (Fin m) :=
    Equiv.ofBijective psi ⟨Finite.injective_iff_surjective.mpr hps,hps⟩
  exact ⟨alpha,sigma,h,hf⟩
lemma conjugate_form {m : ℕ} (n : Equiv.Perm (Fin m × G))
    (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x,n (i,x)=(σ i,h i*α x)) (g : G) : n*R m g*n⁻¹=R m (α g) := by
  apply Equiv.ext
  intro v
  obtain ⟨⟨i,x⟩,rfl⟩ := n.surjective v
  change n (R m g (n.symm (n (i,x))))=R m (α g) (n (i,x))
  rw [n.symm_apply_apply,R_apply,hf i (x*g),hf i x,R_apply]
  simp [map_mul,mul_assoc]
lemma normalizes_form {m : ℕ} (n : Equiv.Perm (Fin m × G))
    (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x,n (i,x)=(σ i,h i*α x)) : Normalizes m n := by
  intro p
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨α g,(conjugate_form n α σ h hf g).symm⟩
  · rintro ⟨g,hg⟩
    refine ⟨α.symm g,?_⟩
    have hh : n*R m (α.symm g)*n⁻¹=n*p*n⁻¹ := by
      rw [conjugate_form n α σ h hf,α.apply_symm_apply]
      exact hg
    have hh' := congrArg (fun q : Equiv.Perm (Fin m × G) => n⁻¹*q*n) hh
    simpa [mul_assoc] using hh'
end D8Cayley

namespace D8Cayley
open OMA.S_arxiv_2409_00645
variable {G : Type*} [Group G] {m : ℕ}
lemma aut_condition (S : Fin m → Fin m → Set G) (n : Equiv.Perm (Fin m × G))
    (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hf : ∀ i x,n (i,x)=(σ i,h i*α x)) : IsAut S n ↔
    ∀ i j,S (σ i) (σ j)={t | ∃ s ∈ S i j,t=h j*α s*(h i)⁻¹} := by
  constructor
  · intro ha
    have hmem (i j : Fin m) (s : G) : s ∈ S i j ↔
        h j*α s*(h i)⁻¹ ∈ S (σ i) (σ j) := by
      simpa [Arc,hf] using ha (i,1) (j,s)
    intro i j
    ext t
    constructor
    · intro ht
      let s := α.symm ((h j)⁻¹*t*h i)
      have he : h j*α s*(h i)⁻¹=t := by simp [s,mul_assoc]
      exact ⟨s,(hmem i j s).mpr (he ▸ ht),he.symm⟩
    · rintro ⟨s,hs,rfl⟩
      exact (hmem i j s).mp hs
  · intro hs
    rintro ⟨i,x⟩ ⟨j,y⟩
    change y*x⁻¹ ∈ S i j ↔ (n (j,y)).2*((n (i,x)).2)⁻¹ ∈ S (n (i,x)).1 (n (j,y)).1
    rw [hf i x,hf j y]
    dsimp only [Prod.fst,Prod.snd]
    have he : (h j*α y)*(h i*α x)⁻¹=h j*α (y*x⁻¹)*(h i)⁻¹ := by
      simp [map_mul,mul_inv_rev,mul_assoc]
    rw [he,hs i j]
    change y*x⁻¹ ∈ S i j ↔ ∃ s ∈ S i j,h j*α (y*x⁻¹)*(h i)⁻¹=h j*α s*(h i)⁻¹
    constructor
    · intro hh
      exact ⟨y*x⁻¹,hh,rfl⟩
    · rintro ⟨s,hsm,heq⟩
      have heq' : α (y*x⁻¹)=α s := mul_left_cancel (mul_right_cancel heq)
      have heq'' : y*x⁻¹=s := α.injective heq'
      exact heq''.symm ▸ hsm
lemma whole : ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (S : Fin m → Fin m → Set G),
    (∀ i,(1:G) ∉ S i i) → ∀ n : Equiv.Perm (Fin m × G),
      (IsAut S n ∧ Normalizes m n) ↔ ∃ α : G ≃* G,∃ σ : Equiv.Perm (Fin m),∃ h : Fin m → G,
        (∀ i x,n (i,x)=(σ i,h i*α x)) ∧
          ∀ i j,S (σ i) (σ j)={t | ∃ s ∈ S i j,t=h j*α s*(h i)⁻¹} := by
  intro G _ _ m S hloop n
  constructor
  · rintro ⟨ha,hn⟩
    by_cases hm : m=0
    · subst m
      refine ⟨MulEquiv.refl G,Equiv.refl _,fun _ => 1,?_,?_⟩
      · intro i;exact Fin.elim0 i
      · intro i;exact Fin.elim0 i
    · obtain ⟨α,σ,h,hf⟩ := forward_form m (Nat.pos_of_ne_zero hm) n hn
      exact ⟨α,σ,h,hf,(aut_condition S n α σ h hf).mp ha⟩
  · rintro ⟨α,σ,h,hf,hs⟩
    exact ⟨(aut_condition S n α σ h hf).mpr hs,normalizes_form n α σ h hf⟩
end D8Cayley

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := D8Cayley.whole
