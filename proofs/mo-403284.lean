import OMAStatements.S_mo_403284
import Mathlib

namespace D8Substitution
open Polynomial

lemma irred_retract {R S : Type*} [CommRing R] [CommRing S]
    (ι : R →+* S) (ρ : S →+* R) (h : ∀ x,ρ (ι x)=x) {x : R}
    (hx : Irreducible (ι x)) : Irreducible x := by
  refine ⟨?_,?_⟩
  · intro hu
    exact hx.not_isUnit (hu.map ι)
  · intro a b hab
    have hh : ι x=ι a*ι b := by rw [hab,map_mul]
    rcases hx.isUnit_or_isUnit hh with ha|hb
    · left; simpa only [h] using ha.map ρ
    · right; simpa only [h] using hb.map ρ

noncomputable def lineHom {K : Type*} [Field K] {σ : Type*} (a b : σ → K) :
    MvPolynomial σ K →+* K[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.C (a i)+Polynomial.C (b i-a i)*Polynomial.X)
lemma eval_line {K : Type*} [Field K] {σ : Type*} (a b : σ → K)
    (f : MvPolynomial σ K) (t : K) :
    (lineHom a b f).eval t=MvPolynomial.eval (fun i=>a i+(b i-a i)*t) f := by
  have hh : (Polynomial.evalRingHom t).comp (lineHom a b)=
      MvPolynomial.eval (fun i=>a i+(b i-a i)*t) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineHom]
    · intro i; simp [lineHom]
  exact congrArg (fun h=>h f) hh

lemma positive_line {K : Type*} [Field K] [Infinite K] {σ : Type*}
    (f : MvPolynomial σ K) (hf : ∀ c : K,f≠MvPolynomial.C c) :
    ∃ a b : σ → K,0<(lineHom a b f).natDegree := by
  obtain ⟨b,hb⟩ : ∃ b : σ → K,MvPolynomial.eval b f≠MvPolynomial.eval (0 : σ → K) f := by
    by_contra h
    push_neg at h
    apply hf (MvPolynomial.eval (0 : σ → K) f)
    exact MvPolynomial.funext (fun x=>by simpa using h x)
  refine ⟨0,b,?_⟩
  by_contra h
  have hz : (lineHom (0 : σ → K) b f).natDegree=0 := Nat.eq_zero_of_not_pos h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hz
  have h0 := eval_line (0 : σ → K) b f 0
  have h1 := eval_line (0 : σ → K) b f 1
  rw [hc] at h0 h1
  simp only [eval_C,Pi.zero_apply,zero_add,sub_zero,mul_zero,mul_one] at h0 h1
  exact hb (h1.symm.trans h0)

lemma whole : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (_ : 2≤n)
    (f : MvPolynomial (Fin n) K),(∀ c : K,f≠MvPolynomial.C c) →
    ∃ u : Fin n → MvPolynomial (Fin n) K,
      let v := MvPolynomial.map (algebraMap K (AlgebraicClosure K))
        (MvPolynomial.eval₂Hom MvPolynomial.C u f)
      v≠0 ∧ ¬IsUnit v ∧ ¬Irreducible v := by
  intro K _ _ n hn f hf
  classical
  obtain ⟨a,b,hp⟩ := positive_line f hf
  let j : Fin n := ⟨0,by omega⟩
  let L := AlgebraicClosure K
  let p : K[X] := lineHom a b f
  let q : L[X] := (p.comp (Polynomial.X^2)).map (algebraMap K L)
  have hdeg : 2≤q.natDegree := by
    dsimp [q]
    rw [natDegree_map,natDegree_comp,natDegree_X_pow]
    dsimp [p]
    omega
  have hq0 : q≠0 := by intro h; rw [h,natDegree_zero] at hdeg; omega
  have hqu : ¬IsUnit q := Polynomial.not_isUnit_of_natDegree_pos q (by omega)
  have hqi : ¬Irreducible q := by
    intro h
    have h1 : q.natDegree=1 := natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible L h)
    omega
  let ι : L[X] →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X j)
  let ρ : MvPolynomial (Fin n) L →+* L[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i=>if i=j then Polynomial.X else 0)
  have hret : ∀ r,ρ (ι r)=r := by
    have hh : ρ.comp ι=RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro c; simp [ρ,ι]
      · simp [ρ,ι]
    exact fun r=>congrArg (fun h=>h r) hh
  let u : Fin n → MvPolynomial (Fin n) K :=
    fun i=>MvPolynomial.C (a i)+MvPolynomial.C (b i-a i)*MvPolynomial.X j^2
  let v := MvPolynomial.map (algebraMap K L) (MvPolynomial.eval₂Hom MvPolynomial.C u f)
  have hid : v=ι q := by
    let μ : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L :=
      (MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.eval₂Hom MvPolynomial.C u)
    let ν : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L :=
      ι.comp ((Polynomial.mapRingHom (algebraMap K L)).comp
        ((Polynomial.compRingHom (Polynomial.X^2)).comp (lineHom a b)))
    have hh : μ=ν := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [μ,ν,u,ι,lineHom]
      · intro i; simp [μ,ν,u,ι,lineHom]
    exact congrArg (fun h=>h f) hh
  refine ⟨u,?_,?_,?_⟩
  · change v≠0
    rw [hid]
    intro h
    have hh:=congrArg ρ h
    rw [hret,map_zero] at hh
    exact hq0 hh
  · change ¬IsUnit v
    rw [hid]
    intro h
    exact hqu (by simpa only [hret] using h.map ρ)
  · change ¬Irreducible v
    rw [hid]
    exact fun h=>hqi (irred_retract ι ρ hret h)
end D8Substitution

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := D8Substitution.whole
