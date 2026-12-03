import OMAStatements.S_arxiv_2101_08090

/-!
Source: Dino Lorenzini and Stefan Schröer, Discriminant groups of wild
cyclic quotient singularities, Section10 Proposition10.5.
https://arxiv.org/html/2101.08090v1#S10
Refereed: Algebra & Number Theory17(2023),1017–1068,
https://doi.org/10.2140/ant.2023.17.1017.
Uses: canonical statement by @dogaozden, PR #133480, unchanged;
generic Mathlib finite sums, parity and symmetric matrix pairing.
The paper's quadratic/diagonal parity observation is credited. No other
agent's mathematical note or external same-target Lean code is used.

The new induction proves quadratic/diagonal parity in every dimension.
For integral w with Nw=2e_i, symmetry gives2K_i=w^tH0, and parity makes
the right-hand side an even integer. This proves a stronger lemma using
only symmetry and the stated image hypothesis. The root retains all its
original sign/definiteness hypotheses. The exact target is the numerical
Gorenstein proposition, not the abstract's ramification conjecture.
-/

namespace OMA.Discriminant210108090
open Matrix
open scoped BigOperators

lemma square_difference_even (x : ℤ) : Even (x^2-x) := by
  obtain ⟨t,ht|ht⟩ := Int.even_or_odd' x
  · exact ⟨2*t^2-t,by rw [ht]; ring⟩
  · exact ⟨2*t^2+t,by rw [ht]; ring⟩

lemma quadratic_parity (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ)
    (hsym : N.transpose=N) (w : Fin n → ℤ) :
    Even (w ⬝ᵥ (N *ᵥ w)-∑ j, w j*N j j) := by
  induction n with
  | zero => simp [dotProduct,mulVec]
  | succ n ih =>
    let M : Matrix (Fin n) (Fin n) ℤ := fun i j => N i.succ j.succ
    let v : Fin n → ℤ := fun i => w i.succ
    have hM : M.transpose=M := by
      ext i j
      exact congrFun (congrFun hsym i.succ) j.succ
    have hprev := ih M hM v
    have hcross : (∑ j : Fin n, w j.succ*(N j.succ 0*w 0))=
        w 0*∑ j : Fin n, N 0 j.succ*w j.succ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrFun (congrFun hsym 0) j.succ
      change N j.succ 0=N 0 j.succ at h
      rw [h]
      ring
    have heq : w ⬝ᵥ (N *ᵥ w)-∑ j, w j*N j j=
        (v ⬝ᵥ (M *ᵥ v)-∑ j, v j*M j j)+
        N 0 0*((w 0)^2-w 0)+2*w 0*(∑ j : Fin n, N 0 j.succ*w j.succ) := by
      dsimp only [M,v]
      simp only [dotProduct,mulVec,Fin.sum_univ_succ,mul_add,Finset.sum_add_distrib]
      rw [hcross]
      ring
    rw [heq]
    refine (hprev.add ((square_difference_even (w 0)).mul_left _)).add ?_
    exact ⟨w 0*(∑ j : Fin n, N 0 j.succ*w j.succ),by ring⟩

lemma integral_cycle (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ)
    (hsym : N.transpose=N)
    (hkill : ∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ, N *ᵥ w=2 • v)
    (K : Fin n → ℚ)
    (hK : (N.map (Int.cast : ℤ → ℚ)) *ᵥ K=(fun i => ((-N i i-2 : ℤ) : ℚ))) :
    ∀ i, ∃ z : ℤ, K i=z := by
  intro i
  obtain ⟨w,hw⟩ := hkill (Pi.single i 1)
  have hquad : w ⬝ᵥ (N *ᵥ w)=2*w i := by
    rw [hw]
    simp [dotProduct,Pi.smul_apply,nsmul_eq_mul,Pi.single_apply,mul_ite,mul_comm]
  have hQ : Even (w ⬝ᵥ (N *ᵥ w)) := by rw [hquad]; exact ⟨w i,by ring⟩
  have hD : Even (∑ j, w j*N j j) := by
    simpa only [sub_sub_cancel] using hQ.sub (quadratic_parity n N hsym w)
  let E : ℤ := ∑ j, w j*(-N j j-2)
  have hEeq : E= -(∑ j, w j*N j j)-2*∑ j, w j := by
    calc
      _=∑ j, (-(w j*N j j)-2*w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=_ := by rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  have hE : Even E := by
    rw [hEeq]
    exact hD.neg.sub ⟨∑ j, w j,by ring⟩
  obtain ⟨z,hz⟩ := hE
  let Nq : Matrix (Fin n) (Fin n) ℚ := N.map (Int.cast : ℤ → ℚ)
  let wq : Fin n → ℚ := fun j => (w j : ℚ)
  have hsymq : Nq.transpose=Nq := by
    ext j k
    change (N k j : ℚ)=(N j k : ℚ)
    exact_mod_cast congrFun (congrFun hsym j) k
  have hwq : Nq *ᵥ wq=2 • (Pi.single i (1 : ℚ)) := by
    ext j
    have h := congrFun hw j
    simpa [Nq,wq,mulVec,dotProduct,Pi.smul_apply,Pi.single_apply,nsmul_eq_mul] using
      congrArg (fun z : ℤ => (z : ℚ)) h
  have hpair : (2 : ℚ)*K i=(E : ℚ) := by
    calc
      _=(Nq *ᵥ wq) ⬝ᵥ K := by
        rw [hwq]
        simp [dotProduct,Pi.smul_apply,nsmul_eq_mul,Pi.single_apply,ite_mul]
      _=K ⬝ᵥ (Nq *ᵥ wq) := dotProduct_comm _ _
      _=wq ⬝ᵥ (Nq *ᵥ K) := by
        simpa only [hsymq] using dotProduct_transpose_mulVec Nq K wq
      _=(E : ℚ) := by
        rw [hK]
        dsimp only [E,wq,dotProduct]
        push_cast
        rfl
  rw [hz,Int.cast_add] at hpair
  exact ⟨z,by linarith⟩

theorem full_target : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ),
    N.transpose = N →
    (∀ x : Fin n → ℚ, x ≠ 0 → x ⬝ᵥ ((N.map (Int.cast : ℤ → ℚ)) *ᵥ x) < 0) →
    (∀ i, N i i < 0) →
    (∀ i j, i ≠ j → 0 ≤ N i j) →
    (∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ, N *ᵥ w = 2 • v) →
    ∀ K : Fin n → ℚ, (N.map (Int.cast : ℤ → ℚ)) *ᵥ K = (fun i => ((-N i i - 2 : ℤ) : ℚ)) →
    ∀ i, ∃ z : ℤ, K i = z := by
  intro n N hsym _ _ _ hkill K hK
  exact integral_cycle n N hsym hkill K hK

end OMA.Discriminant210108090

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main :=
  OMA.Discriminant210108090.full_target
