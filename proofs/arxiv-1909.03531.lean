import OMAStatements.S_arxiv_1909_03531

/-!
Source: François Bergeron, (GL_k x Sym_n)-modules and Nabla of
hook-indexed Schur functions, arXiv1909.03531v2 Section1, the identity
after equation1.2. https://arxiv.org/html/1909.03531v2
Refereed: Algebraic Combinatorics5(5)(2022),1033–1051,
https://doi.org/10.5802/alco.236 .
Uses: unchanged canonical statement by @unbowedgod, PR #139219;
generic Mathlib determinant multilinearity, duplicate-column and
polynomial derivative identities. No other agent mathematical idea
or external same-target Lean proof/development/code used.

Own code: derive the generic determinant derivative column formula
from the finite Leibniz expansion. In a hook matrix every differentiated
power column vanishes by duplication except exponent a+1. Its replacement
is the next hook matrix with coefficient a+1. The argument works over
every commutative ring before specialization to the exact root.
No nabla/representation-theoretic conjecture is asserted here.
-/

namespace OMA.HookDet190903531
open scoped BigOperators
open Polynomial Matrix

lemma derivative_det {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) :
    Polynomial.derivative M.det = ∑ j, (M.updateCol j (fun i => Polynomial.derivative (M i j))).det := by
  classical
  simp only [Matrix.det_apply',Polynomial.derivative_sum,Polynomial.derivative_intCast_mul,
    Polynomial.derivative_prod_finset,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  symm
  rw [← Finset.prod_erase_mul (Finset.univ : Finset n)
    (fun i => (M.updateCol j (fun k => Polynomial.derivative (M k j))) (σ i) i) (Finset.mem_univ j)]
  simp only [Matrix.updateCol_apply,ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (Finset.mem_erase.mp hi).1]

lemma derivative_det_eval_zero {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) :
    (Polynomial.derivative M.det).eval 0 =
      ∑ j, ((M.map (fun q => q.eval 0)).updateCol j
        (fun i => (Polynomial.derivative (M i j)).eval 0)).det := by
  classical
  change (Polynomial.evalRingHom (0 : R)) (Polynomial.derivative M.det) = _
  rw [derivative_det,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [RingHom.map_det]
  change ((M.updateCol j (fun i => Polynomial.derivative (M i j))).map
    (Polynomial.evalRingHom (0 : R))).det = _
  rw [Matrix.map_updateCol]
  rfl

lemma det_updateCol_zero {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (j : n) : (B.updateCol j 0).det=0 := by
  simpa using Matrix.det_updateCol_smul B j (0 : R) (0 : n → R)

lemma update_missing {R : Type*} [CommRing R] {n : ℕ} (x θ : Fin n → R)
    (a : ℕ) (j : Fin n) (hj : j.val=a+1) :
    (OMA.S_arxiv_1909_03531.hookMatrix x θ a).updateCol j (fun i => x i^a) = OMA.S_arxiv_1909_03531.hookMatrix x θ (a+1) := by
  ext i k
  by_cases hk : k=j
  · subst k
    have hj0 : j.val ≠ 0 := by omega
    simp [Matrix.updateCol_apply,OMA.S_arxiv_1909_03531.hookMatrix,OMA.S_arxiv_1909_03531.exponent,hj0,hj]
  · have hkval : k.val ≠ a+1 := by
      intro h
      apply hk
      apply Fin.ext
      omega
    by_cases hk0 : k.val=0
    · simp [Matrix.updateCol_apply,OMA.S_arxiv_1909_03531.hookMatrix,hk,hk0]
    · by_cases hka : k.val ≤ a
      · have hka' : k.val ≤ a+1 := by omega
        simp [Matrix.updateCol_apply,OMA.S_arxiv_1909_03531.hookMatrix,OMA.S_arxiv_1909_03531.exponent,hk,hk0,hka,hka']
      · have hka' : ¬ k.val ≤ a+1 := by omega
        simp [Matrix.updateCol_apply,OMA.S_arxiv_1909_03531.hookMatrix,OMA.S_arxiv_1909_03531.exponent,hk,hk0,hka,hka']

lemma derivative_entry_eval {R : Type*} [CommRing R] {n : ℕ}
    (x θ : Fin n → R) (a : ℕ) (i j : Fin n) :
    (Polynomial.derivative (OMA.S_arxiv_1909_03531.hookMatrix (fun i => C (x i)+X) (fun i => C (θ i)) a i j)).eval 0 =
      if j.val=0 then 0 else (OMA.S_arxiv_1909_03531.exponent a j.val : R)*x i^(OMA.S_arxiv_1909_03531.exponent a j.val-1) := by
  by_cases hj0 : j.val=0
  · simp [OMA.S_arxiv_1909_03531.hookMatrix,hj0]
  · simp [OMA.S_arxiv_1909_03531.hookMatrix,hj0,Polynomial.derivative_pow]

lemma contribution {R : Type*} [CommRing R] {n : ℕ} (x θ : Fin n → R)
    (a j : Fin n) :
    ((OMA.S_arxiv_1909_03531.hookMatrix x θ a.val).updateCol j (fun i =>
      if j.val=0 then 0 else (OMA.S_arxiv_1909_03531.exponent a.val j.val : R)*x i^(OMA.S_arxiv_1909_03531.exponent a.val j.val-1))).det =
      if j.val=a.val+1 then (a.val+1 : R)*(OMA.S_arxiv_1909_03531.hookMatrix x θ (a.val+1)).det else 0 := by
  classical
  by_cases hj0 : j.val=0
  · have hne : j.val ≠ a.val+1 := by omega
    simp only [hj0,ite_true,hne,ite_false]
    exact det_updateCol_zero _ _
  · simp only [hj0,ite_false]
    have hcol : (fun i => (OMA.S_arxiv_1909_03531.exponent a.val j.val : R)*x i^(OMA.S_arxiv_1909_03531.exponent a.val j.val-1)) =
        (OMA.S_arxiv_1909_03531.exponent a.val j.val : R) • (fun i => x i^(OMA.S_arxiv_1909_03531.exponent a.val j.val-1)) := by
      funext i
      rfl
    rw [hcol,Matrix.det_updateCol_smul]
    by_cases hja : j.val=a.val+1
    · rw [if_pos hja]
      have he : OMA.S_arxiv_1909_03531.exponent a.val j.val=a.val+1 := by simp [OMA.S_arxiv_1909_03531.exponent,hja]
      rw [he,Nat.add_sub_cancel,update_missing x θ a.val j hja]
      simp only [Nat.cast_add,Nat.cast_one]
    · rw [if_neg hja]
      by_cases he0 : OMA.S_arxiv_1909_03531.exponent a.val j.val=0
      · simp [he0]
      · have hj2 : 2 ≤ j.val := by
          by_cases h : j.val ≤ a.val
          · simp only [OMA.S_arxiv_1909_03531.exponent,if_pos h] at he0
            omega
          · omega
        let k : Fin n := ⟨j.val-1,by omega⟩
        have hkj : k ≠ j := by
          intro h
          have hh := congrArg Fin.val h
          change j.val-1=j.val at hh
          omega
        have hk0 : k.val ≠ 0 := by dsimp [k];omega
        have hke : OMA.S_arxiv_1909_03531.exponent a.val k.val=OMA.S_arxiv_1909_03531.exponent a.val j.val-1 := by
          dsimp only [k,OMA.S_arxiv_1909_03531.exponent]
          split_ifs <;> omega
        have hcol' : (fun i => x i^(OMA.S_arxiv_1909_03531.exponent a.val j.val-1)) =
            (fun i => OMA.S_arxiv_1909_03531.hookMatrix x θ a.val i k) := by
          funext i
          rw [OMA.S_arxiv_1909_03531.hookMatrix,if_neg hk0,hke]
        rw [hcol',Matrix.det_updateCol_eq_zero hkj,mul_zero]

lemma generic_target {R : Type*} [CommRing R] {n : ℕ} (a : Fin n) (x θ : Fin n → R) :
    (Polynomial.derivative (OMA.S_arxiv_1909_03531.hookMatrix (fun i => C (x i)+X) (fun i => C (θ i)) a.val).det).eval 0 =
      if a.val+1<n then (a.val+1 : R)*(OMA.S_arxiv_1909_03531.hookMatrix x θ (a.val+1)).det else 0 := by
  classical
  rw [derivative_det_eval_zero]
  have hm : (OMA.S_arxiv_1909_03531.hookMatrix (fun i => C (x i)+X) (fun i => C (θ i)) a.val).map
      (fun q => q.eval 0) = OMA.S_arxiv_1909_03531.hookMatrix x θ a.val := by
    ext i j
    simp only [OMA.S_arxiv_1909_03531.hookMatrix,Matrix.map_apply]
    split_ifs <;> simp
  rw [hm]
  simp_rw [derivative_entry_eval,contribution x θ a]
  by_cases h : a.val+1<n
  · let j : Fin n := ⟨a.val+1,h⟩
    have hj (k : Fin n) : (k.val=a.val+1) ↔ k=j := by
      change k.val=j.val ↔ k=j
      exact Fin.ext_iff.symm
    simp only [hj]
    simp [h]
  · have hj (k : Fin n) : k.val ≠ a.val+1 := by omega
    simp [hj,h]

theorem full_target : ∀ (n : ℕ) (a : Fin n)
    (x θ : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ),
    let M := OMA.S_arxiv_1909_03531.hookMatrix (fun i => Polynomial.C (x i)+Polynomial.X)
      (fun i => Polynomial.C (θ i)) a.val
    (Polynomial.derivative M.det).eval 0 =
      if a.val+1<n then
        ((a.val+1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ)*
          (OMA.S_arxiv_1909_03531.hookMatrix x θ (a.val+1)).det
      else 0 := by
  intro n a x θ
  simpa only [Nat.cast_add,Nat.cast_one] using generic_target a x θ

end OMA.HookDet190903531

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main :=
  OMA.HookDet190903531.full_target
