import OMAStatements.S_arxiv_2111_01518

/-!
Source: Nikos Frantzikinakis and Bernard Host, Multiple recurrence
and convergence without commutativity, arXiv2111.01518v3 Lemma5.1.
https://arxiv.org/html/2111.01518v3
Refereed: J.LondonMath.Soc.107(5)(2023),1635–1659,
https://doi.org/10.1112/jlms.12721 .
Uses: unchanged canonical statement and generic Mathlib linear-map
extension, polynomial coefficient and degree-composition lemmas.
No external same-target Lean proof/development or code copied.
The @nerotulip90 solved-elsewhere note 28Nov2026 16:14 concerns
the different k1 ergodic-recurrence question, not this polynomial root;
no mathematical ingredient used from it.

Own proof: a rational linear left inverse of the independent coefficient
family produces a functional killing1 and selecting the coefficient of X.
Apply it coefficientwise. It commutes with composition by rational
polynomials. If all positive coefficients were rational, a rational
polynomial composed with p would equal minus X, contradicting degree.
This is the full polynomial lemma, not an ergodic-theory conjecture.
-/

namespace OMA.IrrCoefficients211101518
open Polynomial

noncomputable def coefficientMap (f : ℝ →ₗ[ℚ] ℚ) : ℝ[X] →ₗ[ℚ] ℚ[X] where
  toFun P := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f (map_zero f) P.toFinsupp.coeff))
  map_add' P Q := by
    ext n
    change f ((P+Q).coeff n) = f (P.coeff n)+f (Q.coeff n)
    rw [Polynomial.coeff_add,map_add]
  map_smul' q P := by
    ext n
    change f ((q • P).coeff n) = q • f (P.coeff n)
    rw [Polynomial.coeff_smul]
    exact f.map_smul q (P.coeff n)

lemma coefficientMap_coeff (f : ℝ →ₗ[ℚ] ℚ) (P : ℝ[X]) (n : ℕ) :
    (coefficientMap f P).coeff n = f (P.coeff n) := rfl

lemma coefficientMap_C (f : ℝ →ₗ[ℚ] ℚ) (a : ℝ) :
    coefficientMap f (C a) = C (f a) := by
  ext n
  simp only [coefficientMap_coeff,Polynomial.coeff_C]
  split_ifs <;> simp

lemma coefficientMap_monomial (f : ℝ →ₗ[ℚ] ℚ) (n : ℕ) (a : ℝ) :
    coefficientMap f (monomial n a) = monomial n (f a) := by
  ext k
  simp only [coefficientMap_coeff,Polynomial.coeff_monomial]
  split_ifs <;> simp

lemma coefficientMap_rational_mul (f : ℝ →ₗ[ℚ] ℚ) (R : ℚ[X]) (Q : ℝ[X]) :
    coefficientMap f (R.map (Rat.castHom ℝ) * Q) = R * coefficientMap f Q := by
  classical
  ext n
  simp only [coefficientMap_coeff,Polynomial.coeff_mul,Polynomial.coeff_map,map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  change f ((R.coeff ij.1 : ℝ)*Q.coeff ij.2) = R.coeff ij.1*f (Q.coeff ij.2)
  simpa only [Algebra.smul_def,eq_ratCast,Rat.cast_id] using f.map_smul (R.coeff ij.1) (Q.coeff ij.2)

lemma coefficientMap_comp (f : ℝ →ₗ[ℚ] ℚ) (Q : ℝ[X]) (p : ℚ[X]) :
    coefficientMap f (Q.comp (p.map (Rat.castHom ℝ))) = (coefficientMap f Q).comp p := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR => simp only [add_comp,map_add,hQ,hR]
  | monomial n a =>
    calc
      coefficientMap f ((monomial n a).comp (p.map (Rat.castHom ℝ))) =
          coefficientMap f ((p^n).map (Rat.castHom ℝ) * C a) := by
        rw [monomial_comp,Polynomial.map_pow,mul_comm]
      _ = p^n*C (f a) := by rw [coefficientMap_rational_mul,coefficientMap_C]
      _ = (coefficientMap f (monomial n a)).comp p := by
        rw [coefficientMap_monomial,monomial_comp,mul_comm]

lemma separating_functional (P : ℝ[X]) (hP : 0 < P.natDegree)
    (hv : LinearIndependent ℚ (fun i : Fin (P.natDegree+1) =>
      if (i : ℕ)=0 then (1 : ℝ) else P.coeff i)) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∧
      ∀ i, 1 ≤ i → i ≤ P.natDegree → f (P.coeff i) = if i=1 then 1 else 0 := by
  classical
  let v : Fin (P.natDegree+1) → ℝ := fun i => if (i : ℕ)=0 then 1 else P.coeff i
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination ℚ v).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hv)
  let i1 : Fin (P.natDegree+1) := ⟨1,by omega⟩
  let f : ℝ →ₗ[ℚ] ℚ := (Finsupp.lapply i1).comp g
  have hf (i : Fin (P.natDegree+1)) : f (v i) = if i=i1 then 1 else 0 := by
    have hgi : g (v i) = Finsupp.single i (1 : ℚ) := by
      simpa only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
        LinearMap.id_apply] using LinearMap.congr_fun hg (Finsupp.single i (1 : ℚ))
    change (g (v i)) i1 = _
    rw [hgi,Finsupp.single_apply]
  refine ⟨f,?_,?_⟩
  · let i0 : Fin (P.natDegree+1) := ⟨0,by omega⟩
    have hvi : v i0=1 := by rfl
    have hneq : i0 ≠ i1 := by
      intro heq
      have hh := congrArg Fin.val heq
      change 0=1 at hh
      omega
    simpa only [hvi,if_neg hneq] using hf i0
  · intro i hi hiD
    let ii : Fin (P.natDegree+1) := ⟨i,by omega⟩
    have hvi : v ii=P.coeff i := by
      change (if i=0 then 1 else P.coeff i)=P.coeff i
      rw [if_neg (by omega)]
    have hii : ii=i1 ↔ i=1 := Fin.ext_iff
    simpa only [hvi,hii] using hf ii

lemma map_P (P : ℝ[X]) (hP : 0 < P.natDegree) (f : ℝ →ₗ[ℚ] ℚ)
    (hf : ∀ i, 1 ≤ i → i ≤ P.natDegree → f (P.coeff i) = if i=1 then 1 else 0) :
    coefficientMap f P = X + C (f (P.coeff 0)) := by
  ext i
  rw [coefficientMap_coeff,Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C]
  by_cases hi : i=0
  · subst i; simp
  · by_cases hD : i ≤ P.natDegree
    · rw [hf i (by omega) hD]
      simp [hi,eq_comm]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
      have hi1 : i ≠ 1 := by omega
      simp [hi,hi1,eq_comm]

theorem full_target : ∀ (P Q : ℝ[X]) (p : ℤ[X]), 0 < P.natDegree → 2 ≤ p.natDegree →
    LinearIndependent ℚ (fun i : Fin (P.natDegree + 1) =>
      if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i) →
    ∃ i : ℕ, 1 ≤ i ∧ Irrational ((P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i) := by
  classical
  intro P Q p hP hp hlin
  obtain ⟨f,hf1,hfP⟩ := separating_functional P hP hlin
  have hfrat (q : ℚ) : f (q : ℝ)=0 := by
    simpa only [Algebra.smul_def,eq_ratCast,Rat.cast_id,mul_one,hf1,mul_zero] using f.map_smul q (1 : ℝ)
  by_contra h
  let H := P+Q.comp (p.map (Int.castRingHom ℝ))
  have hH : coefficientMap f H = C (f (H.coeff 0)) := by
    ext i
    rw [coefficientMap_coeff,Polynomial.coeff_C]
    by_cases hi : i=0
    · subst i; simp
    · have hirr : ¬ Irrational (H.coeff i) := by
        intro hiirr
        exact h ⟨i,by omega,hiirr⟩
      obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hirr
      simp only [hi,ite_false]
      rw [hq,hfrat]
  let pQ := p.map (Int.castRingHom ℚ)
  have hpm : pQ.map (Rat.castHom ℝ) = p.map (Int.castRingHom ℝ) := by
    dsimp only [pQ]
    rw [Polynomial.map_map]
    congr 1
  have hpoly : (X : ℚ[X])+C (f (P.coeff 0))+(coefficientMap f Q).comp pQ =
      C (f (H.coeff 0)) := by
    have hh := hH
    change coefficientMap f (P+Q.comp (p.map (Int.castRingHom ℝ))) = _ at hh
    rw [map_add,← hpm,coefficientMap_comp,map_P P hP f hfP] at hh
    exact hh
  have heq : (coefficientMap f Q + C (f (P.coeff 0)-f (H.coeff 0))).comp pQ = -X := by
    rw [Polynomial.add_comp,Polynomial.C_comp,Polynomial.C_sub]
    linear_combination hpoly
  have hd : (coefficientMap f Q + C (f (P.coeff 0)-f (H.coeff 0))).natDegree*pQ.natDegree=1 := by
    simpa only [Polynomial.natDegree_comp,Polynomial.natDegree_neg,Polynomial.natDegree_X]
      using congrArg Polynomial.natDegree heq
  have hpQ : pQ.natDegree=p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  let A := (coefficientMap f Q + C (f (P.coeff 0)-f (H.coeff 0))).natDegree
  have hA : 1 ≤ A := by
    by_contra hn
    have hzero : A=0 := by omega
    change A*pQ.natDegree=1 at hd
    rw [hzero,zero_mul] at hd
    omega
  have hbound := Nat.mul_le_mul hA (show 2 ≤ pQ.natDegree by omega)
  change 1*2 ≤ A*pQ.natDegree at hbound
  change A*pQ.natDegree=1 at hd
  omega

end OMA.IrrCoefficients211101518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main :=
  OMA.IrrCoefficients211101518.full_target
