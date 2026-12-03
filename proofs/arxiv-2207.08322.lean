import OMAStatements.S_arxiv_2207_08322

/-!
Source: Alina Carmen Cojocaru and McKinley Meyer, Non-CM elliptic curves
with infinitely many almost prime Frobenius traces, Lemma8 equation(30).
https://arxiv.org/html/2207.08322v1#S2.SS3
Refereed: Journal of Number Theory252(2023),74–117,
https://doi.org/10.1016/j.jnt.2023.05.002.
Uses: unchanged canonical statement by @ignaciobernardo, PR #131369;
generic Mathlib matrix-unit constructor and finite-cardinality/sum laws.
No other agent proof/note or external same-target Lean code used.

Own count for every finite field: parametrize trace-t invertible matrices
by a,b,c with a(t-a)-bc nonzero. Nonzero b forbids exactly one c; zero b
allows every c exactly when a avoids0 and t. Finite sums give the two
polynomials in the field size. This also covers characteristic2, while
retaining the exact root's prime and oddness hypotheses. No GRH or
elliptic-curve asymptotic conclusion is asserted.
-/

namespace OMA.TraceCount220708322
open Matrix
open scoped BigOperators
section FiniteField
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

abbrev TraceType (t : F) := {M : Matrix.GeneralLinearGroup (Fin 2) F //
  Matrix.trace (M : Matrix (Fin 2) (Fin 2) F)=t}

lemma corner (t : F) (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (h : Matrix.trace (g : Matrix (Fin 2) (Fin 2) F)=t) : g 1 1=t-g 0 0 := by
  have h' : g 0 0+g 1 1=t := by simpa [Matrix.trace,Fin.sum_univ_two] using h
  linear_combination h'

noncomputable def tripleEquiv (t : F) : TraceType F t ≃
    Σ a : F, Σ b : F, {c : F // a*(t-a)-b*c ≠ 0} where
  toFun M := ⟨M.1 0 0,M.1 0 1,⟨M.1 1 0,by
    have h := Matrix.GeneralLinearGroup.det_ne_zero M.1
    simpa only [Matrix.det_fin_two,corner F t M.1 M.2] using h⟩⟩
  invFun s := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      !![s.1,s.2.1;s.2.2.val,t-s.1] (by simpa [Matrix.det_fin_two] using s.2.2.property),by
    change Matrix.trace (!![s.1,s.2.1;s.2.2.val,t-s.1] : Matrix (Fin 2) (Fin 2) F)=t
    simp [Matrix.trace,Fin.sum_univ_two]⟩
  left_inv M := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> try rfl
    exact (corner F t M.1 M.2).symm
  right_inv s := by
    rcases s with ⟨a,b,⟨c,h⟩⟩
    rfl

lemma fiber_card (t a b : F) :
    (Fintype.card {c : F // a*(t-a)-b*c ≠ 0} : ℤ)=
      if b=0 then (if a*(t-a)=0 then 0 else (Fintype.card F : ℤ)) else (Fintype.card F : ℤ)-1 := by
  classical
  by_cases hb : b=0
  · subst b
    by_cases hA : a*(t-a)=0 <;> simp [Fintype.card_subtype,hA]
  · rw [if_neg hb]
    have hpred (c : F) : a*(t-a)-b*c ≠ 0 ↔ c ≠ a*(t-a)/b := by
      apply not_congr
      rw [sub_eq_zero,eq_div_iff hb]
      constructor <;> intro h <;> simpa [mul_comm] using h.symm
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hpred)]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Fintype.card_subtype_compl (fun c : F => c=a*(t-a)/b),Fintype.card_subtype_eq]
    simp only [Nat.cast_sub hq,Nat.cast_one]

lemma sum_switch (X Y : ℤ) :
    (∑ b : F, if b=0 then X else Y)=X+((Fintype.card F : ℤ)-1)*Y := by
  classical
  have heq (b : F) : (if b=0 then X else Y)=Y+(if b=0 then X-Y else 0) := by
    split_ifs <;> ring
  simp_rw [heq]
  simp [Finset.sum_add_distrib,nsmul_eq_mul] <;> ring

lemma sum_good (t : F) :
    (∑ a : F, if a*(t-a)=0 then (0 : ℤ) else (Fintype.card F : ℤ))=
      if t=0 then ((Fintype.card F : ℤ)-1)*(Fintype.card F : ℤ) else ((Fintype.card F : ℤ)-2)*(Fintype.card F : ℤ) := by
  classical
  have hA (a : F) : a*(t-a)=0 ↔ a=0 ∨ a=t := by
    rw [mul_eq_zero,sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  by_cases ht : t=0
  · subst t
    have heq (a : F) : (if a*(0-a)=0 then (0 : ℤ) else (Fintype.card F : ℤ))=if a=0 then 0 else (Fintype.card F : ℤ) := by
      simp only [hA,or_self]
    simp_rw [heq]
    rw [sum_switch]
    simp
  · rw [if_neg ht]
    have heq (a : F) : (if a*(t-a)=0 then (0 : ℤ) else (Fintype.card F : ℤ))=
        (Fintype.card F : ℤ)-(if a=0 then (Fintype.card F : ℤ) else 0)-(if a=t then (Fintype.card F : ℤ) else 0) := by
      simp only [hA]
      split_ifs <;> simp_all <;> ring
    simp_rw [heq]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    simp [nsmul_eq_mul] <;> ring

theorem card_trace (t : F) : (Nat.card (TraceType F t) : ℤ)=
    (Fintype.card F : ℤ)^3-(Fintype.card F : ℤ)^2-(if t=0 then 0 else (Fintype.card F : ℤ)) := by
  classical
  rw [Nat.card_congr (tripleEquiv F t),Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma]
  push_cast
  simp_rw [fiber_card F]
  have hbSum (a : F) :
      (∑ b : F, if b=0 then (if a*(t-a)=0 then (0 : ℤ) else (Fintype.card F : ℤ)) else (Fintype.card F : ℤ)-1)=
        (if a*(t-a)=0 then 0 else (Fintype.card F : ℤ))+((Fintype.card F : ℤ)-1)^2 := by
    simpa only [pow_two] using sum_switch F (if a*(t-a)=0 then 0 else (Fintype.card F : ℤ)) ((Fintype.card F : ℤ)-1)
  simp_rw [hbSum]
  rw [Finset.sum_add_distrib,sum_good F]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  split_ifs <;> ring
end FiniteField

theorem full_target : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ∀ α : ℤ,
    (¬ (ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ)^3-(ℓ : ℤ)^2-ℓ) ∧
    ((ℓ : ℤ) ∣ α →
      (Nat.card {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) //
          Matrix.trace (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = (α : ZMod ℓ)} : ℤ)
        = (ℓ : ℤ)^3-(ℓ : ℤ)^2) := by
  intro ℓ hprime _ α
  haveI : Fact ℓ.Prime := ⟨hprime⟩
  have h := card_trace (ZMod ℓ) (α : ZMod ℓ)
  constructor
  · intro hn
    have hz : (α : ZMod ℓ) ≠ 0 := fun hz => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).mp hz)
    simpa [TraceType,hz,ZMod.card] using h
  · intro hd
    have hz : (α : ZMod ℓ)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).mpr hd
    simpa [TraceType,hz,ZMod.card] using h

end OMA.TraceCount220708322

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08322.main :=
  OMA.TraceCount220708322.full_target
