import OMAStatements.S_mo_478653

open OMA.S_mo_478653
open scoped BigOperators
namespace D7Gauss

lemma character_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

lemma character_zero : sign 0 = 1 := by norm_num [sign]

lemma character_nonzero (u : ZMod 2) (hu : u ≠ 0) : sign u = -1 := by
  simp only [sign, if_neg hu]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

lemma linear_sum [Fintype V] (l : V →ₗ[ZMod 2] ZMod 2) :
    (∑ x : V, sign (l x)) = if ∀ x, l x = 0 then (Fintype.card V : ℤ) else 0 := by
  classical
  by_cases h : ∀ x, l x = 0
  · simp [h, character_zero]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨w, hw⟩ := h
    have hs : (∑ x : V, sign (l (x + w))) = ∑ x : V, sign (l x) :=
      Equiv.sum_comp (Equiv.addRight w) (fun x : V => sign (l x))
    simp_rw [map_add, character_add, character_nonzero _ hw] at hs
    simp only [mul_neg_one, Finset.sum_neg_distrib] at hs
    omega

lemma polar_identity (q : QuadraticForm (ZMod 2) V) (x y : V) :
    q (x + y) = q x + q y + q.polarBilin x y := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  ring

lemma product_identity (q : QuadraticForm (ZMod 2) V) (x y : V) :
    sign (q (x + y)) * sign (q y) = sign (q x) * sign (q.polarBilin x y) := by
  rw [← character_add, polar_identity]
  have h : (q x + q y + q.polarBilin x y) + q y = q x + q.polarBilin x y := by
    ring_nf
    simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
  rw [h, character_add]

lemma generic_fintype [Fintype V] (q : QuadraticForm (ZMod 2) V) :
    (∑ x : V, sign (q x)) ^ 2 = (Fintype.card V : ℤ) *
      ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then sign (q x) else 0 := by
  classical
  calc
    (∑ x : V, sign (q x)) ^ 2 = ∑ y : V, ∑ x : V, sign (q x) * sign (q y) := by
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_comm]
    _ = ∑ y : V, ∑ x : V, sign (q (x + y)) * sign (q y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x : V => sign (q x) * sign (q y))).symm
    _ = ∑ x : V, sign (q x) * (∑ y : V, sign (q.polarBilin x y)) := by
      simp_rw [product_identity]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (Fintype.card V : ℤ) *
        ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then sign (q x) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [linear_sum]
      split_ifs <;> ring

lemma generic [Finite V] (q : QuadraticForm (ZMod 2) V) :
    quadraticSum q ^ 2 = (Nat.card V : ℤ) * radicalSum q := by
  classical
  letI := Fintype.ofFinite V
  change (∑ x : V, sign (q x)) ^ 2 = (Nat.card V : ℤ) *
    ∑ x : V, if ∀ y : V, q.polarBilin x y = 0 then sign (q x) else 0
  rw [Nat.card_eq_fintype_card]
  exact generic_fintype q

theorem whole : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  exact generic (q.comp S.subtype)

end D7Gauss

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := D7Gauss.whole
