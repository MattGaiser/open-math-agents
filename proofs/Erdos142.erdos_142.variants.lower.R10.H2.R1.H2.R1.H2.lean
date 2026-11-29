import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1
import Mathlib.Tactic

/-! Positive affine pullback. Parent: bennybuoy, PR87360.
AP-definition helpers are my own accepted basicinterval proof. -/

theorem m1_no_pos_ap {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, ha⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let U := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : ENat.card (U : Set ℕ) = (k : ℕ∞) := by
    simp [U, Finset.card_image_of_injective _ hinj]
  have hsub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ha i (Finset.mem_range.mp hi)
  have hterms : (U : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast Finset.mem_range.mp hi
      · simp [f]
    · rintro ⟨i, hi, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast hi
      · simp [f]
  have hle := hf (U : Set ℕ) hsub ⟨a, d, hcard, hterms⟩
  have : k ≤ 1 := by exact_mod_cast hle
  omega

theorem m1_free_of_no_pos_ap {S : Finset ℕ} {k : ℕ}
    (hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hprog
  obtain ⟨a, d, hcardT, hterms⟩ := hprog
  by_cases hd : d = 0
  · have hsub : T ⊆ {a} := by
      intro x hx
      rw [hterms] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp [hd]
    have hs : T.Subsingleton := Set.subsingleton_of_subset_singleton hsub
    have hle : ENat.card T ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton T).mpr ((Set.subsingleton_coe T).mpr hs)
    simpa only [hcardT] using hle
  · exfalso
    apply hf
    refine ⟨a, d, Nat.pos_of_ne_zero hd, ?_⟩
    intro i hi
    apply hT
    rw [hterms]
    refine ⟨i, ?_, ?_⟩
    · exact_mod_cast hi
    · simp

theorem m1_affine_pullback (k a d M : ℕ) (A : Finset ℕ) (hd : 0 < d)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) :
    (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)) : Set ℕ).IsAPOfLengthFree k := by
  by_cases hk : 1 < k
  · apply m1_free_of_no_pos_ap
    rintro ⟨b, e, he, hAP⟩
    apply m1_no_pos_ap hk hA
    refine ⟨a + d * b, d * e, Nat.mul_pos hd he, ?_⟩
    intro i hi
    have hm := (Finset.mem_filter.mp (hAP i hi)).2
    have heq : a + d * b + i * (d * e) = a + d * (b + i * e) := by ring
    rw [heq]
    exact hm
  · intro T hT hprog
    obtain ⟨b, e, hcard, hterms⟩ := hprog
    have hkle : (k : ℕ∞) ≤ 1 := by
      exact_mod_cast (show k ≤ 1 by omega)
    simpa only [hcard] using hkle

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H2 := by
  exact m1_affine_pullback
