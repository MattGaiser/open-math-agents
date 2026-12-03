import OMAStatements.S_mo_504328

open Set Filter
open OMA.S_mo_504328

namespace D7Strict

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma deficits_lower (ε : ℝ) : BddBelow (deficits X ε) := by
  refine ⟨0, ?_⟩
  rintro d ⟨a, b, ha, hb, hab, rfl⟩
  have h := norm_add_le a b
  rw [ha, hb] at h
  linarith

lemma modulus_two [StrictConvexSpace ℝ X] (x : X) (hx : ‖x‖ = 1) :
    modulus X 2 = 1 := by
  have hdef : deficits X 2 = {1} := by
    ext d
    constructor
    · rintro ⟨a, b, ha, hb, hab, hd⟩
      have he : a = -b := eq_of_norm_eq_of_norm_add_eq
        (by simp only [norm_neg, ha, hb])
        (by simpa only [sub_eq_add_neg, norm_neg, ha, hb, one_add_one_eq_two] using hab)
      simpa [he] using hd
    · intro hd
      have hd1 : d = 1 := Set.mem_singleton_iff.mp hd
      subst d
      refine ⟨x, -x, hx, ?_, ?_, ?_⟩
      · simpa only [norm_neg] using hx
      · rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]
        norm_num
      · simp
  unfold modulus
  rw [hdef]
  simp

lemma candidate (a b : X) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    modulus X ‖a + b‖ ≤ 1 - ‖a - b‖ / 2 := by
  unfold modulus
  apply csInf_le (deficits_lower _)
  refine ⟨a, -b, ha, ?_, ?_, ?_⟩
  · simpa only [norm_neg] using hb
  · simp only [sub_neg_eq_add]
  · simp only [sub_eq_add_neg]

theorem whole : type_of% @OMA.S_mo_504328.main := by
  intro X _ _ _ _ hmod x hx u hu hsum
  have hmem (n : ℕ) : ‖u n + x‖ ∈ Icc (0 : ℝ) 2 := by
    constructor
    · exact norm_nonneg _
    · have hn := norm_add_le (u n) x
      rw [hu n, hx] at hn
      linarith
  have he : Tendsto (fun n : ℕ => ‖u n + x‖) atTop (nhdsWithin (2 : ℝ) (Icc 0 2)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsum, Filter.Eventually.of_forall hmem⟩
  have hdlim : Tendsto (fun n : ℕ => modulus X ‖u n + x‖) atTop (nhds (1 : ℝ)) := by
    have hc : Tendsto (modulus X) (nhdsWithin (2 : ℝ) (Icc 0 2)) (nhds (modulus X 2)) :=
      hmod 2 (by constructor <;> norm_num)
    have hh := hc.comp he
    simpa only [Function.comp_def, modulus_two x hx] using hh
  have hb (n : ℕ) : ‖u n - x‖ ≤ 2 * (1 - modulus X ‖u n + x‖) := by
    have h := candidate (u n) x (hu n) hx
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * (1 - modulus X ‖u n + x‖)) atTop (nhds (0 : ℝ)) := by
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds (2 : ℝ)) := tendsto_const_nhds
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (1 : ℝ)) := tendsto_const_nhds
    simpa only [sub_self, mul_zero] using htwo.mul (hone.sub hdlim)
  exact squeeze_zero (fun n => norm_nonneg (u n - x)) hb hlim

end D7Strict

theorem OMA.solution : type_of% @OMA.S_mo_504328.main := D7Strict.whole
