import OMAStatements.S_mo_132869

namespace D7Summable

lemma lower (n : ℕ) : 1 / ((n : ℝ) + 1) ≤
    Real.pi * (1 / Real.sqrt (1 + (Real.pi * (n : ℝ))^2)) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt (1 + (Real.pi * (n : ℝ))^2) := by positivity
  have h1 : Real.sqrt (1 + (Real.pi * (n : ℝ))^2) ≤ 1 + Real.pi * (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hp : 0 ≤ Real.pi * (n : ℝ) := by positivity
      nlinarith
  have h2 : 1 + Real.pi * (n : ℝ) ≤ Real.pi * ((n : ℝ) + 1) := by
    nlinarith [Real.two_le_pi]
  calc
    _ = Real.pi / (Real.pi * ((n : ℝ) + 1)) := by
      field_simp [Real.pi_ne_zero, ne_of_gt hn]
    _ ≤ Real.pi / Real.sqrt (1 + (Real.pi * (n : ℝ))^2) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hs (h1.trans h2)
    _ = _ := by ring

lemma upper (n : ℕ) : 1 / (1 + (Real.pi * (n : ℝ))^2) ≤
    2 / ((n : ℝ) + 1)^2 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hp : (n : ℝ) ≤ Real.pi * (n : ℝ) := by
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    simpa using mul_le_mul_of_nonneg_right hπ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hs : (n : ℝ)^2 ≤ (Real.pi * (n : ℝ))^2 := by
    simpa only [pow_two] using mul_self_le_mul_self (Nat.cast_nonneg n) hp
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + (Real.pi * (n : ℝ))^2)
    (sq_pos_of_pos hn)).mpr
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

theorem whole : type_of% @OMA.S_mo_132869.main := by
  constructor
  · intro h
    have hh : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) lower (h.mul_left Real.pi)
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  · have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hshift := (summable_nat_add_iff 1).mpr hs
    have hb : Summable (fun n : ℕ => 2 / ((n : ℝ)+1)^2) := by
      simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hshift.mul_left 2
    exact Summable.of_nonneg_of_le (fun n => by positivity) upper hb

end D7Summable

theorem OMA.solution : type_of% @OMA.S_mo_132869.main := D7Summable.whole
