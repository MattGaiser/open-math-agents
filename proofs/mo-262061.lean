import OMAStatements.S_mo_262061
import Mathlib.Tactic

namespace D7Padic

lemma quadratic_norm_le_one (p : ℕ) [Fact p.Prime] (a b : ℤ) (x : ℚ_[p])
    (h : x ^ 2 - (a : ℚ_[p]) * x + (b : ℚ_[p]) = 0) : ‖x‖ ≤ 1 := by
  by_contra hle
  have hx : 1 < ‖x‖ := lt_of_not_ge hle
  have heq : x ^ 2 = (a : ℚ_[p]) * x - (b : ℚ_[p]) := by linear_combination h
  have hmax : max ‖(a : ℚ_[p]) * x‖ ‖-(b : ℚ_[p])‖ ≤ ‖x‖ := by
    apply max_le
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) (Padic.norm_int_le_one a)
    · rw [norm_neg]
      exact (Padic.norm_int_le_one b).trans hx.le
  have hn : ‖x‖ ^ 2 = ‖(a : ℚ_[p]) * x + -(b : ℚ_[p])‖ := by
    rw [← norm_pow, heq, sub_eq_add_neg]
  have hs : ‖x‖ ^ 2 ≤ ‖x‖ := by
    rw [hn]
    exact (Padic.nonarchimedean _ _).trans hmax
  nlinarith [sq_nonneg (‖x‖ - 1)]

lemma residue_root (p : ℕ) [Fact p.Prime] (a b : ℤ) (x : ℚ_[p])
    (h : x ^ 2 - (a : ℚ_[p]) * x + (b : ℚ_[p]) = 0) :
    ∃ r : ZMod p, r ^ 2 - (a : ZMod p) * r + (b : ZMod p) = 0 := by
  let z : ℤ_[p] := ⟨x, quadratic_norm_le_one p a b x h⟩
  have hz : z ^ 2 - (a : ℤ_[p]) * z + (b : ℤ_[p]) = 0 := by
    apply PadicInt.ext
    simpa only [PadicInt.coe_sub, PadicInt.coe_add, PadicInt.coe_pow,
      PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_zero] using h
  refine ⟨PadicInt.toZMod z, ?_⟩
  have hr := congrArg (PadicInt.toZMod (p := p)) hz
  simpa only [map_sub, map_add, map_pow, map_mul, map_intCast, map_zero] using hr

def reduced_no_root : ∀ r : ZMod 7, r ^ 2 - 3 * r + 1 ≠ 0 := by decide +kernel

lemma no_root [Fact (Nat.Prime 7)] (x : ℚ_[7]) : x ^ 2 - 3 * x + 1 ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := residue_root 7 3 1 x (by simpa using h)
  exact reduced_no_root r (by simpa using hr)

theorem whole : ∀ [Fact (Nat.Prime 7)],
    (∀ x : ℚ_[7], x ^ 2 - 3 * x + 1 ≠ 0) ∧
      ¬ ∃ (x : ℚ_[7]) (v : Fin 2 → ℚ_[7]), v ≠ 0 ∧
        (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[7]).mulVec v = x • v := by
  intro hp
  refine ⟨no_root, ?_⟩
  rintro ⟨x, v, hv, hMv⟩
  have e0 := congrFun hMv 0
  have e1 := congrFun hMv 1
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hv0 : v 0 ≠ 0 := by
    intro hz
    have hv1 : v 1 = 0 := by simpa [hz] using e0
    apply hv
    funext i
    fin_cases i <;> simp [hz, hv1]
  have hpoly : (x ^ 2 - 3 * x + 1) * v 0 = 0 := by
    linear_combination -(x - 1) * e0 - e1
  exact (mul_ne_zero (no_root x) hv0) hpoly

end D7Padic

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := D7Padic.whole
