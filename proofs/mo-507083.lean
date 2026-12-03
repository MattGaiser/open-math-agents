import OMAStatements.S_mo_507083
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open scoped BigOperators

namespace D8Quartic
open MvPolynomial

noncomputable def L : Fin 4 → MvPolynomial (Fin 3) ℝ :=
  ![3 * X 0, 3 * X 1, 2 * (X 0 + X 1), 2 * (X 0 - X 1)]

noncomputable def F : MvPolynomial (Fin 3) ℝ :=
  (∏ j, (L j - X 2)) + ∏ j, (L j + X 2)

lemma at_zero (a b : ℝ) :
    eval ![a, b, 0] F = 2 * ∏ j, eval ![a, b, 0] (L j) := by
  simp [F]
  ring

lemma boundaries (z : Fin 3 → ℝ) (i : Fin 4) :
    (eval z (L i + X 2) = 0 → eval z F = ∏ j, eval z (L j - X 2)) ∧
    (eval z (L i - X 2) = 0 → eval z F = ∏ j, eval z (L j + X 2)) := by
  constructor
  · intro h
    have hp : (∏ j : Fin 4, eval z (L j + X 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [F, map_add, map_prod, map_prod, hp, add_zero]
  · intro h
    have hp : (∏ j : Fin 4, eval z (L j - X 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [F, map_add, map_prod, map_prod, hp, zero_add]

lemma line (a : ℝ) : eval ![a, 0, 1] F = 32 * a ^ 2 + 2 := by
  simp [F, L, Fin.prod_univ_succ]
  ring

lemma nonfactor : ¬ ∃ (c : ℝ) (a b d : Fin 4 → ℝ),
    F = C c * ∏ i, (C (a i) * X 0 + C (b i) * X 1 + C (d i) * X 2) := by
  rintro ⟨c, a, b, d, h⟩
  have hline (u : ℝ) : 32 * u ^ 2 + 2 = c * ∏ i : Fin 4, (a i * u + d i) := by
    rw [← line, h]
    simp
  have ha : ∀ i, a i = 0 := by
    intro i
    by_contra hai
    have hz : a i * (-(d i) / a i) + d i = 0 := by field_simp; ring
    have hp : (∏ j : Fin 4, (a j * (-(d i) / a i) + d j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have heq := hline (-(d i) / a i)
    rw [hp, mul_zero] at heq
    nlinarith [sq_nonneg (-(d i) / a i)]
  have h0 := hline 0
  have h1 := hline 1
  simp only [ha, zero_mul, zero_add] at h0 h1
  nlinarith

lemma whole :
    let x : MvPolynomial (Fin 3) ℝ := X 0
    let y : MvPolynomial (Fin 3) ℝ := X 1
    let t : MvPolynomial (Fin 3) ℝ := X 2
    let LL : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![3 * x, 3 * y, 2 * (x + y), 2 * (x - y)]
    ∃ FF : MvPolynomial (Fin 3) ℝ,
      (∀ a b : ℝ, eval ![a, b, 0] FF = 2 * ∏ j, eval ![a, b, 0] (LL j)) ∧
      (∀ z : Fin 3 → ℝ, ∀ i,
        (eval z (LL i + t) = 0 → eval z FF = ∏ j, eval z (LL j - t)) ∧
        (eval z (LL i - t) = 0 → eval z FF = ∏ j, eval z (LL j + t))) ∧
      ¬ ∃ (c : ℝ) (a b d : Fin 4 → ℝ),
        FF = C c * ∏ i, (C (a i) * x + C (b i) * y + C (d i) * t) := by
  exact ⟨F, at_zero, boundaries, nonfactor⟩

end D8Quartic


theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  exact D8Quartic.whole
