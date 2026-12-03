import OMAStatements.S_mo_202621
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic

namespace D8Syzygy
open MvPolynomial OMA.S_mo_202621

lemma prime_y : Prime y := X_prime
lemma y_not_x : ¬ y ∣ x := by
  simp [x, y, X_dvd_X]
lemma y_not_x_sq : ¬ y ∣ x^2 := by
  intro h
  exact y_not_x (prime_y.dvd_of_dvd_pow h)

lemma classify (a : R) (n : ℕ) (ha : ¬ y ∣ a) (p q : R) :
    p*a + q*y^n = 0 ↔ ∃ r : R, p = r*y^n ∧ q = -(r*a) := by
  constructor
  · intro h
    have hd : y^n ∣ p*a := ⟨-q, by linear_combination h⟩
    obtain ⟨r, rfl⟩ := prime_y.pow_dvd_of_dvd_mul_right n ha hd
    refine ⟨r, by ring, ?_⟩
    have hz : (q + r*a)*y^n = 0 := by linear_combination h
    have hz' := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero n prime_y.ne_zero)
    linear_combination hz'
  · rintro ⟨r, rfl, rfl⟩
    ring

lemma first (p q : R) :
    p*x^2 + q*(x*y) = 0 ↔ ∃ r : R, p = r*y ∧ q = -(r*x) := by
  have hx : x ≠ 0 := X_ne_zero (0 : Fin 2)
  have hc : p*x^2 + q*(x*y) = (p*x+q*y)*x := by ring
  rw [hc, mul_eq_zero, or_iff_left hx]
  simpa using classify x 1 y_not_x p q

lemma second (p q : R) :
    p*x^2 + q*y^2 = 0 ↔ ∃ r : R, p = r*y^2 ∧ q = -(r*x^2) :=
  classify (x^2) 2 y_not_x_sq p q

lemma whole :
    (∀ p q : R, p*x^2 + q*(x*y) = 0 ↔ ∃ r : R, p = r*y ∧ q = -(r*x)) ∧
    (∀ p q : R, p*x^2 + q*y^2 = 0 ↔ ∃ r : R, p = r*y^2 ∧ q = -(r*x^2)) ∧
    (∃ p q : R, p ≠ 0 ∧ p.totalDegree = 1 ∧ q.totalDegree = 1 ∧
      p*x^2 + q*(x*y) = 0) ∧
    (∀ p q : R, p ≠ 0 → p*x^2 + q*y^2 = 0 → 2 ≤ p.totalDegree) := by
  refine ⟨first, second, ?_, ?_⟩
  · refine ⟨y, -x, prime_y.ne_zero, ?_, ?_, by ring⟩
    · exact totalDegree_X _
    · simp [x, totalDegree_neg]
  · intro p q hp h
    obtain ⟨r, hr, _⟩ := (second p q).mp h
    have hd : y^2 ∣ p := ⟨r, by rw [hr]; ring⟩
    have hh := totalDegree_le_of_dvd_of_isDomain hd hp
    simpa [y, totalDegree_X_pow] using hh
end D8Syzygy


theorem OMA.solution : type_of% @OMA.S_mo_202621.main := by
  exact D8Syzygy.whole
