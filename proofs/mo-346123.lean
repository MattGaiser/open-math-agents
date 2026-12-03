import OMAStatements.S_mo_346123

namespace SmithTwo
open Matrix

lemma construct (p x : ℤ) (hp : p ≠ 0) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ IsUnit V.det ∧
      U * !![p, 0; x, p] * V =
        Matrix.diagonal ![(Int.gcd x p : ℤ), p ^ 2 / (Int.gcd x p : ℤ)] := by
  let g : ℤ := Int.gcd x p
  have hg : g ≠ 0 := by
    intro h
    have hz : Int.gcd x p = 0 := by
      change (Int.gcd x p : ℤ) = 0 at h
      exact_mod_cast h
    exact hp (Int.gcd_eq_zero_iff.mp hz).2
  let a := Int.gcdB x p
  let b := Int.gcdA x p
  let u := p / g
  let v := x / g
  have hx : v * g = x := Int.ediv_mul_cancel (Int.gcd_dvd_left x p)
  have hy : u * g = p := Int.ediv_mul_cancel (Int.gcd_dvd_right x p)
  have hb : a * p + b * x = g := by
    dsimp [a, b, g]
    nlinarith [Int.gcd_eq_gcd_ab x p]
  have hab : a * u + b * v = 1 := by
    apply mul_right_cancel₀ hg
    calc
      (a * u + b * v) * g = a * (u * g) + b * (v * g) := by ring
      _ = a * p + b * x := by rw [hx, hy]
      _ = 1 * g := by simpa using hb
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; -v, u]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![1, -b * u; 0, 1]
  refine ⟨U, V, ?_, ?_, ?_⟩
  · have h : U.det = 1 := by simpa [U, Matrix.det_fin_two] using hab
    rw [h]
    exact isUnit_one
  · have h : V.det = 1 := by simp [V, Matrix.det_fin_two]
    rw [h]
    exact isUnit_one
  · have hmul : U * !![p, 0; x, p] = !![g, b * p; 0, u * p] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hb
      · rw [← hx, ← hy]
        ring
    have hdiv : p ^ 2 / g = u * p := by
      rw [pow_two, Int.mul_ediv_assoc _ (Int.gcd_dvd_right x p)]
      dsimp [u]
      ring
    rw [hmul, hdiv]
    change !![g, b * p; 0, u * p] * V = Matrix.diagonal ![g, u * p]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
    rw [← hy]
    ring
end SmithTwo
theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  exact SmithTwo.construct p x (by exact_mod_cast hp.ne_zero)

