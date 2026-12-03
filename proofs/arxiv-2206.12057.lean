import OMAStatements.S_arxiv_2206_12057
namespace D8ADO
noncomputable def radical : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

noncomputable def root : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

noncomputable def adoMatrix (t s : ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  !![t ^ 2, 0, 0, 0, 0, 0, 0, 0, 0;
     0, t ^ 2 - 1, 0, t, 0, 0, 0, 0, 0;
     0, 0, (t ^ 2 - 1) * (2 * t ^ 2 - s + 1) / (2 * t ^ 2), 0, t - 1 / t, 0, 1, 0, 0;
     0, t, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1 / t + (1 + s) * t / 2, 0, (-1 + s) / 2, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -(2 * t ^ 2 - s + 1) / (2 * t ^ 2), 0, -(1 + s) / (2 * t), 0;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, -(1 + s) / (2 * t), 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, (-1 + s) / (2 * t ^ 2)]


lemma radical_sq : radical ^ 2 = (-3 : ℂ) := by
  unfold radical
  rw [mul_pow, Complex.I_sq]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [h]
  norm_num

lemma root_sq : root ^ 2 = (-1 + radical) / 2 := by
  unfold root radical
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [h]
  ring

noncomputable def squareRaw (t s : ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  let a := (t ^ 2 - 1) * (2 * t ^ 2 - s + 1) / (2 * t ^ 2)
  let b := t - 1 / t
  let c := 1 / t + (1 + s) * t / 2
  let d := (-1 + s) / 2
  let e := -(2 * t ^ 2 - s + 1) / (2 * t ^ 2)
  let f := -(1 + s) / (2 * t)
  let g := (-1 + s) / (2 * t ^ 2)
  !![t ^ 4, 0, 0, 0, 0, 0, 0, 0, 0;
     0, (t^2-1)^2+t^2, 0, (t^2-1)*t, 0, 0, 0, 0, 0;
     0, 0, a*a+b*c+1, 0, b*(a+d), 0, a, 0, 0;
     0, (t^2-1)*t, 0, t^2, 0, 0, 0, 0, 0;
     0, 0, c*(a+d), 0, c*b+d*d, 0, c, 0, 0;
     0, 0, 0, 0, 0, e*e+f*f, 0, e*f, 0;
     0, 0, a, 0, b, 0, 1, 0, 0;
     0, 0, 0, 0, 0, e*f, 0, f*f, 0;
     0, 0, 0, 0, 0, 0, 0, 0, g*g]

set_option maxHeartbeats 1000000 in
lemma square_raw (t s : ℂ) : adoMatrix t s ^ 2 = squareRaw t s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [squareRaw, adoMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 2000000 in
lemma cubic_generic (t s : ℂ) (ht : t ≠ 0) (hs : s ^ 2 = -3) :
    let q := (-1+s)/2
    let R := adoMatrix t s
    R ^ 3 = -q • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (q / t ^ 2 - 1 + t ^ 2) • R ^ 2 +
      (q / t ^ 2 - q + t ^ 2) • R := by
  dsimp only
  have hs3 : s ^ 3 = -(3*s) := by
    rw [pow_succ, hs]
    ring
  rw [pow_succ, square_raw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [squareRaw, adoMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> simp only [hs,hs3] <;> ring

lemma whole (t : ℂ) (ht : t ≠ 0) :
    let R := adoMatrix t radical
    R ^ 3 = -(root ^ 2) • (1 : Matrix (Fin 9) (Fin 9) ℂ) +
      (root ^ 2 / t ^ 2 - 1 + t ^ 2) • R ^ 2 +
      (root ^ 2 / t ^ 2 - root ^ 2 + t ^ 2) • R := by
  rw [root_sq]
  exact cubic_generic t radical ht radical_sq
end D8ADO

/-- Independent verification of the published ADO-3 cubic matrix identity. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_12057.main := by
  intro t ht
  exact D8ADO.whole t ht
