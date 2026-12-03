import OMAStatements.S_mo_239319

open OMA.S_mo_239319
namespace D7GaussianMode

lemma first (x : ℝ) : HasDerivAt g (-x*g x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const 2).neg.exp
  convert! h using 1 <;> simp [g] <;> ring

lemma second (x : ℝ) : HasDerivAt (fun t => -t*g t) ((x^2-1)*g x) x := by
  have h := (hasDerivAt_id x).neg.mul (first x)
  convert! h using 1 <;> simp only [Pi.mul_apply,Pi.neg_apply,id_eq] <;> ring

lemma whole : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have h1 : deriv (fun t => F t y z) =
      fun u => (-u*g u)*g y*g z := by
    funext u
    exact ((first u).mul_const (g y) |>.mul_const (g z)).deriv
  have h2 : deriv (fun t => F x t z) =
      fun u => g x*(-u*g u)*g z := by
    funext u
    exact ((first u).const_mul (g x) |>.mul_const (g z)).deriv
  have h3 : deriv (fun t => F x y t) =
      fun u => (g x*g y)*(-u*g u) := by
    funext u
    exact ((first u).const_mul (g x*g y)).deriv
  rw [h1,h2,h3]
  rw [((second x).mul_const (g y) |>.mul_const (g z)).deriv,
      ((second y).const_mul (g x) |>.mul_const (g z)).deriv,
      ((second z).const_mul (g x*g y)).deriv]
  unfold F
  ring

end D7GaussianMode

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := D7GaussianMode.whole
