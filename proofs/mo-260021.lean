import OMAStatements.S_mo_260021

open MeasureTheory
namespace D7CompleteSquare

lemma whole : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have he (x : ℝ) : Real.exp (-g*x^2+2*a*x) =
      Real.exp (a^2/g)*Real.exp (-g*(x-a/g)^2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hg.ne']
    ring
  calc
    _ = ∫ x in -r..r, Real.exp (a^2/g)*Real.exp (-g*(x-a/g)^2) :=
      intervalIntegral.integral_congr (fun x hx => he x)
    _ = _ := intervalIntegral.integral_const_mul _ _

end D7CompleteSquare

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := D7CompleteSquare.whole
