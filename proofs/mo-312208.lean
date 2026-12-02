import OMAStatements.S_mo_312208

namespace D8QuarticResolvent
open Polynomial OMA.S_mo_312208

lemma discr_three (x y z : ℂ) :
    ((X-C x)*(X-C y)*(X-C z)).discr=((x-y)*(x-z)*(y-z))^2 := by
  rw [Cubic.prod_X_sub_C_eq]
  rw [Polynomial.discr_of_degree_eq_three (Cubic.degree_of_a_ne_zero' (by norm_num : (1:ℂ)≠0))]
  simp only [Cubic.coeff_eq_a,Cubic.coeff_eq_b,Cubic.coeff_eq_c,Cubic.coeff_eq_d]
  ring

lemma factor (a r₁ r₂ r₃ r₄ : ℂ) :
    res a (-a*(r₁+r₂+r₃+r₄))
      (a*(r₁*r₂+r₁*r₃+r₁*r₄+r₂*r₃+r₂*r₄+r₃*r₄))
      (-a*(r₁*r₂*r₃+r₁*r₂*r₄+r₁*r₃*r₄+r₂*r₃*r₄))
      (a*(r₁*r₂*r₃*r₄)) =
    (X-C (a*(r₁*r₂+r₃*r₄)))*(X-C (a*(r₁*r₃+r₂*r₄)))*(X-C (a*(r₁*r₄+r₂*r₃))) := by
  simp only [res,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
  ring

lemma whole : ∀ a r₁ r₂ r₃ r₄ : ℂ,
    (res a (-a*(r₁+r₂+r₃+r₄))
      (a*(r₁*r₂+r₁*r₃+r₁*r₄+r₂*r₃+r₂*r₄+r₃*r₄))
      (-a*(r₁*r₂*r₃+r₁*r₂*r₄+r₁*r₃*r₄+r₂*r₃*r₄))
      (a*(r₁*r₂*r₃*r₄))).discr =
      a^6*((r₁-r₂)*(r₁-r₃)*(r₁-r₄)*(r₂-r₃)*(r₂-r₄)*(r₃-r₄))^2 := by
  intro a r₁ r₂ r₃ r₄
  rw [factor,discr_three]
  ring

end D8QuarticResolvent

theorem OMA.solution : type_of% @OMA.S_mo_312208.main := D8QuarticResolvent.whole
