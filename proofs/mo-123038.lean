import OMAStatements.S_mo_123038

namespace D8Sphere
lemma identity {F : Type*} [Field F] (x y : F) (h : 1 - x ^ 2 - y ^ 2 ≠ 0) :
    (((1-y^2)*(1-x^2)-(x*y)^2) / (1-x^2-y^2)^3) /
      (1+(x^2+y^2)/(1-x^2-y^2))^2 = 1 := by
  have hn : (1-y^2)*(1-x^2)-(x*y)^2 = 1-x^2-y^2 := by ring
  have hd : 1+(x^2+y^2)/(1-x^2-y^2) = (1-x^2-y^2)⁻¹ := by
    field_simp [h] <;> ring
  rw [hn, hd]
  field_simp [h] <;> ring

lemma disk_identity (x y : ℝ) (h : x ^ 2 + y ^ 2 < 1) :
    (((1-y^2)*(1-x^2)-(x*y)^2) / (1-x^2-y^2)^3) /
      (1+(x^2+y^2)/(1-x^2-y^2))^2 = 1 := by
  apply identity
  have hp : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  exact ne_of_gt hp
end D8Sphere

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  exact D8Sphere.disk_identity x y h
