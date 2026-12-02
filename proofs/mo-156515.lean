import OMAStatements.S_mo_156515

namespace D8TriangleFlow
open OMA.S_mo_156515

lemma endpoint_zero (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 6*a ≤ 5*b) :
    IsLeast (Set.range (fun t => a*edgeCost (1-t)+b*edgeCost t)) ((11/10 : ℝ)*a) := by
  refine ⟨⟨0,by norm_num [edgeCost] <;> ring⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  have hleft : 0 ≤ a*(|1-t|-(1-t)) :=
    mul_nonneg ha (sub_nonneg.mpr (le_abs_self _))
  have hright : (6/5*a)*t ≤ b*|t| := by
    calc
      (6/5*a)*t ≤ (6/5*a)*|t| := mul_le_mul_of_nonneg_left (le_abs_self t) (by positivity)
      _ ≤ b*|t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
  have hquad : 0 ≤ (a+b)*t^2 := mul_nonneg (add_nonneg ha hb) (sq_nonneg t)
  dsimp only [edgeCost]
  nlinarith

lemma endpoint_one (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 6*b ≤ 5*a) :
    IsLeast (Set.range (fun t => a*edgeCost (1-t)+b*edgeCost t)) ((11/10 : ℝ)*b) := by
  have h0 := endpoint_zero b a hb ha hab
  refine ⟨⟨1,by norm_num [edgeCost] <;> ring⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  have hlow : (11/10 : ℝ)*b ≤ b*edgeCost (1-(1-t))+a*edgeCost (1-t) :=
    h0.2 ⟨1-t,rfl⟩
  have ht : (1 : ℝ)-(1-t)=t := by ring
  simpa only [ht,add_comm] using hlow

lemma same_data (a : ℝ) (ha : 12 ≤ 5*a) :
    CostData a 1 1 (11/5) (11/10) (11/10) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ a+1 := by linarith
  have hbound : 6 ≤ 5*(a+1) := by linarith
  refine ⟨?_,?_,?_⟩
  · convert endpoint_one a 2 ha0 (by norm_num) (by linarith) using 1 <;> norm_num
  · convert endpoint_zero 1 (a+1) (by norm_num) hb0 (by simpa using hbound) using 1 <;> norm_num
  · convert endpoint_one (a+1) 1 hb0 (by norm_num) (by simpa using hbound) using 1 <;> norm_num

lemma refutation : ¬ (∀ (a b c a' b' c' : ℝ),
    0 < a → 0 < b → 0 < c → 0 < a' → 0 < b' → 0 < c' →
    (∃ u v z,CostData a b c u v z ∧ CostData a' b' c' u v z) →
      (a,b,c)=(a',b',c')) := by
  intro h
  have he := h 3 1 1 4 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨11/5,11/10,11/10,same_data 3 (by norm_num),same_data 4 (by norm_num)⟩
  norm_num at he

end D8TriangleFlow

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := D8TriangleFlow.refutation
