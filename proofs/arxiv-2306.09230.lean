import OMAStatements.S_arxiv_2306_09230
namespace D8Deligne
open OMA.S_arxiv_2306_09230
open Finset
lemma zero_factor (l : ℚ) (k i : ℕ) (hi : i ∈ Finset.Icc 1 k)
    (hz : (((i : ℚ) - 1) * l - 4) * (((i : ℚ) - 2) * l - 5) *
      (((i : ℚ) - 2) * l - 6) = 0) : dimY l k = 0 := by
  unfold dimY
  have hp : (∏ j ∈ Finset.Icc 1 k,
      (((j : ℚ)-1)*l-4) * (((j : ℚ)-2)*l-5) * (((j : ℚ)-2)*l-6) /
        (((j : ℚ)*l-1)*(((j : ℚ)-1)*l-2))) = 0 :=
    Finset.prod_eq_zero hi (by rw [hz,zero_div])
  rw [hp,mul_zero]
lemma vanishes (k : ℕ) (hk : 7 ≤ k) :
    dimYstar 9 k=0 ∧ dimYstar 12 k=0 ∧ dimYstar 18 k=0 ∧ dimYstar 24 k=0 ∧ dimYstar 30 k=0 := by
  constructor
  · apply zero_factor (i := 5)
    · simp only [Finset.mem_Icc]; omega
    · norm_num
  constructor
  · apply zero_factor (i := 6)
    · simp only [Finset.mem_Icc]; omega
    · norm_num
  constructor
  · apply zero_factor (i := 4)
    · simp only [Finset.mem_Icc]; omega
    · norm_num
  constructor
  · apply zero_factor (i := 6)
    · simp only [Finset.mem_Icc]; omega
    · norm_num
  · apply zero_factor (i := 7)
    · simp only [Finset.mem_Icc]; omega
    · norm_num
lemma whole :
    (dimYstar 9 5 = 0 ∧ dimYstar 12 5 = 1 ∧ dimYstar 18 5 = 0 ∧ dimYstar 24 5 = -57 ∧
      dimYstar 30 5 = -248) ∧
    (dimYstar 9 6 = 0 ∧ dimYstar 12 6 = 0 ∧ dimYstar 18 6 = 0 ∧ dimYstar 24 6 = 0 ∧
      dimYstar 30 6 = -1) ∧
    (∀ k : ℕ, 7 ≤ k →
      dimYstar 9 k = 0 ∧ dimYstar 12 k = 0 ∧ dimYstar 18 k = 0 ∧ dimYstar 24 k = 0 ∧
        dimYstar 30 k = 0) ∧
    dimYstar 4 3 = 7 ∧ dimYstar 9 4 = 26 := by
  refine ⟨?_,?_,vanishes,?_,?_⟩ <;>
    norm_num [dimYstar,dimY,Finset.prod_Icc_succ_top]
end D8Deligne

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := D8Deligne.whole
