import OMAStatements.S_mo_447455

open OMA.S_mo_447455

private lemma alpha_poly (x : ℚ) (h : x + 1 ≠ 0) : alpha x = x ^ 2 - x + 1 := by
  unfold alpha
  apply (div_eq_iff h).2
  ring

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := by
  intro n
  have h0 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h1 : ((n : ℚ) + 1) + 1 ≠ 0 := by positivity
  have h2 : ((n : ℚ) + 2) + 1 ≠ 0 := by positivity
  rw [alpha_poly _ h0, alpha_poly _ h1, alpha_poly _ h2]
  dsimp [beta, gamma]
  constructor
  · ring
  constructor <;> ring
