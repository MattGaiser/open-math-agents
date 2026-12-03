import OMAStatements.S_mo_216166
open Polynomial

namespace D8Witt
lemma brackets :
    let bracket := fun p q : Polynomial ℂ => p * q.derivative - q * p.derivative
    bracket 1 X = 1 ∧ bracket X (X ^ 2) = X ^ 2 ∧ bracket 1 (X ^ 2) = 2 * X := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.derivative_pow, Polynomial.C_ofNat] <;> ring
end D8Witt

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  exact D8Witt.brackets
