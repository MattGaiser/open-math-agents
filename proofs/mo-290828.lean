import OMAStatements.S_mo_290828

open OMA.S_mo_290828
open scoped Pointwise

namespace D7Spectrum

lemma scaling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c) :
    largestEigenvalue (c • A) = c * largestEigenvalue A := by
  have hspec : spectrum ℝ (c • A) = c • spectrum ℝ A :=
    spectrum.unit_smul_eq_smul A (Units.mk0 c hc.ne')
  change sSup (spectrum ℝ (c • A)) = c * sSup (spectrum ℝ A)
  rw [hspec, Real.sSup_smul_of_nonneg hc.le]
  rfl

theorem whole : type_of% @OMA.S_mo_290828.main := by
  intro n p hn μ hμ hBern
  apply congrArg (fun f : (Upper n → Bool) → ℝ => μ.map f)
  funext s
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [scaling _ _ (inv_pos.mpr hsqrt)]
  simp only [div_eq_mul_inv, mul_comm]

end D7Spectrum

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := D7Spectrum.whole
