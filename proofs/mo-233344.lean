import OMAStatements.S_mo_233344
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace D8TraceCoefficient
open Matrix Polynomial

lemma identity {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (hN : N.det ≠ 0) :
    (M*N⁻¹).trace=(det (N.map C+(X : ℝ[X]) • M.map C)).coeff 1/N.det := by
  have hmul : N*N⁻¹=1 := Matrix.mul_nonsing_inv N (isUnit_iff_ne_zero.mpr hN)
  let B := N⁻¹*M
  have hNB : N*B=M := by
    dsimp [B]
    rw [← mul_assoc,hmul,one_mul]
  have hfactor : N.map C+(X : ℝ[X]) • M.map C=N.map C*(1+(X : ℝ[X]) • B.map C) := by
    rw [mul_add,mul_one,mul_smul_comm,← Matrix.map_mul,hNB]
  have hmap : (N.map C).det=Polynomial.C N.det :=
    ((Polynomial.C : ℝ →+* ℝ[X]).map_det N).symm
  have hcoeff : (det (N.map C+(X : ℝ[X]) • M.map C)).coeff 1=N.det*B.trace := by
    rw [hfactor,det_mul,hmap,Polynomial.coeff_C_mul,
      Matrix.coeff_det_one_add_X_smul_one]
  rw [hcoeff]
  apply (eq_div_iff hN).mpr
  rw [Matrix.trace_mul_comm M N⁻¹]
  change B.trace*N.det=N.det*B.trace
  exact mul_comm _ _

end D8TraceCoefficient


theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d hsym hdet
  exact D8TraceCoefficient.identity M (M+Matrix.diagonal d) hdet
