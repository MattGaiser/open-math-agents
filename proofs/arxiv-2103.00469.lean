import OMAStatements.S_arxiv_2103_00469

/-!
The complete metric-mixture identity, unique mean and variance scaling.
Canonical statement: @unbowedgod, PR#141460.
Source: Do Tran, Benjamin Eltzner and Stephan Huckemann, Smeariness Begets
Finite Sample Smeariness, Geometric Science of Information, GSI2021,
LNCS12829,29-36, DOIhttps://doi.org/10.1007/978-3-030-80209-7_4
(refereed conference proceedings); https://arxiv.org/abs/2103.00469 .

The proof here is authored directly from basic integral linearity and a
strict inequality, with no external same-target code or other agent
mathematical note. It proves every clause of this formal metric-mixture
root, not a general smeariness or statistical limit conjecture.
-/
open OMA.S_arxiv_2103_00469 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _
  intro μ _ m κ hk hk1 hi huniq
  have hf (p : M) : frechet (mixAt μ m κ) p =
      κ*dist p m^2+(1-κ)*frechet μ p := by
    have hd : Integrable (fun x : M => dist x p^2) (Measure.dirac m) :=
      integrable_dirac (by simp)
    dsimp only [frechet,mixAt]
    rw [integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top)
      ((hi p).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hk.le,
      ENNReal.toReal_ofReal (sub_pos.mpr hk1).le,smul_eq_mul]
    rw [dist_comm m p]
  have hv : frechet (mixAt μ m κ) m=(1-κ)*frechet μ m := by
    simpa using hf m
  refine ⟨hf,?_,hv⟩
  intro p hpm
  rw [hv,hf p]
  have hh := mul_lt_mul_of_pos_left (huniq p hpm) (sub_pos.mpr hk1)
  have hn := mul_nonneg hk.le (sq_nonneg (dist p m))
  linarith
