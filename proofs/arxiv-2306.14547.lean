import OMAStatements.S_arxiv_2306_14547

open MeasureTheory OMA.S_arxiv_2306_14547
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14547.main := by
  intro d _ q r β hq hr _ _ _
  refine ⟨1, zero_lt_one, ?_⟩
  intro N f hf c
  have hz (j : Fin N) : f j = 0 :=
    (hf.1 j).1.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const
      (notMem_tsupport_iff_eventuallyEq.mp (hf.1 j).2.2)
  have hr' : 0 < r / 2 := by linarith
  have hq' : 0 < q := by linarith
  have hr'' : 0 < r := by linarith
  have ht : 0 < q / r := div_pos hq' hr''
  have he : 0 < 2 / q := div_pos (by norm_num) hq'
  simp [mixedNorm, wave, hz, Real.zero_rpow hr'.ne', ENNReal.zero_rpow_of_pos ht,
    ENNReal.zero_rpow_of_pos he]
