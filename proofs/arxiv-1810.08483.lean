import OMAStatements.S_arxiv_1810_08483

open MeasureTheory Set
open OMA.S_arxiv_1810_08483

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08483.main := by
  intro m hm s _ _ f _ u _ _ _ _ φ hφ hc
  have hm' : 0 < m := by omega
  let _ : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm'⟩⟩
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hc.ne_univ
  have hz : φ = 0 := hφ.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const
    (notMem_tsupport_iff_eventuallyEq.mp hx)
  simp [hz, energy]
