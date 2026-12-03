import OMAStatements.S_arxiv_2302_13040

open OMA.S_arxiv_2302_13040 Set

private theorem zero_component {u : Component} (hu : ContDiff ℝ ⊤ u)
    (hc : HasCompactSupport u) : u = 0 := by
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hc.ne_univ
  exact hu.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const
    (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem empty_rayleigh (m a b : ℝ) : eigenvalueSq m a b = 0 := by
  unfold eigenvalueSq
  suffices {r | ∃ u v : Component, Core a b u v ∧ 0 < massNormSq a b u v ∧
      r = diracNormSq m a b u v / massNormSq a b u v} = ∅ by simp [this]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro r ⟨u,v,h,hpos,_⟩
  rw [zero_component h.1 h.2.2.1,zero_component h.2.1 h.2.2.2.1] at hpos
  simpa [massNormSq] using hpos

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13040.main := by
  intro m a b k _ _ _ _
  simp [empty_rayleigh]
