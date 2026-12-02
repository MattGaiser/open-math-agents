import OMAStatements.S_mo_405950

open OMA.S_mo_405950

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    exact Polynomial.exists_eval_eq_iff _ _
  · rintro ⟨f, hf⟩
    have h0 := hf 0
    have h1 := hf 1
    simp at h0 h1
    have hc : (1 : ℚ_[2]) = 2 := h0.symm.trans h1
    norm_num at hc
  · intro N hN
    rintro ⟨P, hP⟩
    let i0 : Fin (N + 1) := ⟨0, by omega⟩
    let i1 : Fin (N + 1) := ⟨1, by omega⟩
    have h0 := hP i0
    have h1 := hP i1
    simp [i0, i1] at h0 h1
    have hc : (1 : ℚ_[2]) = 2 := h0.symm.trans h1
    norm_num at hc

