import OMAStatements.S_mo_381946
import Mathlib.RingTheory.Polynomial.Basic

theorem OMA.solution : type_of% @OMA.S_mo_381946.main := by
  intro n I
  exact I.fg_of_isNoetherianRing
