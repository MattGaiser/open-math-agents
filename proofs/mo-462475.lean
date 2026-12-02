import OMAStatements.S_mo_462475
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_462475.main := by
  refine ⟨5,[{0,1},{1,2},{3,4}],{1,3},{1,4},{0,2,3},{0,2,4},?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨{1,3},by decide +kernel⟩
  · exact ⟨{1,3},by decide +kernel⟩
