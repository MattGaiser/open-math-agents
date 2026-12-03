import OMAStatements.S_mo_66226
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

namespace D8F2
open OMA.S_mo_66226
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma whole : ∀ c : Fin 6 → ZMod 2, ∃ x : Fin 3 → ZMod 2,
    x ≠ 0 ∧ evalQuad c x = 0 := by decide
end D8F2

theorem OMA.solution : type_of% @OMA.S_mo_66226.main := by
  exact D8F2.whole
