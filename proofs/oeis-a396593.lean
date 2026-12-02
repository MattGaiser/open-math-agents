import OMAStatements.S_oeis_a396593
import Mathlib

open OMA.S_oeis_a396593

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro h
  constructor
  · intro k hk
    have h1 := h k hk
    have h2 := h (k + 1) (by omega)
    change (diff k 0 - diff k 1) + (diff k 1 - diff k 0) = 1 at h2
    omega
  · intro k n hn hn1
    rcases hn with hn | hn <;> rcases hn1 with hn1 | hn1 <;>
      simp [diff, hn, hn1]
