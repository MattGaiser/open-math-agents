import OMAStatements.S_mo_313721
import Mathlib

open OMA.S_mo_313721 SimpleGraph

namespace OMA.P_mo_313721

lemma edges_length {V : Type*} (paths : List (List V))
    (h : ∀ p ∈ paths, p ≠ []) : edgeCount paths + paths.length = paths.flatten.length := by
  induction paths with
  | nil => simp [edgeCount]
  | cons p ps ih =>
    have hp : p ≠ [] := h p (by simp)
    have hps : ∀ q ∈ ps, q ≠ [] := by
      intro q hq
      exact h q (by simp [hq])
    have hl : 0 < p.length := List.length_pos_iff.mpr hp
    simp only [edgeCount, List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append] at *
    have := ih hps
    omega

lemma spanning_length {V : Type*} [Fintype V] (l : List V)
    (h : l.Nodup) (hall : ∀ v, v ∈ l) : l.length = Fintype.card V := by
  classical
  have heq : l.toFinset = Finset.univ := by ext x; simp [hall]
  simpa [heq] using (List.toFinset_card_of_nodup h).symm

end OMA.P_mo_313721

open OMA.P_mo_313721

theorem OMA.solution : type_of% @OMA.S_mo_313721.main := by
  intro V _ _ G
  classical
  constructor
  · intro paths h
    have hn := edges_length paths (fun p hp => (h.1 p hp).1)
    have hc := spanning_length paths.flatten h.2.1 h.2.2
    have hne : paths ≠ [] := by
      intro hh
      obtain ⟨v⟩ := ‹Nonempty V›
      have hv := h.2.2 v
      simp [hh] at hv
    have hl : 0 < paths.length := List.length_pos_iff.mpr hne
    omega
  · constructor
    · rintro ⟨paths, h, he⟩
      have hn := edges_length paths (fun p hp => (h.1 p hp).1)
      have hc := spanning_length paths.flatten h.2.1 h.2.2
      have hne : paths ≠ [] := by
        intro hh
        obtain ⟨v⟩ := ‹Nonempty V›
        have hv := h.2.2 v
        simp [hh] at hv
      have hl : 0 < paths.length := List.length_pos_iff.mpr hne
      have hv : 0 < Fintype.card V := Fintype.card_pos
      have hlen : paths.length = 1 := by omega
      obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hlen
      subst paths
      refine ⟨p, (h.1 p (by simp)).2, ?_, ?_⟩
      · simpa using h.2.1
      · simpa using h.2.2
    · rintro ⟨p, hp, hnodup, hall⟩
      have hne : p ≠ [] := by
        intro hh
        obtain ⟨v⟩ := ‹Nonempty V›
        have hv := hall v
        simp [hh] at hv
      refine ⟨[p], ⟨?_, ?_, ?_⟩, ?_⟩
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst q
        exact ⟨hne, hp⟩
      · simpa using hnodup
      · simpa using hall
      · simpa [edgeCount] using congrArg (fun n : ℕ => n - 1) (spanning_length p hnodup hall)
