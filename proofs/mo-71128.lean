import OMAStatements.S_mo_71128

namespace OMA.S_mo_71128

lemma run_append {S Op : Type} (step : S → Op → S) (s : S) (a b : List Op) :
    run step s (a ++ b) = run step (run step s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons o a ih => simp [run, ih]
lemma time_append {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ)
    (s : S) (a b : List Op) :
    totalTime step time s (a ++ b) = totalTime step time s a + totalTime step time (run step s a) b := by
  induction a generalizing s with
  | nil => simp [run, totalTime]
  | cons o a ih => simp [run, totalTime, ih, add_assoc]
lemma bound_append {S Op : Type} (step : S → Op → S) (size : S → ℕ) (f : Op → ℕ → ℝ)
    (s : S) (a b : List Op) :
    totalBound step size f s (a ++ b) = totalBound step size f s a + totalBound step size f (run step s a) b := by
  induction a generalizing s with
  | nil => simp [run, totalBound]
  | cons o a ih => simp [run, totalBound, ih, add_assoc]

end OMA.S_mo_71128

open OMA.S_mo_71128

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S Op s₀ step time size f C D h
  let excess : S → List Op → ℝ := fun s ops => totalTime step time s ops - C * totalBound step size f s ops
  let costs : S → Set ℝ := fun s => Set.range (excess s)
  have bounded (ops : List Op) : BddAbove (costs (run step s₀ ops)) := by
    refine ⟨D - excess s₀ ops, ?_⟩
    rintro z ⟨ys, rfl⟩
    have hh := h (ops ++ ys)
    rw [time_append, bound_append] at hh
    dsimp [excess]
    linarith
  have sup_nonneg (ops : List Op) : 0 ≤ sSup (costs (run step s₀ ops)) := by
    have hmem : (0 : ℝ) ∈ costs (run step s₀ ops) := by
      refine ⟨[], ?_⟩
      simp [excess, totalTime, totalBound]
    exact le_csSup (bounded ops) hmem
  refine ⟨fun s => max 0 (sSup (costs s)), fun s => le_max_left _ _, ?_, ?_⟩
  · have hd : 0 ≤ D := by simpa [totalTime, totalBound] using h []
    apply max_le hd
    apply csSup_le (Set.range_nonempty _) 
    rintro z ⟨ys, rfl⟩
    have hh := h ys
    dsimp [excess]
    linarith
  · intro ops o
    have hs : run step s₀ (ops ++ [o]) = step (run step s₀ ops) o := by simp [run_append, run]
    have hsu : 0 ≤ sSup (costs (step (run step s₀ ops) o)) := by rw [← hs]; exact sup_nonneg _
    dsimp only
    rw [max_eq_right (sup_nonneg ops), max_eq_right hsu]
    have hle : time (run step s₀ ops) o - C * f o (size (run step s₀ ops)) +
        sSup (costs (step (run step s₀ ops) o)) ≤ sSup (costs (run step s₀ ops)) := by
      have hbound := bounded ops
      have hsupper : sSup (costs (step (run step s₀ ops) o)) ≤
          sSup (costs (run step s₀ ops)) - (time (run step s₀ ops) o - C * f o (size (run step s₀ ops))) := by
        apply csSup_le (Set.range_nonempty _)
        rintro z ⟨ys, rfl⟩
        have hm : excess (run step s₀ ops) (o :: ys) ∈ costs (run step s₀ ops) := ⟨o :: ys, rfl⟩
        have hh := le_csSup hbound hm
        dsimp [excess, totalTime, totalBound] at hh ⊢
        linarith
      linarith
    linarith

