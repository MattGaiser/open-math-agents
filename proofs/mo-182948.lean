import OMAStatements.S_mo_182948
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  classical
  intro n f ht hf
  obtain ⟨i,hi,hti⟩ := ht
  obtain ⟨j,hj,hfj⟩ := hf
  by_contra hn
  have he : ∀ k < n, f k=f (k+1) := by simpa using hn
  have hc : ∀ k ≤ n, f k=f 0 := by
    intro k
    induction k with
    | zero => intro hk;rfl
    | succ k ih =>
      intro hk
      exact (he k (by omega)).symm.trans (ih (by omega))
  have hbad : (true : Bool)=false := by
    calc
      true=f i := hti.symm
      _=f 0 := hc i hi
      _=f j := (hc j hj).symm
      _=false := hfj
  cases hbad
