import OMAStatements.S_mo_168669
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

namespace D8Hyperbola
open OMA.S_mo_168669

noncomputable def curve (t : ℝ) : ℝ × ℝ := (Real.sqrt (1+t^2), t)
def reflect (p : ℝ × ℝ) : ℝ × ℝ := (-p.1,p.2)

lemma curve_cont : Continuous curve := by
  unfold curve
  fun_prop

lemma pos_image : pos = curve '' (Set.univ : Set ℝ) := by
  ext p
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨p.2, Set.mem_univ _, ?_⟩
    apply Prod.ext
    · change Real.sqrt (1+p.2^2) = p.1
      have hs := Real.sq_sqrt (show 0 ≤ 1+p.2^2 by positivity)
      have hn := Real.sqrt_nonneg (1+p.2^2)
      nlinarith
    · rfl
  · rintro ⟨t, _, rfl⟩
    change (Real.sqrt (1+t^2))^2-t^2=1 ∧ 0<Real.sqrt (1+t^2)
    exact ⟨by rw [Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_pos.mpr (by positivity)⟩

lemma connected_pos : IsConnected pos := by
  rw [pos_image]
  exact isConnected_univ.image curve curve_cont.continuousOn

lemma neg_image : neg = reflect '' pos := by
  ext p
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨(-p.1,p.2), ?_, ?_⟩
    · change (-p.1)^2-p.2^2=1 ∧ 0 < -p.1
      constructor <;> nlinarith
    · simp [reflect]
  · rintro ⟨q, ⟨h, hp⟩, rfl⟩
    change (-q.1)^2-q.2^2=1 ∧ -q.1 < 0
    constructor <;> nlinarith

lemma connected_neg : IsConnected neg := by
  rw [neg_image]
  exact connected_pos.image reflect (by unfold reflect; fun_prop)

lemma whole : IsConnected pos ∧ IsConnected neg ∧ Disjoint pos neg ∧
    pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1} := by
  refine ⟨connected_pos, connected_neg, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro p ⟨_, hp⟩ ⟨_, hn⟩
    linarith
  · ext p
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hx : p.1 ≠ 0 := by
        intro he
        change p.1^2-p.2^2=1 at h
        rw [he] at h
        nlinarith [sq_nonneg p.2]
      rcases lt_or_gt_of_ne hx with hn | hp
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨h, hp⟩
end D8Hyperbola

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  exact D8Hyperbola.whole
