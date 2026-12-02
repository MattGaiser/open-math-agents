import OMAStatements.S_arxiv_2101_08619

namespace D8SignedMatching
open OMA.S_arxiv_2101_08619
lemma whole : ∀ (V : Type) (G : SimpleGraph V) (negative : V → V → Bool) (k : ℕ),
    (∃ side : V → Bool,∀ u v,G.Adj u v → side u ≠ side v) →
    (MapsToMatching G negative k true ↔ MapsToMatching G negative k false) := by
  intro V G negative k hside
  obtain ⟨side,hs⟩ := hside
  constructor
  · rintro ⟨f,flip,h⟩
    refine ⟨f,flip,?_⟩
    intro u v huv
    refine ⟨?_,(h u v huv).2⟩
    have hc : (f u).1 ≠ (f v).1 := (h u v huv).1
    exact fun he => hc (congrArg Prod.fst he)
  · rintro ⟨f,flip,h⟩
    refine ⟨(fun v => (side v,(f v).2)),flip,?_⟩
    intro u v huv
    exact ⟨hs u v huv,(h u v huv).2⟩
end D8SignedMatching
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := D8SignedMatching.whole
