import OMAStatements.S_mo_133747
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic


namespace D8Sudoku
open OMA.S_mo_133747

noncomputable def key {n : ℕ} (region : Cell n → Fin n) : Fin 4 → Entry n → Cell n :=
  ![Prod.fst, fun e => (e.1.1, e.2), fun e => (e.1.2, e.2), fun e => (region e.1, e.2)]

noncomputable def mats {n : ℕ} (region : Cell n → Fin n) (allowed : Set (Entry n)) :
    Fin 4 → Matroid (Entry n) :=
  fun j => (Matroid.freeOn (Set.univ : Set (Cell n))).comapOn allowed (key region j)

lemma indep_iff {n : ℕ} (region : Cell n → Fin n) (allowed I : Set (Entry n)) (j : Fin 4) :
    (mats region allowed j).Indep I ↔ I ⊆ allowed ∧ Set.InjOn (key region j) I := by
  simp [mats, and_comm]

lemma whole : ∀ (n : ℕ), 0 < n → ∀ (region : Cell n → Fin n) (allowed : Set (Entry n)),
    ∃ M : Fin 4 → Matroid (Entry n),
      (∀ j, (M j).E = allowed) ∧
      ∀ I : Set (Entry n),
        (Set.SurjOn Prod.fst I Set.univ ∧ ∀ j, (M j).Indep I) ↔
        ∃ g : Cell n → Fin n, IsCompletion region allowed g ∧
          I = Set.range (fun c => (c, g c)) := by
  intro n hn region allowed
  classical
  refine ⟨mats region allowed, fun j => rfl, ?_⟩
  intro I
  constructor
  · rintro ⟨hsurj, hM⟩
    have h0 := (indep_iff region allowed I 0).mp (hM 0)
    have h1 := (indep_iff region allowed I 1).mp (hM 1)
    have h2 := (indep_iff region allowed I 2).mp (hM 2)
    have h3 := (indep_iff region allowed I 3).mp (hM 3)
    have hcell : Set.InjOn Prod.fst I := by simpa [key] using h0.2
    have hex (c : Cell n) : ∃ s : Fin n, (c, s) ∈ I := by
      obtain ⟨⟨c', s⟩, hs, hc⟩ := hsurj (Set.mem_univ c)
      change c' = c at hc
      subst c'
      exact ⟨s, hs⟩
    choose g hg using hex
    have hgraph : I = Set.range (fun c => (c, g c)) := by
      apply Set.Subset.antisymm
      · intro e he
        exact ⟨e.1, hcell (hg e.1) he rfl⟩
      · rintro e ⟨c, rfl⟩
        exact hg c
    have hrow : Function.Injective (fun c : Cell n => (c.1, g c)) := by
      intro c d heq
      exact congrArg Prod.fst (h1.2 (hg c) (hg d) (by simpa [key] using heq))
    have hcol : Function.Injective (fun c : Cell n => (c.2, g c)) := by
      intro c d heq
      exact congrArg Prod.fst (h2.2 (hg c) (hg d) (by simpa [key] using heq))
    have hreg : Function.Injective (fun c : Cell n => (region c, g c)) := by
      intro c d heq
      exact congrArg Prod.fst (h3.2 (hg c) (hg d) (by simpa [key] using heq))
    exact ⟨g, ⟨fun c => h0.1 (hg c), hrow, hcol, hreg⟩, hgraph⟩
  · rintro ⟨g, ⟨hallow, hrow, hcol, hreg⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      exact ⟨(c, g c), ⟨c, rfl⟩, rfl⟩
    · intro j
      apply (indep_iff region allowed _ j).mpr
      refine ⟨?_, ?_⟩
      · rintro e ⟨c, rfl⟩
        exact hallow c
      · fin_cases j
        · rintro e ⟨c, rfl⟩ f ⟨d, rfl⟩ heq
          have hcd : c = d := by simpa [key] using heq
          subst d; rfl
        · rintro e ⟨c, rfl⟩ f ⟨d, rfl⟩ heq
          have hcd : c = d := hrow (by simpa [key] using heq)
          subst d; rfl
        · rintro e ⟨c, rfl⟩ f ⟨d, rfl⟩ heq
          have hcd : c = d := hcol (by simpa [key] using heq)
          subst d; rfl
        · rintro e ⟨c, rfl⟩ f ⟨d, rfl⟩ heq
          have hcd : c = d := hreg (by simpa [key] using heq)
          subst d; rfl

end D8Sudoku


theorem OMA.solution : type_of% @OMA.S_mo_133747.main := by
  exact D8Sudoku.whole
