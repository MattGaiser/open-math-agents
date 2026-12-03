import OMAStatements.S_arxiv_2408_01461

/-!
Source: AliReza Olfati and Eliza Wajch, Characterizations of N-compactness
and realcompactness via ultrafilters in the absence of the axiom of
choice, arXiv2408.01461v1, Theorem6.1(i).
https://arxiv.org/html/2408.01461v1
Refereed: Mathematica Slovaca75(2)(2025),395–414,
https://doi.org/10.1515/ms-2025-0030 .
Uses: unchanged canonical statement by @marcusbuffett, PR #89411;
generic Mathlib countable subcovers, locally constant functions and
induced-topology facts. No external same-target Lean proof/development
or other agent mathematical idea/code used.

Own direct coordinate proof: clopen indicators make evaluation inducing.
A closure point outside its image gives a countable failure cover.
Its least failure index is continuous; matching that coordinate and the
corresponding failing coordinate contradicts the definition. T0 gives
injectivity. This proof uses Classical.choice and makes no no-choice
or ZF-independence claim; it proves the exact closed embedding root.
-/

namespace OMA.NCompact240801461
open Set Filter Topology TopologicalSpace

def evaluation (X : Type*) [TopologicalSpace X] : X → (C(X,ℕ) → ℕ) := fun x f => f x

lemma evaluation_continuous (X : Type*) [TopologicalSpace X] : Continuous (evaluation X) := by
  exact continuous_pi (fun f => f.continuous)

lemma evaluation_inducing (X : Type*) [TopologicalSpace X]
    (hb : IsTopologicalBasis {U : Set X | IsClopen U}) : IsInducing (evaluation X) := by
  classical
  have hle : TopologicalSpace.induced (evaluation X) inferInstance ≤ ‹TopologicalSpace X› := by
    calc
      TopologicalSpace.induced (evaluation X) inferInstance ≤
          TopologicalSpace.generateFrom {U : Set X | IsClopen U} := by
        apply le_generateFrom
        intro U hU
        let c : C(X,ℕ) := ⟨LocallyConstant.charFn ℕ hU,(LocallyConstant.charFn ℕ hU).continuous⟩
        let V : Set (C(X,ℕ) → ℕ) := {y | y c=1}
        have he : Continuous (fun y : C(X,ℕ) → ℕ => y c) := continuous_apply c
        have hV : IsOpen V := (isOpen_discrete ({1} : Set ℕ)).preimage he
        refine isOpen_induced_iff.mpr ⟨V,hV,?_⟩
        ext x
        change LocallyConstant.charFn ℕ hU x=1 ↔ x∈U
        exact LocallyConstant.charFn_eq_one ℕ x hU
      _ ≤ ‹TopologicalSpace X› := le_of_eq hb.eq_generateFrom.symm
    all_goals exact le_rfl
  exact ⟨le_antisymm (evaluation_continuous X).le_induced hle⟩

lemma evaluation_closed (X : Type*) [TopologicalSpace X] [LindelofSpace X] :
    IsClosed (Set.range (evaluation X)) := by
  classical
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hnot
  let U : C(X,ℕ) → Set X := fun f => {x | f x ≠ y f}
  have hU (f : C(X,ℕ)) : IsOpen (U f) :=
    (isOpen_discrete {n : ℕ | n ≠ y f}).preimage f.continuous
  have hcover : (Set.univ : Set X) ⊆ ⋃ f, U f := by
    intro x _
    by_contra hx
    simp only [Set.mem_iUnion,U,Set.mem_ofPred_eq,not_exists,not_not] at hx
    apply hnot
    exact ⟨x,funext hx⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U hU hcover
  have hf' (x : X) : ∃ n, f n x ≠ y (f n) := by
    simpa only [Set.mem_iUnion,U,Set.mem_ofPred_eq] using hf (Set.mem_univ x)
  let g : X → ℕ := fun x => Nat.find (hf' x)
  have hgfail (x : X) : f (g x) x ≠ y (f (g x)) := Nat.find_spec (hf' x)
  have hggood (x : X) (i : ℕ) (hi : i < g x) : f i x=y (f i) := by
    exact not_not.mp (Nat.find_min (hf' x) hi)
  have hg : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_exists_open g).mpr
    intro x
    let V : Set X := ⋂ i ∈ Finset.range (g x+1), {z | f i z=f i x}
    have hV : IsOpen V := by
      apply isOpen_biInter_finset
      intro i _
      exact (isOpen_discrete ({f i x} : Set ℕ)).preimage (f i).continuous
    refine ⟨V,hV,?_,?_⟩
    · simp [V]
    · intro z hz
      have hz' : ∀ i, i < g x+1 → f i z=f i x := by
        simpa only [V,Set.mem_iInter,Finset.mem_range,Set.mem_ofPred_eq] using hz
      have hzle : g z ≤ g x := Nat.find_min' (hf' z) (by
        rw [hz' (g x) (by omega)]
        exact hgfail x)
      by_contra hne
      have hzlt : g z < g x := by omega
      exact hgfail z ((hz' (g z) (by omega)).trans (hggood x (g z) hzlt))
  let gc : C(X,ℕ) := ⟨g,hg.continuous⟩
  let n := y gc
  let V : Set (C(X,ℕ) → ℕ) := {t | t gc=n} ∩ {t | t (f n)=y (f n)}
  have he1 : Continuous (fun t : C(X,ℕ) → ℕ => t gc) := continuous_apply gc
  have he2 : Continuous (fun t : C(X,ℕ) → ℕ => t (f n)) := continuous_apply (f n)
  have hV : IsOpen V :=
    ((isOpen_discrete ({n} : Set ℕ)).preimage he1).inter
      ((isOpen_discrete ({y (f n)} : Set ℕ)).preimage he2)
  have hyV : y∈V := ⟨rfl,rfl⟩
  obtain ⟨t,htV,htim⟩ := mem_closure_iff.mp hy V hV hyV
  obtain ⟨x,rfl⟩ := htim
  change g x=n ∧ f n x=y (f n) at htV
  apply hgfail x
  simpa only [htV.1] using htV.2

theorem full_target : ∀ (X : Type*) [TopologicalSpace X] [T1Space X] [LindelofSpace X],
    IsTopologicalBasis {U : Set X | IsClopen U} →
    IsClosedEmbedding (fun (x : X) (f : C(X,ℕ)) => f x) := by
  intro X _ _ _ hb
  exact ⟨(evaluation_inducing X hb).isEmbedding,evaluation_closed X⟩

end OMA.NCompact240801461

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main :=
  OMA.NCompact240801461.full_target
