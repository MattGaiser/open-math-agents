import OMAStatements.S_arxiv_2604_22375

/-!
Source: Laura Ciobanu and Daniel Turaev, Visibly Pushdown Languages in
Groups, arXiv:2604.22375v1, Proposition6(1).
https://arxiv.org/html/2604.22375v1#S2
Preprint full version of a conference paper accepted at DLT2026; no
refereed publication of this full version independently verified.
The classical result is attributed there to A.V.Anisimov, The group
languages, Kibernetika(Kiev)4(1971),18–24, reference4; original not read.
Uses: unchanged canonical statement; generic Mathlib DFA evaluation,
free-monoid and finite-type ingredients. No other agent's proof or
mathematical note is used. All submitted proof code is new.

Finite groups give a DFA with group-element states and multiplication
transitions. Conversely representative words reaching the same state
can be distinguished by appending an inverse representative, forcing
the group elements equal. This injects the group into the finite states.
The generic lemma even permits arbitrary alphabets. Only the exact
regular-word-problem root is asserted, not the visibly-pushdown or
recognisable-set conjecture. No external same-target Lean code is used.
-/

namespace OMA.WordProblem260422375

theorem general (A G : Type) [Group G] (π : FreeMonoid A →* G)
    (hsurj : Function.Surjective π) :
    Language.IsRegular {w : List A | π (FreeMonoid.ofList w)=1} ↔ Finite G := by
  classical
  constructor
  · rintro ⟨Q,hQ,M,hM⟩
    letI := hQ
    let w : G → List A := fun g => FreeMonoid.toList (hsurj g).choose
    have hw (g : G) : π (FreeMonoid.ofList (w g))=g := by
      change π (FreeMonoid.ofList (FreeMonoid.toList (hsurj g).choose))=g
      rw [FreeMonoid.ofList_toList]
      exact (hsurj g).choose_spec
    have hinj : Function.Injective (fun g : G => M.eval (w g)) := by
      intro g h hstates
      have hacc : w h++w h⁻¹ ∈ M.accepts := by
        rw [hM]
        change π (FreeMonoid.ofList (w h++w h⁻¹))=1
        rw [FreeMonoid.ofList_append,map_mul,hw,hw,mul_inv_cancel]
      have heval : M.eval (w g++w h⁻¹)=M.eval (w h++w h⁻¹) := by
        simp only [DFA.eval,DFA.evalFrom_of_append]
        exact congrArg (fun q => M.evalFrom q (w h⁻¹)) hstates
      have hg : w g++w h⁻¹ ∈ M.accepts := by
        apply M.mem_accepts.mpr
        rw [heval]
        exact M.mem_accepts.mp hacc
      rw [hM] at hg
      change π (FreeMonoid.ofList (w g++w h⁻¹))=1 at hg
      rw [FreeMonoid.ofList_append,map_mul,hw,hw] at hg
      exact mul_inv_eq_one.mp hg
    exact Finite.of_injective _ hinj
  · intro hG
    letI := hG
    letI : Fintype G := Fintype.ofFinite G
    let M : DFA A G := ⟨fun q a => q*π (FreeMonoid.of a), 1, {1}⟩
    have hcons (a : A) (w : List A) :
        π (FreeMonoid.ofList (a::w))=π (FreeMonoid.of a)*π (FreeMonoid.ofList w) := by
      change π (FreeMonoid.of a*FreeMonoid.ofList w)=_
      exact map_mul π _ _
    have heval : ∀ (w : List A) (q : G), M.evalFrom q w=q*π (FreeMonoid.ofList w) := by
      intro w
      induction w with
      | nil => intro q; simp
      | cons a w ih =>
        intro q
        rw [DFA.evalFrom_cons,ih,hcons]
        exact mul_assoc _ _ _
    refine ⟨G,inferInstance,M,?_⟩
    ext w
    change M.evalFrom 1 w ∈ ({1} : Set G) ↔ π (FreeMonoid.ofList w)=1
    rw [heval]
    simp

theorem full_target : ∀ (G : Type) [Group G] (S : Set G), S.Finite →
    (∀ {g : G}, g ∈ S → g⁻¹ ∈ S) →
    Function.Surjective (FreeMonoid.lift ((↑) : S → G)) →
    (Language.IsRegular {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w)=1} ↔
      Finite G) := by
  intro G _ S _ _ hsurj
  exact general S G _ hsurj

end OMA.WordProblem260422375
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main :=
  OMA.WordProblem260422375.full_target
