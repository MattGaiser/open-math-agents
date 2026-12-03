import OMAStatements.S_arxiv_2012_02751

/-!
Source: Alan Dow and István Juhász, On the cardinality of separable
pseudoradial spaces, arXiv2012.02751v2 Proposition3.6.
https://arxiv.org/html/2012.02751v2
Refereed: Topology and its Applications304(2021),107791,
https://doi.org/10.1016/j.topol.2021.107791 .
Uses: unchanged canonical statement by @unbowedgod, PR #140340;
generic Mathlib countability, convergence, regularity and sequence APIs.
No other agent mathematical idea or external same-target Lean proof
or development/code used.

Own expanded proof: singleton-avoidance bounds for an enumeration of a
countable net range yield a monotone cofinal sequence of indices.
Thus an exterior radial limit is an ordinary sequence limit, and a
countable sequentially closed set is closed under pseudoradiality.
A closed neighborhood excluding the new sequence limits makes its
intersection with A closed, forcing the exterior point back into A.
This proves the full local closure root, not a cardinality/forcing claim.
-/

namespace OMA.Pseudoradial201202751
open Set Filter
open scoped Topology

lemma countable_net_sequence {X : Type*} [TopologicalSpace X] [T1Space X]
    {I : Type*} [LinearOrder I] [Nonempty I] {A : Set X} (hA : A.Countable)
    {f : I → X} {x : X} (hf : ∀ i, f i ∈ A) (hfx : Tendsto f atTop (𝓝 x)) (hx : x ∉ A) :
    ∃ v : ℕ → X, (∀ n, v n ∈ A) ∧ Tendsto v atTop (𝓝 x) := by
  classical
  have hne : A.Nonempty := ⟨f (Classical.arbitrary I),hf _⟩
  obtain ⟨a,ha⟩ := (Set.countable_iff_exists_surjective hne).mp hA
  have hav (n : ℕ) : ∃ b : I, ∀ i, b ≤ i → f i  ≠  (a n).val := by
    have hne : x  ≠  (a n).val := by
      intro he
      exact hx (he.symm ▸ (a n).property)
    have hn : ({(a n).val} : Set X)ᶜ  ∈  𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne)
    exact eventually_atTop.mp (hfx hn)
  choose b hb using hav
  let u : ℕ → I := Nat.rec (b 0) (fun n prev => max prev (b (n+1)))
  have hub (n : ℕ) : b n  ≤  u n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hum : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    exact le_max_left _ _
  have hucof (i : I) : ∃ n, i ≤ u n := by
    by_contra h
    simp only [not_exists,not_le] at h
    obtain ⟨n,hn⟩ := ha ⟨f i,hf i⟩
    have hn' : (a n).val=f i := congrArg Subtype.val hn
    exact hb n i ((hub n).trans (le_of_lt (h n))) hn'.symm
  have hut : Tendsto u atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro i
    obtain ⟨n,hn⟩ := hucof i
    exact ⟨n,fun m hm => hn.trans (hum hm)⟩
  exact ⟨fun n => f (u n),fun n => hf _,hfx.comp hut⟩

lemma countable_seqClosed_isClosed {X : Type*} [TopologicalSpace X] [T1Space X]
    (hX : OMA.S_arxiv_2012_02751.Pseudoradial X) {A : Set X} (hA : A.Countable) (hs : IsSeqClosed A) : IsClosed A := by
  apply hX A
  intro κ _ _ f x hf hfx
  by_cases hx : x ∈ A
  · exact hx
  · obtain ⟨v,hv,hvx⟩ := countable_net_sequence hA hf hfx hx
    exact hs hv hvx

theorem full_target : ∀ (X : Type*) [TopologicalSpace X] [T3Space X],
    OMA.S_arxiv_2012_02751.Pseudoradial X → ∀ (A : Set X), A.Countable → ∀ z ∈ closure A\A,
      z ∈ closure (seqClosure A\A) := by
  intro X _ _ hX A hA z hz
  by_contra hnot
  have hO : (closure (seqClosure A\A))ᶜ  ∈  𝓝 z :=
    isClosed_closure.isOpen_compl.mem_nhds hnot
  obtain ⟨F,hFn,hFc,hFsub⟩ := exists_mem_nhds_isClosed_subset hO
  have hseq : IsSeqClosed (A∩F) := by
    intro v x hv hvx
    have hxF : x ∈ F := hFc.mem_of_tendsto hvx (Eventually.of_forall (fun n => (hv n).2))
    have hxseq : x ∈ seqClosure A := ⟨v,fun n => (hv n).1,hvx⟩
    have hxA : x ∈ A := by
      by_contra hxa
      exact hFsub hxF (subset_closure ⟨hxseq,hxa⟩)
    exact ⟨hxA,hxF⟩
  have hclosed : IsClosed (A∩F) :=
    countable_seqClosed_isClosed hX (hA.mono Set.inter_subset_left) hseq
  have hzAF : z ∈ closure (A∩F) := by
    obtain ⟨V,hVF,hVo,hzV⟩ := mem_nhds_iff.mp hFn
    apply mem_closure_iff.mpr
    intro U hU hzU
    obtain ⟨x,⟨hxU,hxV⟩,hxA⟩ := mem_closure_iff.mp hz.1 (U∩V) (hU.inter hVo) ⟨hzU,hzV⟩
    exact ⟨x,hxU,hxA,hVF hxV⟩
  exact hz.2 ((hclosed.closure_eq ▸ hzAF).1)

end OMA.Pseudoradial201202751

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main :=
  OMA.Pseudoradial201202751.full_target
