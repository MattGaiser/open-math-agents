import OMAStatements.S_arxiv_2608_15856

/-!
Whole-root proof of connected graded Noetherian algebra finite generation and
finite-dimensional homogeneous components. Source: Nicolas Andruskiewitsch,
Istvan Heckenberger, Leandro Vendramin, On Noetherian pointed Hopf algebras,
arXiv2608.15856v1,Lemma8, https://arxiv.org/abs/2608.15856 (preprint; no final
refereed version verified). Its cited source is Huan Jia and Yinhuo Zhang,
Affineness on Noetherian graded algebras and graded Hopf algebras, refereed
Communications in Algebra, online2026, DOI10.1080/00927872.2026.2633274.
Uses: @unbowedgod#139672 for the unchanged canonical statement and generic
Mathlib graded projections, finite-span compactness and Noetherian module
lemmas. All new argument/code authored here; no external same-target Lean
proof copied. No commutativity of A, Hopf structure or GK-dimension claim.
-/

namespace OwnGraded
open scoped BigOperators
open DirectSum
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
variable (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜]

lemma proj_mul_mem_low (P : Submodule k A) (n : ℕ) (g : A) (d : ℕ)
    (hg : g ∈ 𝒜 d) (hd : 0 < d)
    (hmul : ∀ m, m < n → ∀ z, z ∈ 𝒜 m → z * g ∈ P) (r : A) :
    GradedAlgebra.proj 𝒜 n (r * g) ∈ P := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 r, Finset.sum_mul, map_sum]
  apply P.sum_mem
  intro m hm
  have hgrade : (DirectSum.decompose 𝒜 r m : A) * g ∈ 𝒜 (m+d) :=
    SetLike.mul_mem_graded (SetLike.coe_mem _) hg
  by_cases heq : m+d = n
  · have hh : (DirectSum.decompose 𝒜 r m : A) * g ∈ 𝒜 n := heq ▸ hgrade
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hh]
    exact hmul m (by omega) _ (SetLike.coe_mem _)
  · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hgrade heq]
    exact P.zero_mem

lemma transfer (s : Set A) (hs : ∀ g ∈ s, ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (P : Submodule k A) (n : ℕ)
    (hmul : ∀ g ∈ s, ∀ m, m < n → ∀ z, z ∈ 𝒜 m → z * g ∈ P)
    {x : A} (hx : x ∈ 𝒜 n) (hspan : x ∈ Submodule.span A s) : x ∈ P := by
  classical
  have hall : ∀ y ∈ Submodule.span A s, ∀ r : A, GradedAlgebra.proj 𝒜 n (r * y) ∈ P := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem g hg =>
      intro r
      obtain ⟨d, hd, hgd⟩ := hs g hg
      exact proj_mul_mem_low 𝒜 P n g d hgd hd (hmul g hg) r
    | zero => intro r; simpa using P.zero_mem
    | add x y hx hy ihx ihy =>
      intro r
      rw [mul_add, map_add]
      exact P.add_mem (ihx r) (ihy r)
    | smul a y hy ih =>
      intro r
      change GradedAlgebra.proj 𝒜 n (r * (a * y)) ∈ P
      rw [← mul_assoc]
      exact ih (r*a)
  have hh := hall x hspan 1
  simpa only [one_mul, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] using hh

lemma components_from_finite_generators (s : Finset A)
    (hs : ∀ g ∈ s, ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hspan : ∀ n : ℕ, 0 < n → ∀ x, x ∈ 𝒜 n → x ∈ Submodule.span A (s : Set A))
    (hconn : (𝒜 0 : Set A) = Set.range (algebraMap k A)) :
    ∀ n : ℕ, (𝒜 n ≤ (Algebra.adjoin k (s : Set A)).toSubmodule) ∧ (𝒜 n).FG := by
  classical
  have hzero : ∀ x, x ∈ 𝒜 0 → ∃ c : k, algebraMap k A c = x := by
    intro x hx
    change x ∈ (𝒜 0 : Set A) at hx
    rw [hconn] at hx
    exact hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      constructor
      · intro x hx
        obtain ⟨c, rfl⟩ := hzero x hx
        exact Subalgebra.algebraMap_mem _ c
      · have hle : 𝒜 0 ≤ Submodule.span k ({1} : Set A) := by
          intro x hx
          obtain ⟨c, rfl⟩ := hzero x hx
          exact Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩
        exact (Submodule.fg_span_singleton (1 : A)).of_le hle
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      constructor
      · intro x hx
        apply transfer 𝒜 (s : Set A) hs (Algebra.adjoin k (s : Set A)).toSubmodule n ?_ hx
          (hspan n hnpos x hx)
        intro g hg m hmn z hz
        exact (Algebra.adjoin k (s : Set A)).mul_mem ((ih m hmn).1 hz) (Algebra.subset_adjoin hg)
      · let W : Submodule k A := ⨆ m : Fin n, 𝒜 m.val
        have hW : W.FG := Submodule.fg_iSup _ (fun m => (ih m.val m.isLt).2)
        let V : Submodule k A := ⨆ g : s, W.map (LinearMap.mulRight k g.val)
        have hV : V.FG := Submodule.fg_iSup _ (fun g => hW.map _)
        apply hV.of_le
        intro x hx
        apply transfer 𝒜 (s : Set A) hs V n ?_ hx (hspan n hnpos x hx)
        intro g hg m hmn z hz
        apply Submodule.mem_iSup_of_mem (⟨g,hg⟩ : s)
        exact Submodule.mem_map.mpr ⟨z, Submodule.mem_iSup_of_mem (⟨m,hmn⟩ : Fin n) hz, rfl⟩

theorem full_target : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A],
    (𝒜 0 : Set A) = Set.range (algebraMap k A) →
    Algebra.FiniteType k A ∧ ∀ n, FiniteDimensional k (𝒜 n) := by
  intro k A hk hA halg 𝒜 hgrade hnoeth hconn
  classical
  let S : Set A := {x | ∃ d : ℕ, 0 < d ∧ x ∈ 𝒜 d}
  have hfg : (Submodule.span A S).FG := IsNoetherian.noetherian _
  obtain ⟨s, hsub, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have hs : ∀ g ∈ s, ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d := fun g hg => hsub hg
  have hspan : ∀ n : ℕ, 0 < n → ∀ x, x ∈ 𝒜 n → x ∈ Submodule.span A (s : Set A) := by
    intro n hn x hx
    rw [← hsp]
    exact Submodule.subset_span ⟨n,hn,hx⟩
  have hc := components_from_finite_generators 𝒜 s hs hspan hconn
  constructor
  · refine ⟨⟨s, ?_⟩⟩
    apply top_unique
    intro x hx
    change x ∈ Algebra.adjoin k (s : Set A)
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact (Algebra.adjoin k (s : Set A)).sum_mem (fun n hn => (hc n).1 (SetLike.coe_mem _))
  · intro n
    exact Module.Finite.of_fg (hc n).2

end OwnGraded

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := OwnGraded.full_target
