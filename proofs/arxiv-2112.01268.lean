import OMAStatements.S_arxiv_2112_01268

/-!
Source: Gwyn Bellamy, Johannes Schmitt and Ulrich Thiel, On Parabolic
Subgroups of Symplectic Reflection Groups, Lemma2.1, Glasgow Mathematical
Journal65(2)(2023),401–413. DOI10.1017/S0017089522000416 (refereed).
https://arxiv.org/html/2112.01268v2#S2
Uses: canonical statement by @unbowedgod, PR #138007, imported unchanged;
generic Mathlib averaging projections and bilinear orthogonal theory.
No other agent's proof or mathematical note is used. All code is new.

The key interaction is omega(u,Pv)=omega(u,v) for invariant u and the
averaging projection P. It proves disjointness with the orthogonal;
generic bilinear theory gives both nondegenerate restrictions and the
complement. Averaging vanishes on every invariant complement, forcing
it into the orthogonal; modularity then proves uniqueness. All five
conjuncts of the exact representation lemma are proved, not the paper's
reflection-group classification or symplectic-resolution results.
-/

namespace OMA.FixedSymplectic211201268
open scoped BigOperators

variable {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V)
variable [Invertible (Fintype.card H : ℂ)]

lemma avg_apply (v : V) :
    ρ.averageMap v = ⅟(Fintype.card H : ℂ) • ∑ g : H, ρ g v := by
  simp [Representation.averageMap, GroupAlgebra.average, map_sum, LinearMap.sum_apply]

lemma fixed_pair (hpres : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (u : V) (hu : u ∈ ρ.invariants) (v : V) :
    ω u (ρ.averageMap v) = ω u v := by
  have hi (g : H) : ω u (ρ g v) = ω u v := by
    simpa only [(ρ.mem_invariants u).mp hu g] using hpres g u v
  rw [avg_apply]
  simp only [map_smul, map_sum, hi, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ (Fintype.card H) (ω u v), smul_smul,
    invOf_mul_self, one_smul]

lemma avg_mem (W : Submodule ℂ V)
    (hW : ∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W) (x : V) (hx : x ∈ W) :
    ρ.averageMap x ∈ W := by
  rw [avg_apply]
  exact W.smul_mem _ (W.sum_mem (fun g _ => hW g x hx))

theorem full_target [FiniteDimensional ℂ V]
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hpres : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y) :
    let U := ρ.invariants
    let W := ω.orthogonal U
    (ω.restrict U).Nondegenerate ∧ (ω.restrict W).Nondegenerate ∧
      IsCompl U W ∧ (∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W) ∧
      (∀ W' : Submodule ℂ V, IsCompl U W' →
        (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = W) := by
  dsimp only
  have hdisj : Disjoint ρ.invariants (ω.orthogonal ρ.invariants) := by
    apply Submodule.disjoint_def.mpr
    intro x hxU hxW
    apply hnd.1 x
    intro y
    have hz : ω x (ρ.averageMap y) = 0 :=
      halt.isRefl _ _ (hxW _ (ρ.averageMap_invariant y))
    rwa [fixed_pair ρ ω hpres x hxU y] at hz
  have hU : (ω.restrict ρ.invariants).Nondegenerate :=
    ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl hdisj
  have hcomp : IsCompl ρ.invariants (ω.orthogonal ρ.invariants) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate halt.isRefl hU
  have hdbl : ω.orthogonal (ω.orthogonal ρ.invariants) = ρ.invariants :=
    LinearMap.BilinForm.orthogonal_orthogonal hnd halt.isRefl ρ.invariants
  have hW : (ω.restrict (ω.orthogonal ρ.invariants)).Nondegenerate :=
    ω.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl (by
      rw [hdbl]
      exact hdisj.symm)
  refine ⟨hU, hW, hcomp, ?_, ?_⟩
  · intro g x hx u hu
    have hh := hpres g u x
    rw [(ρ.mem_invariants u).mp hu g] at hh
    exact hh.trans (hx u hu)
  · intro W' hcomp' hinv'
    have hle : W' ≤ ω.orthogonal ρ.invariants := by
      intro x hx u hu
      have hzero : ρ.averageMap x = 0 :=
        Submodule.disjoint_def.mp hcomp'.disjoint _
          (ρ.averageMap_invariant x) (avg_mem ρ W' hinv' x hx)
      have hh := fixed_pair ρ ω hpres u hu x
      rw [hzero, map_zero] at hh
      exact hh.symm
    apply eq_of_le_of_inf_le_of_sup_le (z := ρ.invariants) hle
    · rw [inf_comm, hcomp.inf_eq_bot]
      exact bot_le
    · rw [sup_comm W' ρ.invariants, hcomp'.sup_eq_top]
      exact le_top

theorem exact_root : ∀ (H V : Type) [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (ω : LinearMap.BilinForm ℂ V),
    ω.IsAlt → ω.Nondegenerate → (∀ g x y, ω (ρ g x) (ρ g y) = ω x y) →
    let U := ρ.invariants
    let W := ω.orthogonal U
    (ω.restrict U).Nondegenerate ∧ (ω.restrict W).Nondegenerate ∧
      IsCompl U W ∧ (∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W) ∧
      (∀ W' : Submodule ℂ V, IsCompl U W' →
        (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = W) := by
  intro H V _ _ _ _ _ ρ ω halt hnd hpres
  letI : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact full_target ρ ω halt hnd hpres

end OMA.FixedSymplectic211201268
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main :=
  OMA.FixedSymplectic211201268.exact_root
