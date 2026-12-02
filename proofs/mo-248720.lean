import OMAStatements.S_mo_248720
import Mathlib
open scoped Manifold ContDiff
open MulAction
namespace D8EmptyQuotient
theorem whole : ¬ (
    ∀ (g m q : ℕ) (G M : Type)
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (EuclideanSpace ℝ (Fin g)) G] [IsManifold (𝓡 g) ∞ G]
      [LieGroup (𝓡 g) ∞ G]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      [MulAction G M] [ContMDiffSMul (𝓡 g) (𝓡 m) ∞ G M],
      (∀ (γ : G) (x : M), γ • x = x → γ = 1) →
      T2Space (orbitRel.Quotient G M) →
      SecondCountableTopology (orbitRel.Quotient G M) →
      ChartedSpace (EuclideanSpace ℝ (Fin q)) (orbitRel.Quotient G M) →
      q + g = m) := by
  intro h
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PUnit := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (𝓡 0) ∞ PUnit := IsManifold.of_discreteTopology ∞
  letI : LieGroup (𝓡 0) ∞ PUnit :=
    { contMDiff_mul := contMDiff_of_subsingleton
      contMDiff_inv := contMDiff_of_subsingleton }
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
  letI : MulAction PUnit Empty :=
    { smul := fun _ x=>x
      one_smul := fun _=>rfl
      mul_smul := fun _ _ _=>rfl }
  letI : ContMDiffSMul (𝓡 0) (𝓡 0) ∞ PUnit Empty := ⟨contMDiff_of_subsingleton⟩
  let Q := MulAction.orbitRel.Quotient PUnit Empty
  have hQ : IsEmpty Q := inferInstance
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Q := ChartedSpace.empty _ _
  have hh := h 0 0 1 PUnit Empty (fun _ x _=>Empty.elim x) inferInstance inferInstance inferInstance
  norm_num at hh

end D8EmptyQuotient

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248720.main) := D8EmptyQuotient.whole
