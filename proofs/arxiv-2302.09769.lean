import OMAStatements.S_arxiv_2302_09769

/-!
Source: Yuxing Shi, Finite-dimensional Nichols algebras over the Suzuki
algebras III: simple Yetter-Drinfeld modules, arXiv2302.09769v1,
Question1.8, Definition2.6, Remark2.7.
https://arxiv.org/html/2302.09769v1
Refereed publication under updated title Finite-dimensional Nichols
Algebras of Simple Yetter-Drinfeld Modules over the Suzuki Algebras,
Frontiers of Mathematics20(4),829–854,
https://doi.org/10.1007/s11464-023-0103-0.
Uses: canonical statement by @marcusbuffett, PR #137045, unchanged;
generic Mathlib self-Hopf structure, tensors and basis nonzero law.
No other agent mathematical note or external same-target proof code used.

This refutes the EXACT universal formal statement at the zero module.
It quantifies all finite-dimensional modules but demands an indexed basis
of size at least2 in its conclusion. The witness has k=AlgebraicClosure Q,
H=k with identity abelian extension and W=Fin0->k with zero coaction.
Every antecedent and Yetter-Drinfeld axiom is constructed explicitly.
A basis vector in a nonempty basis cannot vanish, but W is singleton.
This does NOT resolve the substantive question restricted to dimensions
at least2. The low-dimensional scope mismatch is the entire obstruction.
-/

namespace OMA.HopfZero230209769
open OMA.S_arxiv_2302_09769
open scoped TensorProduct
open Coalgebra TensorProduct

lemma base_extension (k : Type) [Field k] : IsAbelianExtension k k := by
  refine ⟨k,k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    BialgHom.id k k,BialgHom.id k k,?_,?_,?_,?_⟩
  · exact Function.injective_id
  · exact Function.surjective_id
  · ext a
    change (∃ x : k, x=a) ↔
      TensorProduct.map (LinearMap.id : k →ₗ[k] k) (LinearMap.id : k →ₗ[k] k)
        (comul (R := k) a)=a ⊗ₜ[k] (1 : k)
    constructor
    · intro _
      simp only [CommSemiring.comul_apply,TensorProduct.map_tmul,LinearMap.id_apply]
      apply (TensorProduct.lid k k).injective
      simp
    · intro _
      exact ⟨a,rfl⟩
  · change (LinearMap.id : k →ₗ[k] k).ker=
      Submodule.span k {x : k | ∃ a z : k, counit (R := k) z=0 ∧ x=a*z}
    rw [LinearMap.ker_id]
    symm
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨a,z,hz,rfl⟩
      change z=0 at hz
      simp [hz]
    · exact bot_le

noncomputable def zeroYD (k : Type) [Field k] :
    YetterDrinfeld (k := k) (A := k) (V := Fin 0 → k) where
  action := Algebra.ofId k (Module.End k (Fin 0 → k))
  coaction := 0
  counital _ := Subsingleton.elim _ _
  coassociative _ := Subsingleton.elim _ _
  compatibility _ _ := Subsingleton.elim _ _

theorem full_disproof : ¬(
    ∀ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k)
      (H : Type) (_ : Ring H) (_ : HopfAlgebra k H) (_ : Module.Finite k H),
      IsAbelianExtension k H →
      ∀ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : Module.Finite k W)
        (M : YetterDrinfeld (k := k) (A := H) (V := W)),
        IsSetTheoretical M) := by
  intro h
  let k := AlgebraicClosure ℚ
  have bad := h k inferInstance inferInstance inferInstance k inferInstance inferInstance inferInstance
    (base_extension k) (Fin 0 → k) inferInstance inferInstance inferInstance (zeroYD k)
  obtain ⟨n,b,r,hn,_,_,_,_⟩ := bad
  exact b.ne_zero ⟨0,by omega⟩ (Subsingleton.elim _ _)

end OMA.HopfZero230209769

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) :=
  OMA.HopfZero230209769.full_disproof
