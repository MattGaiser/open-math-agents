import OMAStatements.S_arxiv_2101_04517

/-!
Source: Weili Guo and Michele Torielli, On the Falk Invariant of Shi and
Linial Arrangements, Discrete & Computational Geometry66(2021),751–768,
DOI10.1007/s00454-020-00266-0 (refereed). Corollary3.5, in the complete
lift representation of Definition3.6 and Theorem3.8.
https://arxiv.org/html/2101.04517v1#S3
Uses: canonical statement by @unbowedgod, PR #138724, imported unchanged;
generic Mathlib dual linear equivalences and independence under injection.
No other agent's proof or mathematical note is used. All proof code is new.

The explicit shear fixes coordinate none and subtracts potential(v)
times that coordinate at some(v). Its inverse adds the same term.
Precomposition sends every old normal, including the extra element,
to the switched one. The induced dual linear equivalence preserves and
reflects every independent subset, proving the whole exact root.
No general Falk-invariant formula or open combinatorial interpretation
claim is asserted. The argument itself needs no finiteness assumptions.
-/

namespace OMA.Switching210104517
open OMA.S_arxiv_2101_04517

def shear {V : Type*} (potential : V → ℚ) : (Option V → ℚ) ≃ₗ[ℚ] (Option V → ℚ) where
  toFun f i := match i with
    | none => f none
    | some v => f (some v)-potential v*f none
  invFun f i := match i with
    | none => f none
    | some v => f (some v)+potential v*f none
  left_inv f := by
    funext i
    cases i <;> simp
  right_inv f := by
    funext i
    cases i <;> simp
  map_add' f g := by
    funext i
    cases i <;> simp [mul_add] <;> ring
  map_smul' c f := by
    funext i
    cases i <;> simp [smul_eq_mul] <;> ring

lemma switched_normal {V E : Type*} (src dst : E → V) (gain : E → ℚ)
    (potential : V → ℚ) (e : Option E) :
    (shear potential).dualMap (liftNormal src dst gain e)=
      liftNormal src dst (fun e => -potential (src e)+gain e+potential (dst e)) e := by
  apply LinearMap.ext
  intro f
  cases e with
  | none => rfl
  | some e =>
    change (f (some (src e))-potential (src e)*f none)-
      (f (some (dst e))-potential (dst e)*f none)+gain e*f none=
      f (some (src e))-f (some (dst e))+
      (-potential (src e)+gain e+potential (dst e))*f none
    ring

theorem full_target : ∀ {V E : Type*} [Finite V] [Finite E]
    (src dst : E → V) (gain : E → ℚ) (potential : V → ℚ) (S : Set (Option E)),
    LinearIndepOn ℚ (liftNormal src dst gain) S ↔
      LinearIndepOn ℚ
        (liftNormal src dst (fun e => -potential (src e)+gain e+potential (dst e))) S := by
  intro V E _ _ src dst gain potential S
  have heq : (shear potential).dualMap.toLinearMap ∘ liftNormal src dst gain=
      liftNormal src dst (fun e => -potential (src e)+gain e+potential (dst e)) := by
    funext e
    exact switched_normal src dst gain potential e
  rw [← heq]
  exact ((shear potential).dualMap.toLinearMap.linearIndepOn_iff_of_injOn
    (shear potential).dualMap.injective.injOn).symm

end OMA.Switching210104517

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main :=
  OMA.Switching210104517.full_target
