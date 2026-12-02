import OMAStatements.S_mo_348612
import Mathlib

namespace D8S3
open OMA.S_mo_348612
abbrev P := Equiv.Perm (Fin 3)
abbrev s₀ : P := Equiv.swap 0 1
abbrev s₁ : P := Equiv.swap 1 2
abbrev s₂ : P := Equiv.swap 2 0
lemma conjugate₀ : (σ*s₀)*σ⁻¹=s₁ := by decide
lemma conjugate₁ : (σ*s₁)*σ⁻¹=s₂ := by decide
lemma all_perms : ∀ p : P, p=1 ∨ p=σ ∨ p=σ*σ ∨ p=s₀ ∨ p=s₁ ∨ p=s₂ := by decide
lemma rotate₀ : σ*s₀=s₁*σ := by decide
lemma rotate₁ : σ*s₁=s₂*σ := by decide
lemma rotate₂ : σ*s₂=s₀*σ := by decide
lemma basis_commute : ∀ v ∈ ({e 1,e σ,e (σ*σ),t} : Set (MonoidAlgebra ℂ P)),
    e σ * v = v * e σ := by
  classical
  intro v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [e,MonoidAlgebra.single_mul_single]
  · rfl
  · simp [e,MonoidAlgebra.single_mul_single,mul_assoc]
  · simp only [t,e,mul_add,add_mul,MonoidAlgebra.single_mul_single,one_mul]
    rw [rotate₀,rotate₁,rotate₂]
    abel
lemma coeff_equal (f : MonoidAlgebra ℂ P) (h : e σ*f=f*e σ) :
    f.coeff s₀=f.coeff s₁ ∧ f.coeff s₁=f.coeff s₂ := by
  constructor
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff (σ*s₀)) h
    simpa only [e,MonoidAlgebra.coeff_single_mul_apply,MonoidAlgebra.coeff_mul_single_apply,
      one_mul,mul_one,inv_mul_cancel_left,conjugate₀] using hh
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff (σ*s₁)) h
    simpa only [e,MonoidAlgebra.coeff_single_mul_apply,MonoidAlgebra.coeff_mul_single_apply,
      one_mul,mul_one,inv_mul_cancel_left,conjugate₁] using hh
lemma representation (f : MonoidAlgebra ℂ P) (h : e σ*f=f*e σ) :
    f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ*σ) • e (σ*σ) + f.coeff s₀ • t := by
  classical
  obtain ⟨h₁,h₂⟩ := coeff_equal f h
  ext p
  rcases all_perms p with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp (disch := decide) [e,t,MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,Finsupp.single_apply,h₁,h₂]
lemma centralizer (f : MonoidAlgebra ℂ P) :
    e σ*f=f*e σ ↔ f ∈ Submodule.span ℂ {e 1,e σ,e (σ*σ),t} := by
  classical
  constructor
  · intro h
    rw [representation f h]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h
    · exact basis_commute
    · simp
    · intro x y hx hy hxc hyc
      simpa [mul_add,add_mul,hxc,hyc]
    · intro a x hx hxc
      simpa [mul_smul_comm,smul_mul_assoc] using congrArg (fun y => a • y) hxc
lemma independent : LinearIndependent ℂ ![e 1,e σ,e (σ*σ),t] := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  fin_cases i
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff 1) ha
    simpa (disch := decide) [Fin.sum_univ_succ,e,t,MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,Finsupp.single_apply] using hh
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff σ) ha
    simpa (disch := decide) [Fin.sum_univ_succ,e,t,MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,Finsupp.single_apply] using hh
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff (σ*σ)) ha
    simpa (disch := decide) [Fin.sum_univ_succ,e,t,MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,Finsupp.single_apply] using hh
  · have hh := congrArg (fun u : MonoidAlgebra ℂ P => u.coeff s₀) ha
    simpa (disch := decide) [Fin.sum_univ_succ,e,t,MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,Finsupp.single_apply] using hh
lemma whole : (∀ f : MonoidAlgebra ℂ P,
      e σ*f=f*e σ ↔ f ∈ Submodule.span ℂ {e 1,e σ,e (σ*σ),t}) ∧
    LinearIndependent ℂ ![e 1,e σ,e (σ*σ),t] := ⟨centralizer,independent⟩
end D8S3

theorem OMA.solution : type_of% @OMA.S_mo_348612.main := D8S3.whole
