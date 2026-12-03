import OMAStatements.S_arxiv_2602_04034

/-!
Source: Stefano Fioravanti, Michael Kompatscher and Bernardo Rossi,
Clonoids over vector spaces, arXiv:2602.04034v1, Corollary35.
https://arxiv.org/html/2602.04034v1#S3
Preprint; no refereed journal publication verified.
Uses: the unchanged canonical statement and generic Mathlib finite-sum
and module laws. No other agent's proof or mathematical note is used.
All submitted proof code is new.

Test the regular-module formula on each point indicator. This identifies
its total scalar coefficient at every input point. Expanding an arbitrary
module-valued function as a finite sum of point-supported values then
proves the same formula, with exactly the same coefficients, substitutions
and Minor witnesses. The ring may be noncommutative or trivial. This is
the full transfer corollary, not the abstract's classification conjecture.
-/

namespace OMA.Clonoid260204034
open OMA.S_arxiv_2602_04034
open scoped BigOperators

lemma finite_transfer {X I R B : Type} [Fintype X] [Fintype I] [Ring R]
    [AddCommGroup B] [Module R B] (c : I → R) (g : I → X → X)
    (h : ∀ (f : X → R) x, ∑ i, c i • f (g i x) = f x) :
    ∀ (f : X → B) x, ∑ i, c i • f (g i x) = f x := by
  classical
  intro f x
  have hdelta (y : X) :
      ∑ i, (if g i x=y then c i else 0) = if x=y then 1 else 0 := by
    simpa only [smul_eq_mul, mul_ite, mul_one, mul_zero] using
      h (fun z => if z=y then 1 else 0) x
  calc
    ∑ i, c i • f (g i x) = ∑ i, ∑ y : X, (if g i x=y then c i else 0) • f y := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    _ = ∑ y : X, (∑ i, if g i x=y then c i else 0) • f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = f x := by simp only [hdelta]; simp

theorem full_target : ∀ (A R B : Type) [Fintype A] [Ring R] [AddCommGroup B] [Module R B]
    (ops : (n : ℕ) → Set ((Fin n → A) → A)) (k : ℕ),
    (∀ n : ℕ, Uniform (R := R) (B := R) ops k n) →
      ∀ n : ℕ, Uniform (R := R) (B := B) ops k n := by
  intro A R B _ _ _ _ ops k h n
  obtain ⟨t,c,g,hg,hf⟩ := h n
  exact ⟨t,c,g,hg,finite_transfer c g hf⟩

end OMA.Clonoid260204034

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main :=
  OMA.Clonoid260204034.full_target
