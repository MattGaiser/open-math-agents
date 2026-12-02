import OMAStatements.S_mo_418417

namespace D8DetLike
open OMA.S_mo_418417
lemma sign_left : ∀ p σ : P, Equiv.Perm.sign σ =
    Equiv.Perm.sign p * Equiv.Perm.sign (p*σ) := by decide
lemma sign_right : ∀ p σ : P, Equiv.Perm.sign σ =
    Equiv.Perm.sign p * Equiv.Perm.sign (σ*p⁻¹) := by decide
lemma perm_card : Fintype.card P=6 := by decide
lemma signed_reindex {A : Type*} [NonUnitalNonAssocRing A]
    (p : P) (q : P ≃ P) (hq : ∀ σ, Equiv.Perm.sign σ=Equiv.Perm.sign p*Equiv.Perm.sign (q σ))
    (F : P → A) :
    (∑ σ, Equiv.Perm.sign σ • F (q σ)) = Equiv.Perm.sign p • ∑ σ, Equiv.Perm.sign σ • F σ := by
  calc
    _ = ∑ σ,Equiv.Perm.sign p • (Equiv.Perm.sign (q σ) • F (q σ)) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [hq σ,mul_smul]
    _ = Equiv.Perm.sign p • ∑ σ,Equiv.Perm.sign (q σ) • F (q σ) := by
      rw [Finset.smul_sum]
    _ = _ := by rw [Equiv.sum_comp q (fun σ => Equiv.Perm.sign σ • F σ)]
lemma rows {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M (p i) j) = Equiv.Perm.sign p • detLike M := by
  have hq (σ : P) : (Equiv.mulLeft p) σ=p*σ := by rfl
  simpa only [detLike,word,hq,Equiv.Perm.mul_apply] using
    signed_reindex p (Equiv.mulLeft p) (sign_left p) (fun σ => ∑ ρ,word M σ ρ)
lemma columns {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M i (p j)) = Equiv.Perm.sign p • detLike M := by
  have hs (σ : P) : (∑ ρ, word (fun i j => M i (p j)) σ ρ) = ∑ ρ,word M (σ*p⁻¹) ρ := by
    calc
      _ = ∑ ρ,word M (σ*p⁻¹) (p*ρ) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        simp [word,Equiv.Perm.mul_apply]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft p) (fun ρ => word M (σ*p⁻¹) ρ)
  unfold detLike
  simp_rw [hs]
  exact signed_reindex p (Equiv.mulRight p⁻¹) (sign_right p) (fun σ => ∑ ρ,word M σ ρ)
lemma word_comm {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (σ ρ : P) :
    word M σ ρ = (2 : ℕ) • ∏ i : Fin 3,M (σ i) i := by
  have hh : (∏ i : Fin 3,M (σ (ρ i)) (ρ i)) = ∏ i : Fin 3,M (σ i) i :=
    Equiv.prod_comp ρ (fun i => M (σ i) i)
  rw [← hh]
  simp [word,Fin.prod_univ_three,mul_assoc,two_mul]
lemma commutative {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    detLike M = 12 • M.det := by
  calc
    detLike M = ∑ σ : P,Equiv.Perm.sign σ • ((12 : ℕ) • ∏ i : Fin 3,M (σ i) i) := by
      unfold detLike
      apply Finset.sum_congr rfl
      intro σ hσ
      congr 1
      simp_rw [word_comm]
      simp [perm_card,smul_smul] <;> ring
    _ = ∑ σ : P,(12 : ℕ) • (Equiv.Perm.sign σ • ∏ i : Fin 3,M (σ i) i) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact smul_comm _ _ _
    _ = (12 : ℕ) • ∑ σ : P,Equiv.Perm.sign σ • ∏ i : Fin 3,M (σ i) i := by
      rw [Finset.smul_sum]
    _ = 12 • M.det := by rw [Matrix.det_apply]
lemma whole :
    (∀ (A : Type*) [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P),
      detLike (fun i j => M (p i) j) = Equiv.Perm.sign p • detLike M ∧
      detLike (fun i j => M i (p j)) = Equiv.Perm.sign p • detLike M) ∧
    (∀ (R : Type*) [CommRing R] (M : Matrix (Fin 3) (Fin 3) R),
      detLike M = 12 • M.det) := by
  exact ⟨fun _ _ M p => ⟨rows M p,columns M p⟩,fun _ _ M => commutative M⟩
end D8DetLike

theorem OMA.solution : type_of% @OMA.S_mo_418417.main := D8DetLike.whole
