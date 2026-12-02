import OMAStatements.S_mo_271918
import Mathlib.Tactic

namespace D8MaxCells
open OMA.S_mo_271918
variable {n k m : ℕ} [NeZero k]

lemma max_eq (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ)
    (j : Fin k) (h : ∀ t, L t x ≤ L j x) : maxLinear n k L x=L j x := by
  unfold maxLinear
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ (fun t _ => h t)
  · exact Finset.le_sup' (fun t : Fin k => L t x) (Finset.mem_univ j)

lemma cover (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel := by
  classical
  have h (i : Fin m) : ∃ j : Fin k, ∀ t, L i t x ≤ L i j x := by
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image Finset.univ (fun j : Fin k => L i j x) Finset.univ_nonempty
    exact ⟨j,fun t => hm t (Finset.mem_univ t)⟩
  choose sel hsel using h
  exact ⟨sel,hsel⟩

lemma on_cell (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (σ : Fin m → Bool)
    (sel : Fin m → Fin k) (x : Fin n → ℝ) (hx : x ∈ winnerCell n k m L sel) :
    signedSum n k m L σ x=selectedLinear n k m L σ sel x := by
  change ∀ i j, L i j x ≤ L i (sel i) x at hx
  simp only [signedSum,selectedLinear,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [max_eq (L i) x (sel i) (hx i)]

lemma cone (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (sel : Fin m → Fin k)
    (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (hx : x ∈ winnerCell n k m L sel) :
    c • x ∈ winnerCell n k m L sel := by
  change ∀ i j, L i j x ≤ L i (sel i) x at hx
  change ∀ i j, L i j (c • x) ≤ L i (sel i) (c • x)
  intro i j
  simpa only [map_smul,smul_eq_mul] using mul_le_mul_of_nonneg_left (hx i j) hc

lemma solution : ∀ (n k : ℕ) [NeZero k], 0 < n →
    ∀ f : (Fin n → ℝ) → ℝ,
      (∃ (m : ℕ) (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
        (σ : Fin m → Bool), f=signedSum n k m L σ) →
      ∃ (m : ℕ) (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (σ : Fin m → Bool),
        (∀ x : Fin n → ℝ, ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel) ∧
        (∀ sel x, x ∈ winnerCell n k m L sel → f x=selectedLinear n k m L σ sel x) ∧
        (∀ sel x (c : ℝ), 0 ≤ c → x ∈ winnerCell n k m L sel → c • x ∈ winnerCell n k m L sel) ∧
        f 0=0 ∧ ∀ x c, 0 ≤ c → f (c • x)=c*f x := by
  classical
  intro n k hk hn f hf
  obtain ⟨m,L,σ,rfl⟩ := hf
  refine ⟨m,L,σ,cover L,on_cell L σ,cone L,?_,?_⟩
  · obtain ⟨sel,hsel⟩ := cover L 0
    rw [on_cell L σ sel 0 hsel]
    exact map_zero _
  · intro x c hc
    obtain ⟨sel,hsel⟩ := cover L x
    rw [on_cell L σ sel (c • x) (cone L sel x c hc hsel)]
    rw [map_smul,smul_eq_mul,← on_cell L σ sel x hsel]
end D8MaxCells


theorem OMA.solution : type_of% @OMA.S_mo_271918.main := D8MaxCells.solution
