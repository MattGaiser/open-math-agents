import OMAStatements.S_mo_156684

open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_156684

lemma finiteEnergy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (b : Fin n → ℂ) (x : Ω → Fin n → ℂ)
    (hInt : ∀ j k, Integrable (fun ω => x ω j * conj (x ω k)) μ)
    (hMom : ∀ j k, (∫ ω, x ω j * conj (x ω k) ∂μ) = if j = k then 1 else 0) :
    (∫ ω, ‖∑ j, b j * x ω j‖ ^ 2 ∂μ) = ∑ j, ‖b j‖ ^ 2 := by
  classical
  have hterm (j k : Fin n) : Integrable
      (fun ω => (b j * conj (b k)) * (x ω j * conj (x ω k))) μ :=
    (hInt j k).const_mul _
  have he (ω : Ω) :
      (∑ j, b j * x ω j) * conj (∑ j, b j * x ω j) =
        ∑ j, ∑ k, (b j * conj (b k)) * (x ω j * conj (x ω k)) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  have hc : (∫ ω, (∑ j, b j * x ω j) * conj (∑ j, b j * x ω j) ∂μ) =
      ∑ j, b j * conj (b j) := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hterm j k))]
    calc
      (∑ j, ∫ ω, ∑ k, (b j * conj (b k)) * (x ω j * conj (x ω k)) ∂μ) =
          ∑ j, ∑ k, (b j * conj (b k)) * (if j = k then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_finsetSum _ (fun k _ => hterm j k)]
        apply Finset.sum_congr rfl
        intro k _
        rw [integral_const_mul, hMom]
      _ = ∑ j, b j * conj (b j) := by simp
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_sum] using hc

theorem whole :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ) (x : Ω → Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ),
      iIndepFun (fun (j : Fin n) ω => x ω j) μ →
      (∀ j k, IdentDistrib (fun ω => x ω j) (fun ω => x ω k) μ μ) →
      (∀ j k, Integrable (fun ω => x ω j * conj (x ω k)) μ) →
      (∀ j k, (∫ ω, x ω j * conj (x ω k) ∂μ) = if j = k then 1 else 0) →
      ∀ i, (∫ ω, ‖((1 - G).mulVec (x ω)) i‖ ^ 2 ∂μ) =
        ∑ j, ‖(1 - G) i j‖ ^ 2 := by
  intro Ω _ μ _ n x G _ _ hInt hMom i
  exact finiteEnergy μ n (fun j => (1 - G) i j) x hInt hMom

end OMA.S_mo_156684

theorem OMA.solution : type_of% @OMA.S_mo_156684.main := OMA.S_mo_156684.whole
