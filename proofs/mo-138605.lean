import OMAStatements.S_mo_138605
open MeasureTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace D7Mart138605

noncomputable def μ : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

lemma singleton_mass (b : Bool) : μ {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [μ, PMF.toMeasure_uniformOfFintype_apply]

lemma integral_bool (f : Bool → ℝ) : ∫ b, f b ∂μ = (f false + f true) / 2 := by
  rw [integral_fintype (Integrable.of_finite : Integrable f μ)]
  simp only [measureReal_def, singleton_mass, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, Fintype.sum_bool]
  ring

noncomputable def F : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n < 3 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hj : j < 3
    · have hi : i < 3 := lt_of_le_of_lt hij hj
      simp [hi, hj]
    · simp only [hj, ↓reduceIte]
      split_ifs
      · exact bot_le
      · exact le_rfl
  le' := by
    intro i
    split_ifs
    · exact bot_le
    · exact le_rfl

def Z (b : Bool) : ℝ := if b then 1 else -1
noncomputable def Y (n : ℕ) : Bool → ℝ := μ[Z | F n]

lemma Y_two : Y 2 = 0 := by
  funext b
  simp [Y, F, condExp_bot, integral_bool, Z, Pi.zero_apply]

lemma Y_three : Y 3 = Z := by
  simp only [Y, F, Nat.lt_irrefl, ↓reduceIte]
  exact condExp_of_stronglyMeasurable le_rfl (.of_discrete) .of_finite

lemma ce_win : μ[({true} : Set Bool).indicator Z | F 1] = fun _ => (1 / 2 : ℝ) := by
  simp [F, condExp_bot, integral_bool, Z]

lemma fails : ¬ (∀ {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (Y : ℕ → Ω → ℝ), Supermartingale Y F μ →
    ∀ (t : ℕ) (S T : Ω → WithTop ℕ) (A : Set Ω),
    0 < t → IsStoppingTime F S → IsStoppingTime F T →
    (∀ ω, (t : WithTop ℕ) < S ω ∧ (t : WithTop ℕ) < T ω) →
    (∀ ω, S ω < ⊤ ∧ T ω < ⊤) →
    MeasurableSet A → (∀ ω ∈ A, S ω < T ω) →
    Integrable (stoppedValue Y S) μ → Integrable (stoppedValue Y T) μ →
    μ[A.indicator (stoppedValue Y T) | F t] ≤ᵐ[μ]
      μ[A.indicator (stoppedValue Y S) | F t]) := by
  intro h
  have hm : Supermartingale Y F μ := (martingale_condExp Z F μ).supermartingale
  have bad := h μ F Y hm 1 (fun _ => (2 : WithTop ℕ)) (fun _ => (3 : WithTop ℕ))
    {true} (by norm_num) (isStoppingTime_const F 2) (isStoppingTime_const F 3)
    (by intro b; norm_num) (by intro b; exact ⟨WithTop.coe_lt_top 2, WithTop.coe_lt_top 3⟩) (by measurability)
    (by intro b hb; norm_num) Integrable.of_finite Integrable.of_finite
  change μ[({true} : Set Bool).indicator (Y 3) | F 1] ≤ᵐ[μ]
    μ[({true} : Set Bool).indicator (Y 2) | F 1] at bad
  rw [Y_two, Y_three, Set.indicator_zero', condExp_zero, ce_win] at bad
  obtain ⟨b, hb⟩ := bad.exists
  norm_num at hb

end D7Mart138605

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138605.main) := D7Mart138605.fails
