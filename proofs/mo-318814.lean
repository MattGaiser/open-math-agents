import OMAStatements.S_mo_318814

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal MeasureTheory ProbabilityTheory
open OMA.S_mo_318814

namespace MomentCounter
universe u

lemma counter (hmain : ∀ (Ω : Type u) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F H : Filtration ℝ≥0 m) (X Y : ℝ≥0 → Ω → ℝ),
      F ≤ H → F.IsRightContinuous →
      (∀ (t : ℝ≥0) (N : Set Ω), μ N = 0 → MeasurableSet[F t] N) →
      Adapted H X → Adapted H Y →
      momentsExist μ X → momentsExist μ Y →
      (∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
        μ[powerIntegral Y s T k | F s] =ᵐ[μ] μ[powerIntegral X s T k | F s]) →
      ∀ t, X t =ᵐ[μ] Y t) : False := by
  let Ω : Type u := ULift.{u,0} Unit
  letI m : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.dirac (⟨()⟩ : Ω)
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let φ : Filtration ℝ≥0 m := ⊤
  let X : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  let Y : ℝ≥0 → Ω → ℝ := fun t _ => if t = 1 then 1 else 0
  have hrc : φ.IsRightContinuous := ⟨le_top⟩
  have hcpl : ∀ (t : ℝ≥0) (N : Set Ω), μ N = 0 → MeasurableSet[φ t] N := by
    intro t N hN
    change MeasurableSet[⊤] N
    trivial
  have hxy (k : ℕ) (ω : Ω) :
      (fun t : ℝ => (Y (Real.toNNReal t) ω)^k) =ᵐ[volume]
        (fun t : ℝ => (X (Real.toNNReal t) ω)^k) := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht
    simp [X, Y, Real.toNNReal_eq_one, ht]
  have hp (s T : ℝ≥0) (k : ℕ) : powerIntegral Y s T k = powerIntegral X s T k := by
    funext ω
    unfold powerIntegral
    exact integral_congr_ae (ae_restrict_of_ae (hxy k ω))
  have hMX : momentsExist μ X := by
    intro s T hst k
    refine ⟨Eventually.of_forall (fun ω => ?_), ?_⟩
    · change IntegrableOn (fun _ : ℝ => (0 : ℝ)^k) (Set.Icc (s : ℝ) (T : ℝ)) volume
      exact integrableOn_const (by simp [Real.volume_Icc])
    · change Integrable (fun _ : Ω => ∫ t in Set.Icc (s : ℝ) (T : ℝ), (0 : ℝ)^k) μ
      exact integrable_const _
  have hMY : momentsExist μ Y := by
    intro s T hst k
    refine ⟨Eventually.of_forall (fun ω => ?_), ?_⟩
    · have hb : IntegrableOn (fun _ : ℝ => (0 : ℝ)^k) (Set.Icc (s : ℝ) (T : ℝ)) volume :=
        integrableOn_const (by simp [Real.volume_Icc])
      exact hb.congr (ae_restrict_of_ae (hxy k ω).symm)
    · rw [hp]
      exact (hMX s T hst k).2
  have hcond : ∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
      μ[powerIntegral Y s T k | φ s] =ᵐ[μ] μ[powerIntegral X s T k | φ s] := by
    intro s T hst k
    rw [hp]
  have he := hmain Ω μ φ φ X Y le_rfl hrc hcpl
    (adapted_const' φ (fun _ : ℝ≥0 => (0 : ℝ)))
    (adapted_const' φ (fun t : ℝ≥0 => if t = 1 then (1 : ℝ) else 0))
    hMX hMY hcond (1 : ℝ≥0)
  obtain ⟨ω, hω⟩ := he.exists
  norm_num [X, Y] at hω

end MomentCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := MomentCounter.counter
