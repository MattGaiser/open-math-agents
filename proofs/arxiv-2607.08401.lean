import OMAStatements.S_arxiv_2607_08401

open MeasureTheory Filter Set OMA.S_arxiv_2607_08401
open scoped ENNReal BigOperators Topology

namespace KdvPhase

theorem vanishing_test {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (hc : HasCompactSupport ψ) :
    ψ = 0 := by
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hc.ne_univ
  exact hψ.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const
    (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem weak_of_mem {k : ℕ} {f : ℝ → ℝ} {g : Fin (k+1) → ℝ → ℝ}
    (h₀ : g 0 = f) (hg : ∀ j, MemLp (g j) 2 volume) : WeakDerivatives k f g := by
  refine ⟨h₀,hg,?_⟩
  intro j ψ hψ hc
  rw [vanishing_test hψ hc]
  simp

theorem deriv_mem_top {w : ℝ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hw : ContDiff ℝ ⊤ w) (hp : Function.Periodic w ℓ) :
    MemLp (deriv w) ⊤ volume := by
  have hd : Continuous (deriv w) := hw.continuous_deriv (by decide)
  have hp' : Function.Periodic (deriv w) ℓ := by
    intro x
    rw [← deriv_comp_add_const]
    exact congrArg (fun f : ℝ → ℝ => deriv f x) (funext hp)
  obtain ⟨C,hC⟩ := (hp'.isBounded_of_continuous hℓ.ne' hd).exists_norm_le
  exact memLp_top_of_bound hd.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ ⟨x,rfl⟩)

noncomputable def stationary (v w : ℝ → ℝ) (j : Fin 4) : ℝ → ℝ :=
  if j = 0 then v else if j = 3 then fun x => -(v x * deriv w x) else 0

theorem stationary_solution {v w : ℝ → ℝ} {c : ℝ}
    (hv : MemLp v 2 volume) (hw : MemLp (deriv w) ⊤ volume) :
    MovingSolution c w (fun _ => stationary v w) := by
  have hprod : MemLp (fun x => -(v x * deriv w x)) 2 volume := (hw.mul' hv).neg
  refine ⟨?_,?_,?_⟩
  · intro t ht
    apply weak_of_mem rfl
    intro j
    fin_cases j <;> simp [stationary,hv,hprod,MemLp.zero]
  · intro j t ht
    simpa only [sub_self,eLpNorm_zero] using
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := 𝓝[Ici 0] t))
  · intro t ht
    simp [stationary]
    exact tendsto_const_nhds

noncomputable def filled {k : ℕ} (f : ℝ → ℝ) (j : Fin (k+1)) : ℝ → ℝ :=
  if j = 0 then f else 0

theorem weak_filled (k : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    WeakDerivatives k f (filled f) := by
  apply weak_of_mem (by simp [filled])
  intro j
  by_cases hj : j = 0 <;> simp [filled,hj,hf,MemLp.zero]

theorem norm_filled (k : ℕ) (f : ℝ → ℝ) :
    sobolevNorm (filled (k := k) f) = Real.sqrt (∫ x, f x ^ 2) := by
  classical
  unfold sobolevNorm
  rw [Fin.sum_univ_succ]
  simp [filled]

theorem norm_zero (k : ℕ) : sobolevNorm (k := k) (fun _ => 0) = 0 := by
  simp [sobolevNorm]

theorem initial_bound {v : ℝ → ℝ} {g₀ : Fin 4 → ℝ → ℝ}
    (h : WeakDerivatives 3 v g₀) :
    Real.sqrt (∫ x, v x ^ 2) ≤ sobolevNorm (fun j : Fin 3 => g₀ j.castSucc) := by
  apply Real.sqrt_le_sqrt
  rw [← h.1]
  exact Finset.single_le_sum
    (f := fun j : Fin 3 => ∫ x, g₀ j.castSucc x ^ 2)
    (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ 0)

end KdvPhase

open KdvPhase

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08401.main := by
  intro w c ℓ a hℓ hw hp _ _ k
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro v g₀ h E₀ _
  have hv : MemLp v 2 volume := h.1 ▸ h.2.1 0
  refine ⟨fun _ => stationary v w,fun _ => 0,?_,stationary_solution hv (deriv_mem_top hℓ hw hp),
    contDiffOn_const,?_⟩
  · exact Eventually.of_forall fun _ => rfl
  · intro t ht
    dsimp only
    let f : ℝ → ℝ := fun x => v (x - c * t)
    have hf : MemLp f 2 volume := by
      simpa [f,Function.comp_def,sub_eq_add_neg] using
        hv.comp_measurePreserving (measurePreserving_add_right volume (-(c*t)))
    refine ⟨filled f,fun _ => 0,fun _ => 0,?_,?_,?_,MemLp.zero,?_⟩
    · simpa [stationary,f] using weak_filled 2 hf
    · apply weak_of_mem _ (fun _ => MemLp.zero)
      funext y
      simp
    · apply weak_of_mem _ (fun _ => MemLp.zero)
      funext y
      simp
    · rw [norm_filled,KdvPhase.norm_zero]
      simpa [f,integral_sub_right_eq_self (fun x => v x ^ 2) (c * t)] using
        initial_bound h
