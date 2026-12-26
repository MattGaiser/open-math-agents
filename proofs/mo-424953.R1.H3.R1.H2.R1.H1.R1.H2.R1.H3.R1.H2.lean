import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
/-!
Use the exponential covering of the circle. A retraction of the disk gives
a continuous real-valued lift since the disk is convex. Restricting this
lift to the parametrized circle gives a periodic lift of the exponential.
Uniqueness on the connected real line forces it to be a translate of the
identity, contradicting periodicity. The planar identification uses the
orthonormal basis 1, i.
-/

open Metric

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨r,hr,hfix⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let D := closedBall (0 : E) 1
  let e := Complex.orthonormalBasisOneI.repr
  have cv : Convex ℝ D := convex_closedBall _ _
  let o : D := ⟨0,mem_closedBall_self (by norm_num)⟩
  let _ : ContractibleSpace D := cv.contractibleSpace ⟨0,o.property⟩
  let _ : LocallyPathConnectedSpace D := cv.locallyPathConnectedSpace
  let f : C(D,Circle) :=
    ⟨fun x => ⟨e.symm (r x).val, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [e.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp (r x).property⟩,
      (e.symm.continuous.comp (continuous_subtype_val.comp hr)).subtype_mk (fun x => mem_sphere_zero_iff_norm.mpr (by simp only [Function.comp_apply,e.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp (r x).property))⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (f o)
  obtain ⟨F,⟨_,hF⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f o a ha
  let p : ℝ → D := fun t => ⟨e (Circle.exp t).val, by
    rw [mem_closedBall_zero_iff,e.norm_map,Circle.norm_coe]⟩
  have cp : Continuous p :=
    (e.continuous.comp (continuous_subtype_val.comp Circle.exp.continuous)).subtype_mk (fun t => mem_closedBall_zero_iff.mpr (by rw [Function.comp_apply,e.norm_map]; exact (Circle.norm_coe (Circle.exp t)).le))
  have fixed (t : ℝ) : f (p t) = Circle.exp t := by
    apply Circle.ext
    change e.symm (r (p t)).val = _
    rw [hfix _ (by change ‖e (Circle.exp t).val‖ = 1; rw [e.norm_map,Circle.norm_coe])]
    exact e.symm_apply_apply _
  let g := fun t => F (p t)
  have lift (t : ℝ) : Circle.exp (g t) = Circle.exp t :=
    (congrFun hF (p t)).trans (fixed t)
  have eq : g = fun t => t + g 0 := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (F.continuous.comp cp) (continuous_id.add continuous_const) _ 0
    · simp
    · funext t
      change Circle.exp (g t) = Circle.exp (t + g 0)
      rw [lift,Circle.exp_add,lift,Circle.exp_zero,mul_one]
  have ep : p (2*Real.pi) = p 0 := by
    apply Subtype.ext
    change e (Circle.exp (2*Real.pi)).val = e (Circle.exp 0).val
    rw [Circle.exp_two_pi,Circle.exp_zero]
  have h : g (2*Real.pi) = g 0 := congrArg F ep
  rw [eq] at h
  linarith [Real.pi_pos]
