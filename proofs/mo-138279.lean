import OMAStatements.S_mo_138279
open Filter Topology
namespace D8StarPoint
open OMA.S_mo_138279
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def radial (b : E) (q : unitInterval × E) : E :=
  b + max (1 - (q.1 : ℝ) / ‖q.2 - b‖) 0 • (q.2 - b)
lemma coeff_nonneg (b : E) (t : unitInterval) (y : E) :
    0 ≤ max (1 - (t : ℝ) / ‖y - b‖) 0 := le_max_right _ _
lemma coeff_le (b : E) (t : unitInterval) (y : E) :
    max (1 - (t : ℝ) / ‖y - b‖) 0 ≤ 1 := by
  apply max_le
  · exact sub_le_self 1 (div_nonneg t.property.1 (norm_nonneg _))
  · norm_num
lemma radial_norm (b : E) (t : unitInterval) (y : E) :
    ‖radial b (t,y) - b‖ ≤ ‖y - b‖ := by
  simp only [radial,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (coeff_nonneg b t y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_le b t y)
lemma radial_zero (b y : E) : radial b (0,y) = y := by simp [radial]
lemma radial_base (b : E) (t : unitInterval) : radial b (t,b) = b := by simp [radial]
lemma radial_boundary (b y : E) (t : unitInterval) (ht : (t : ℝ) = ‖y-b‖) :
    radial b (t,y) = b := by
  by_cases hy : y=b
  · subst y; exact radial_base b t
  · have hn : ‖y-b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    simp [radial,ht,hn]
lemma radial_continuous (b : E) : Continuous (radial b) := by
  have ht : Continuous (fun q : unitInterval × E => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hyc : Continuous (fun q : unitInterval × E => q.2-b) :=
    continuous_snd.sub continuous_const
  rw [continuous_iff_continuousAt]
  rintro ⟨t,y⟩
  by_cases hy : y=b
  · subst y
    have hr : Tendsto (fun q : unitInterval × E => ‖q.2-b‖)
        (𝓝 (t,b)) (𝓝 ‖b-b‖) := hyc.norm.continuousAt
    have hz : Tendsto (fun q : unitInterval × E => radial b q-b) (𝓝 (t,b)) (𝓝 0) :=
      squeeze_zero_norm (fun q => radial_norm b q.1 q.2) (by simpa only [sub_self,norm_zero] using hr)
    change Tendsto (radial b) (𝓝 (t,b)) (𝓝 (radial b (t,b)))
    rw [radial_base]
    simpa only [zero_add,sub_add_cancel] using hz.add_const b
  · have hn : ‖y-b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    change ContinuousAt (fun q : unitInterval × E =>
      b + max (1 - (q.1 : ℝ) / ‖q.2-b‖) 0 • (q.2-b)) (t,y)
    exact continuousAt_const.add
      (((continuousAt_const.sub (ht.continuousAt.div hyc.norm.continuousAt hn)).max
        continuousAt_const).smul hyc.continuousAt)

noncomputable def delay (b : E) (q : unitInterval × E) : unitInterval :=
  ⟨max ((q.1 : ℝ)-‖q.2-b‖) 0,le_max_right _ _,
    max_le (le_trans (sub_le_self _ (norm_nonneg _)) q.1.property.2) (by norm_num)⟩
lemma delay_continuous (b : E) : Continuous (delay b) := by
  exact (((continuous_subtype_val.comp continuous_fst).sub
    (continuous_snd.sub continuous_const).norm).max continuous_const).subtype_mk _
lemma delay_boundary (b y : E) (t : unitInterval) (ht : (t : ℝ)=‖y-b‖) :
    delay b (t,y)=0 := by apply Subtype.ext; simp [delay,ht]
lemma delay_base (b : E) (t : unitInterval) : delay b (t,b)=t := by
  apply Subtype.ext
  simp [delay,max_eq_left t.property.1]
lemma star_well_pointed (s : Set E) (b : s) (hs : StarConvex ℝ (b : E) s) :
    WellPointed b := by
  classical
  intro Z _ f p hf hp h0
  let H : unitInterval × s → s := fun q =>
    ⟨radial (b : E) (q.1,(q.2 : E)),
      hs.add_smul_sub_mem q.2.property (coeff_nonneg _ _ _) (coeff_le _ _ _)⟩
  have hm : Continuous (fun q : unitInterval × s => (q.1,(q.2 : E))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hH : Continuous H := ((radial_continuous (b : E)).comp hm).subtype_mk _
  let F : unitInterval × s → Z := fun q =>
    if (q.1 : ℝ) ≤ ‖(q.2 : E)-(b : E)‖ then f (H q)
    else p (delay (b : E) (q.1,(q.2 : E)))
  have hF : Continuous F := by
    apply (hf.comp hH).if_le (hp.comp ((delay_continuous (b : E)).comp hm))
      (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd |>.sub continuous_const |>.norm)
    intro q hq
    have hHb : H q=b := Subtype.ext (radial_boundary (b : E) (q.2 : E) q.1 hq)
    have hd : delay (b : E) (q.1,(q.2 : E))=0 := delay_boundary _ _ _ hq
    change f (H q)=p (delay (b : E) (q.1,(q.2 : E)))
    rw [hHb,hd,h0]
  refine ⟨F,hF,?_,?_⟩
  · intro y
    change (if (0 : ℝ) ≤ ‖(y : E)-(b : E)‖ then f (H (0,y)) else _) = f y
    rw [if_pos (norm_nonneg _)]
    have hHy : H (0,y)=y := Subtype.ext (radial_zero (b : E) (y : E))
    rw [hHy]
  · intro t
    change (if (t : ℝ) ≤ ‖(b : E)-(b : E)‖ then f (H (t,b))
      else p (delay (b : E) (t,(b : E))))=p t
    simp only [sub_self,norm_zero]
    split_ifs with ht
    · have htz : t=0 := Subtype.ext (le_antisymm ht t.property.1)
      subst t
      have hHb : H (0,b)=b := Subtype.ext (radial_base (b : E) 0)
      rw [hHb,h0]
    · rw [delay_base]
lemma transport {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    (e : Y ≃ₜ W) (b : Y) (hW : WellPointed (e b)) : WellPointed b := by
  intro Z _ f p hf hp h0
  obtain ⟨F,hF,hF0,hFb⟩ := hW Z (fun w => f (e.symm w)) p
    (hf.comp e.symm.continuous) hp (by simpa using h0)
  refine ⟨fun q => F (q.1,e q.2),
    hF.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)),?_,?_⟩
  · intro y
    simpa using hF0 (e y)
  · intro t
    exact hFb t
lemma whole : ∀ (X E : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (e : OnePoint X ≃ₜ s),
    StarConvex ℝ (e OnePoint.infty).val s → WellPointed (OnePoint.infty : OnePoint X) := by
  intro X E _ _ _ _ _ s e hs
  exact transport e OnePoint.infty (star_well_pointed s (e OnePoint.infty) hs)
end D8StarPoint

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := D8StarPoint.whole
