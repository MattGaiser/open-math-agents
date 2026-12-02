import OMAStatements.S_arxiv_2602_07220

namespace D8SympTranslation
open OMA.S_arxiv_2602_07220
open Set MeasureTheory
variable {n : ℕ}
lemma directional_translate (K : Set (Space n)) (v u : Space n) :
    directionalWidth ((fun x => x+v) '' K) u=directionalWidth K u := by
  unfold directionalWidth
  congr 1
  ext r
  constructor
  · rintro ⟨x,⟨x0,hx,rfl⟩,y,⟨y0,hy,rfl⟩,hr⟩
    exact ⟨x0,hx,y0,hy,by simpa only [add_sub_add_right_eq_sub] using hr⟩
  · rintro ⟨x,hx,y,hy,hr⟩
    exact ⟨x+v,⟨x,hx,rfl⟩,y+v,⟨y,hy,rfl⟩,
      by simpa only [add_sub_add_right_eq_sub] using hr⟩
lemma mean_translate (K : Set (Space n)) (v : Space n) :
    meanWidth ((fun x => x+v) '' K)=meanWidth K := by
  simp only [meanWidth,directional_translate]
lemma symplectic_pretranslate (f : Space n → Space n) (hf : IsSymplectic f) (v : Space n) :
    IsSymplectic (fun x => f (x+v)) := by
  obtain ⟨hfd,⟨g,hgd,hgl,hgr⟩,hform⟩ := hf
  refine ⟨hfd.comp (ContDiff.add contDiff_id contDiff_const),⟨fun y => g y-v,ContDiff.sub hgd contDiff_const,?_,?_⟩,?_⟩
  · intro x
    change g (f (x+v))-v=x
    rw [hgl (x+v)]
    simp
  · intro y
    change f ((g y-v)+v)=y
    rw [sub_add_cancel]
    exact hgr y
  · intro x a b
    have ht : HasFDerivAt (fun x : Space n => x+v) (ContinuousLinearMap.id ℝ (Space n)) x :=
      (hasFDerivAt_id x).add_const v
    have hf' : HasFDerivAt f (fderiv ℝ f (x+v)) (x+v) :=
      (hfd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have he : fderiv ℝ (fun x => f (x+v)) x=fderiv ℝ f (x+v) := by
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def] using (hf'.comp x ht).fderiv
    rw [he]
    exact hform (x+v) a b
lemma minimal_translate (K : Set (Space n)) (hK : MinimalWidth K) (v : Space n) :
    MinimalWidth ((fun x => x+v) '' K) := by
  intro f hf
  change meanWidth ((fun x => x+v) '' K) ≤ meanWidth (f '' ((fun x => x+v) '' K))
  rw [mean_translate]
  have hh := hK (fun x => f (x+v)) (symplectic_pretranslate f hf v)
  simpa only [Set.image_image,Function.comp_def] using hh
lemma translate_ball (v : Space n) (r : ℝ) :
    (fun x => x+v) '' Metric.closedBall (0 : Space n) r=Metric.closedBall v r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  · intro hx
    refine ⟨x-v,?_,sub_add_cancel x v⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hx
end D8SympTranslation

namespace D8SympTranslation
open OMA.S_arxiv_2602_07220
open Set
variable {n : ℕ}
lemma rotate_norm (z : Fin n → ℂ) (hz : ∀ i,‖z i‖=1) (x : Space n) : ‖rotate z x‖=‖x‖ := by
  simp only [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change ‖z i*x i‖^2=‖x i‖^2
  rw [norm_mul,hz i,one_mul]
lemma toric_ball (r : ℝ) : Toric (Metric.closedBall (0 : Space n) r) := by
  intro z hz
  have hz0 (i : Fin n) : z i ≠ 0 := by
    intro he
    have hh := hz i
    rw [he,norm_zero] at hh
    norm_num at hh
  have hzi (i : Fin n) : ‖(z i)⁻¹‖=1 := by rw [norm_inv,hz i,inv_one]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [Metric.mem_closedBall,dist_zero_right,rotate_norm z hz] using hy
  · intro hx
    refine ⟨rotate (fun i => (z i)⁻¹) x,?_,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,rotate_norm _ hzi] using hx
    · ext i
      change z i*((z i)⁻¹*x i)=x i
      rw [← mul_assoc,mul_inv_cancel₀ (hz0 i),one_mul]
lemma rotate_neg (x : Space n) : rotate (fun _ => (-1:ℂ)) x= -x := by
  ext i
  change (-1:ℂ)*x i= -x i
  simp
lemma toric_neg {K : Set (Space n)} (hK : Toric K) {x : Space n} (hx : x ∈ K) : -x ∈ K := by
  have he := hK (fun _ => (-1:ℂ)) (by intro i;norm_num)
  rw [← he]
  exact ⟨x,hx,rotate_neg x⟩
lemma unitary_toric_origin {K : Set (Space n)} (hc : Convex ℝ K) (hne : K.Nonempty)
    (Q : Space n ≃ₗᵢ[ℂ] Space n) (hT : Toric (Q '' K)) : (0 : Space n) ∈ K := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,hey⟩ := toric_neg hT (Set.mem_image_of_mem Q hx)
  have he : y= -x := Q.injective (hey.trans (map_neg Q x).symm)
  have hnx : -x ∈ K := he ▸ hy
  have hh := hc hx hnx (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  simpa only [smul_neg,add_neg_cancel] using hh
end D8SympTranslation

namespace D8SympTranslation
open OMA.S_arxiv_2602_07220
open Set Metric
lemma ball_body (v : Space 1) : IsCompact (closedBall v 1) ∧
    Convex ℝ (closedBall v 1) ∧ (interior (closedBall v 1)).Nonempty := by
  refine ⟨isCompact_closedBall _ _,convex_closedBall _ _,?_⟩
  refine ⟨v,ball_subset_interior_closedBall ?_⟩
  norm_num
lemma whole : ¬(∀ (n : ℕ),0 < n → ∀ K : Set (Space n),IsCompact K → Convex ℝ K →
    (interior K).Nonempty → (MinimalWidth K ↔
      ∃ Q : Space n ≃ₗᵢ[ℂ] Space n,Toric (Q '' K))) := by
  intro hmain
  let B : Set (Space 1) := closedBall 0 1
  let v : Space 1 := WithLp.toLp 2 (fun _ => (2:ℂ))
  have hnorm : ‖v‖=2 := by norm_num [v,EuclideanSpace.norm_eq,Complex.norm_def]
  have hB := ball_body (0 : Space 1)
  have hminB : MinimalWidth B := by
    apply (hmain 1 (by norm_num) B hB.1 hB.2.1 hB.2.2).mpr
    refine ⟨LinearIsometryEquiv.refl ℂ (Space 1),?_⟩
    simpa [B] using toric_ball (n := 1) (1:ℝ)
  have hminK : MinimalWidth (closedBall v 1) := by
    simpa only [B,translate_ball] using minimal_translate B hminB v
  have hK := ball_body v
  obtain ⟨Q,hQ⟩ := (hmain 1 (by norm_num) (closedBall v 1) hK.1 hK.2.1 hK.2.2).mp hminK
  have hzero : (0 : Space 1) ∈ closedBall v 1 := unitary_toric_origin hK.2.1
    ⟨v,by norm_num⟩ Q hQ
  have hd := Metric.mem_closedBall.mp hzero
  rw [dist_zero_left,hnorm] at hd
  norm_num at hd
end D8SympTranslation

theorem OMA.disproof : ¬(type_of% @OMA.S_arxiv_2602_07220.main) := D8SympTranslation.whole
