import OMAStatements.S_mo_403778
import Mathlib
open OMA.S_mo_403778

namespace D8Tetra
open scoped BigOperators

lemma positive_small (a : Fin 4 → ℝ) (hz : ∑ i,a i=0)
    (hlo : ∀ i,-(1/12:ℝ)≤a i) (hhi : ∀ i,a i<(1/4:ℝ)) :
    (∑ i,max (a i) 0)<(1/4:ℝ) := by
  have h0:=hlo 0; have h1:=hlo 1; have h2:=hlo 2; have h3:=hlo 3
  have k0:=hhi 0; have k1:=hhi 1; have k2:=hhi 2; have k3:=hhi 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hz ⊢
  change a 0 + (a 1 + (a 2 + a 3)) = 0 at hz
  change max (a 0) 0 + (max (a 1) 0 + (max (a 2) 0 + max (a 3) 0)) < (1/4:ℝ)
  simp only [max_def]
  split_ifs <;> linarith

lemma balanced_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ι → E)
    (ha : ∑ i,a i=0) (hd : ∀ i j,dist (v i) (v j)≤1) :
    ‖∑ i,a i • v i‖≤∑ i,max (a i) 0 := by
  let p : ι → ℝ := fun i => max (a i) 0
  let n : ι → ℝ := fun i => max (-a i) 0
  let s : ℝ := ∑ i,p i
  have hp : ∀ i,0≤p i := fun i => le_max_right _ _
  have hn : ∀ i,0≤n i := fun i => le_max_right _ _
  have hpn : ∀ i,a i=p i-n i := by
    intro i
    dsimp [p,n]
    rw [max_def,max_def]
    split_ifs <;> linarith
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => hp i)
  have hsn : ∑ i,n i= s := by
    have hh : (∑ i,p i)-(∑ i,n i)=0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [← hpn] using ha
    dsimp [s]
    linarith
  by_cases hzero : s=0
  · have hp0 : ∀ i,p i=0 := by
      intro i
      have hh : p i ≤ s := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      linarith [hp i]
    have hn0 : ∀ i,n i=0 := by
      intro i
      have hh : n i ≤ s := by
        rw [← hsn]
        exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      linarith [hn i]
    have ha0 : a=0 := funext fun i => by simpa [hp0 i,hn0 i] using hpn i
    simp [ha0,hp0]
  · have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hzero)
    have hid : (∑ i,∑ j,(p i*n j) • (v i-v j))= s • (∑ i,a i • v i) := by
      simp_rw [smul_sub,Finset.sum_sub_distrib]
      have hl : (∑ i,∑ j,(p i*n j) • v i)= s • ∑ i,p i • v i := by
        simp_rw [← Finset.sum_smul,← Finset.mul_sum,hsn,mul_comm (p _),mul_smul]
        rw [Finset.smul_sum]
      have hr : (∑ i,∑ j,(p i*n j) • v j)= s • ∑ j,n j • v j := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul,← Finset.sum_mul]
        simp only [← mul_smul,show (∑ i,p i)= s from rfl,Finset.smul_sum]
      rw [hl,hr,← smul_sub,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← sub_smul,← hpn]
    have hbound : ‖∑ i,∑ j,(p i*n j) • (v i-v j)‖ ≤ s*s := by
      calc
        _≤∑ i,‖∑ j,(p i*n j) • (v i-v j)‖ := norm_sum_le _ _
        _≤∑ i,∑ j,p i*n j := by
          apply Finset.sum_le_sum
          intro i _
          calc
            _≤∑ j,‖(p i*n j) • (v i-v j)‖ := norm_sum_le _ _
            _≤∑ j,p i*n j := by
              apply Finset.sum_le_sum
              intro j _
              rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp i) (hn j))]
              simpa only [mul_one,dist_eq_norm] using mul_le_mul_of_nonneg_left (hd i j) (mul_nonneg (hp i) (hn j))
        _= s*s := by simp_rw [← Finset.mul_sum,hsn,← Finset.sum_mul]; rfl
    rw [hid,norm_smul,Real.norm_eq_abs,abs_of_pos hpos] at hbound
    exact le_of_mul_le_mul_left hbound hpos

end D8Tetra


namespace D8Tetra
open scoped BigOperators
lemma sum_four {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) :
    (∑ i,f i)=f 0+(f 1+(f 2+f 3)) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] <;> rfl

lemma incident_estimates (v : Vertices) (hv : Function.Injective v) :
    0 < ∑ i,incident v i ∧ ∀ i,(∑ j,incident v j)/6 ≤ incident v i ∧
      incident v i < (∑ j,incident v j)/2 := by
  have h01 : 0 < dist (v 0) (v 1) := dist_pos.mpr (hv.ne (by decide))
  have h02 : 0 < dist (v 0) (v 2) := dist_pos.mpr (hv.ne (by decide))
  have h03 : 0 < dist (v 0) (v 3) := dist_pos.mpr (hv.ne (by decide))
  have h12 : 0 < dist (v 1) (v 2) := dist_pos.mpr (hv.ne (by decide))
  have h13 : 0 < dist (v 1) (v 3) := dist_pos.mpr (hv.ne (by decide))
  have h23 : 0 < dist (v 2) (v 3) := dist_pos.mpr (hv.ne (by decide))
  have t012 := dist_triangle (v 0) (v 1) (v 2)
  have t021 := dist_triangle (v 0) (v 2) (v 1)
  have t102 := dist_triangle (v 1) (v 0) (v 2)
  have t013 := dist_triangle (v 0) (v 1) (v 3)
  have t031 := dist_triangle (v 0) (v 3) (v 1)
  have t103 := dist_triangle (v 1) (v 0) (v 3)
  have t023 := dist_triangle (v 0) (v 2) (v 3)
  have t032 := dist_triangle (v 0) (v 3) (v 2)
  have t203 := dist_triangle (v 2) (v 0) (v 3)
  have t123 := dist_triangle (v 1) (v 2) (v 3)
  have t132 := dist_triangle (v 1) (v 3) (v 2)
  have t213 := dist_triangle (v 2) (v 1) (v 3)
  simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
    dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)] at *
  constructor
  · simp only [incident,sum_four,add_zero,dist_self]
    simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
      dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)]
    linarith
  · intro i
    fin_cases i
    · change (∑ j,incident v j)/6 ≤ incident v 0 ∧ incident v 0 < (∑ j,incident v j)/2
      simp only [incident,sum_four,add_zero,dist_self]
      simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
        dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)]
      constructor <;> linarith
    · change (∑ j,incident v j)/6 ≤ incident v 1 ∧ incident v 1 < (∑ j,incident v j)/2
      simp only [incident,sum_four,add_zero,dist_self]
      simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
        dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)]
      constructor <;> linarith
    · change (∑ j,incident v j)/6 ≤ incident v 2 ∧ incident v 2 < (∑ j,incident v j)/2
      simp only [incident,sum_four,add_zero,dist_self]
      simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
        dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)]
      constructor <;> linarith
    · change (∑ j,incident v j)/6 ≤ incident v 3 ∧ incident v 3 < (∑ j,incident v j)/2
      simp only [incident,sum_four,add_zero,dist_self]
      simp only [dist_comm (v 1) (v 0),dist_comm (v 2) (v 0),dist_comm (v 3) (v 0),
        dist_comm (v 2) (v 1),dist_comm (v 3) (v 1),dist_comm (v 3) (v 2)]
      constructor <;> linarith

noncomputable def diameter (v : Vertices) : ℝ :=
  Finset.univ.sup' (by simp) (fun p : Fin 4 × Fin 4 => dist (v p.1) (v p.2))
lemma diameter_ge (v : Vertices) (i j : Fin 4) : dist (v i) (v j) ≤ diameter v :=
  Finset.le_sup' (fun p : Fin 4 × Fin 4 => dist (v p.1) (v p.2)) (Finset.mem_univ (i,j))
lemma diameter_attained (v : Vertices) : ∃ i j,dist (v i) (v j)=diameter v := by
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) (by simp)
    (fun p : Fin 4 × Fin 4 => dist (v p.1) (v p.2))
  exact ⟨p.1,p.2,hp.symm⟩
lemma diameter_pos (v : Vertices) (hv : Function.Injective v) : 0 < diameter v :=
  lt_of_lt_of_le (dist_pos.mpr (hv.ne (show (0:Fin 4)≠1 by decide))) (diameter_ge v 0 1)
lemma diameter_cont {f : ℝ → Vertices} (hf : ∀ i,Continuous (fun t => f t i)) :
    Continuous (fun t => diameter (f t)) := by
  apply Continuous.finset_sup'_apply
  intro p _
  exact (hf p.1).dist (hf p.2)
noncomputable def normalized (v : Vertices) : Vertices := fun i => (diameter v)⁻¹ • v i
lemma scale_nondeg (v : Vertices) (hv : nondegenerate v) (c : ℝ) (hc : c≠0) :
    nondegenerate (fun i => c • v i) := by
  dsimp [nondegenerate] at hv ⊢
  try simp only [← smul_sub,PiLp.smul_apply,smul_eq_mul]
  convert mul_ne_zero (pow_ne_zero 3 hc) hv using 1 <;> ring
lemma normalize_unit (v : Vertices) (hv : Function.Injective v) (hn : nondegenerate v) :
    unitTetrahedron (normalized v) := by
  have hp := diameter_pos v hv
  have hc : (diameter v)⁻¹≠0 := inv_ne_zero hp.ne'
  refine ⟨?_,scale_nondeg v hn _ hc,?_,?_⟩
  · intro i j hij
    exact hv ((smul_right_injective _ hc) hij)
  · intro i j
    change dist ((diameter v)⁻¹ • v i) ((diameter v)⁻¹ • v j) ≤ 1
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    calc
      _ ≤ (diameter v)⁻¹ * diameter v := mul_le_mul_of_nonneg_left (diameter_ge v i j) (inv_nonneg.mpr hp.le)
      _ = 1 := inv_mul_cancel₀ hp.ne'
  · obtain ⟨i,j,hij⟩ := diameter_attained v
    refine ⟨i,j,?_⟩
    change dist ((diameter v)⁻¹ • v i) ((diameter v)⁻¹ • v j) = 1
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hij,inv_mul_cancel₀ hp.ne']

def raw (t : ℝ) : Vertices := ![WithLp.toLp 2 ![0,0,0],
  WithLp.toLp 2 ![t,0,0],WithLp.toLp 2 ![0,t,0],WithLp.toLp 2 ![0,0,1]]
lemma raw_injective {t : ℝ} (ht : t≠0) : Function.Injective (raw t) := by
  intro i j h
  have h0 := congrArg (fun p : Point => p 0) h
  have h1 := congrArg (fun p : Point => p 1) h
  have h2 := congrArg (fun p : Point => p 2) h
  fin_cases i <;> fin_cases j <;> first | rfl | simp [raw,ht,eq_comm] at h0 h1 h2
lemma raw_nondeg {t : ℝ} (ht : t≠0) : nondegenerate (raw t) := by
  simpa [nondegenerate,raw,pow_two] using mul_ne_zero ht ht
lemma raw_cont (i : Fin 4) : Continuous (fun t => raw t i) := by
  fin_cases i <;> fun_prop [raw]

end D8Tetra

namespace D8Tetra
lemma upper_bound (v : Vertices) (hv : unitTetrahedron v) :
    dist (wireCenter v) (solidCenter v) < (1/4:ℝ) := by
  obtain ⟨hp,hb⟩ := incident_estimates v hv.1
  let S : ℝ := ∑ i,incident v i
  let w : Fin 4 → ℝ := fun i => incident v i / S
  let a : Fin 4 → ℝ := fun i => w i-(1/4:ℝ)
  have hS : 0 < S := hp
  have hw : (∑ i,w i)=1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self hS.ne'
  have hwlo : ∀ i,(1/6:ℝ) ≤ w i := by
    intro i
    apply (le_div_iff₀ hS).mpr
    have := (hb i).1
    dsimp [S] at *
    linarith
  have hwhi : ∀ i,w i < (1/2:ℝ) := by
    intro i
    apply (div_lt_iff₀ hS).mpr
    have := (hb i).2
    dsimp [S] at *
    linarith
  have ha : (∑ i,a i)=0 := by
    simp [a,Finset.sum_sub_distrib,hw]
  have hlo : ∀ i,-(1/12:ℝ)≤a i := by intro i; dsimp [a]; linarith [hwlo i]
  have hhi : ∀ i,a i<(1/4:ℝ) := by intro i; dsimp [a]; linarith [hwhi i]
  have heq : wireCenter v-solidCenter v=∑ i,a i • v i := by
    dsimp [wireCenter,solidCenter]
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [smul_smul,← sub_smul]
    congr 1
    dsimp [a,w,S]
    ring
  rw [dist_eq_norm,heq]
  exact lt_of_le_of_lt (balanced_norm a v ha hv.2.2.1) (positive_small a ha hlo hhi)
end D8Tetra

namespace D8Tetra
open Filter Topology

lemma raw_zero_dist (i j : Fin 4) : dist (raw 0 i) (raw 0 j)=
    if i=3 then (if j=3 then 0 else 1) else (if j=3 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [raw,EuclideanSpace.dist_eq,Fin.sum_univ_succ,Real.dist_eq,Fin.ext_iff]
lemma raw_zero_diameter : diameter (raw 0)=1 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro p _
    rw [raw_zero_dist]
    split_ifs <;> norm_num
  · have h:=diameter_ge (raw 0) 0 3
    simpa [raw_zero_dist,Fin.ext_iff] using h
lemma normalized_zero : normalized (raw 0)=raw 0 := by
  funext i
  simp [normalized,raw_zero_diameter]
lemma raw_zero_incident (i : Fin 4) : incident (raw 0) i = if i=3 then 3 else 1 := by
  simp only [incident,sum_four,raw_zero_dist]
  fin_cases i <;> norm_num [Fin.ext_iff]
lemma raw_zero_total : (∑ i,incident (raw 0) i)=6 := by
  norm_num [sum_four,raw_zero_incident,Fin.ext_iff]
lemma raw_zero_value : dist (wireCenter (raw 0)) (solidCenter (raw 0))=(1/4:ℝ) := by
  have hw : wireCenter (raw 0)=WithLp.toLp 2 ![0,0,(1/2:ℝ)] := by
    simp only [wireCenter,raw_zero_total,sum_four,raw_zero_incident]
    ext i
    fin_cases i <;> norm_num [Fin.ext_iff,raw,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  have hc : solidCenter (raw 0)=WithLp.toLp 2 ![0,0,(1/4:ℝ)] := by
    simp only [solidCenter,sum_four]
    ext i
    fin_cases i <;> norm_num [raw,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  rw [hw,hc,EuclideanSpace.dist_eq]
  norm_num [Fin.sum_univ_succ,Real.dist_eq]

lemma cont_sum_four {E : Type*} [NormedAddCommGroup E] (f : ℝ → Fin 4 → E)
    (hf : ∀ i,ContinuousAt (fun t=>f t i) 0) :
    ContinuousAt (fun t=>∑ i,f t i) 0 := by
  simp only [sum_four]
  exact (hf 0).add ((hf 1).add ((hf 2).add (hf 3)))
lemma centers_cont {f : ℝ → Vertices} (hf : ∀ i,ContinuousAt (fun t=>f t i) 0)
    (hs : (∑ i,incident (f 0) i)≠0) :
    ContinuousAt (fun t=>dist (wireCenter (f t)) (solidCenter (f t))) 0 := by
  have hi : ∀ i,ContinuousAt (fun t=>incident (f t) i) 0 := by
    intro i
    exact cont_sum_four _ (fun j=>(hf i).dist (hf j))
  have ht : ContinuousAt (fun t=>∑ i,incident (f t) i) 0 := cont_sum_four _ hi
  have hn : ContinuousAt (fun t=>∑ i,incident (f t) i • f t i) 0 :=
    cont_sum_four _ (fun i=>(hi i).smul (hf i))
  have hw : ContinuousAt (fun t=>wireCenter (f t)) 0 := (ht.inv₀ hs).smul hn
  have hc : ContinuousAt (fun t=>solidCenter (f t)) 0 := by
    change ContinuousAt (fun t=>(1/4:ℝ) • ∑ i,f t i) 0
    exact (show ContinuousAt (fun _ : ℝ=>(1/4:ℝ)) 0 from continuousAt_const).smul (cont_sum_four f hf)
  exact hw.dist hc

lemma sharpness (ε : ℝ) (hε : 0<ε) : ∃ v : Vertices,unitTetrahedron v ∧
    (1/4:ℝ)-ε < dist (wireCenter v) (solidCenter v) := by
  let f : ℝ → Vertices := fun t=>normalized (raw t)
  have hf : ∀ i,ContinuousAt (fun t=>f t i) 0 := by
    intro i
    have hd : ContinuousAt (fun t=>diameter (raw t)) 0 := (diameter_cont raw_cont).continuousAt
    exact (hd.inv₀ (by rw [raw_zero_diameter]; norm_num)).smul (raw_cont i).continuousAt
  have hs : (∑ i,incident (f 0) i)≠0 := by
    dsimp [f]
    rw [normalized_zero,raw_zero_total]
    norm_num
  have hF := centers_cont hf hs
  have hval : dist (wireCenter (f 0)) (solidCenter (f 0))=(1/4:ℝ) := by
    dsimp [f]
    rw [normalized_zero,raw_zero_value]
  have he : ∀ᶠ t in 𝓝 (0:ℝ),(1/4:ℝ)-ε < dist (wireCenter (f t)) (solidCenter (f t)) :=
    hF.tendsto.eventually_const_lt (by rw [hval]; linarith)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  have ht : δ/2≠0 := ne_of_gt (by linarith)
  refine ⟨f (δ/2),normalize_unit _ (raw_injective ht) (raw_nondeg ht),hh ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<δ/2)]
  linarith
lemma whole : (∀ v : Vertices,unitTetrahedron v→dist (wireCenter v) (solidCenter v)<(1/4:ℝ)) ∧
    ∀ ε : ℝ,0<ε→∃ v : Vertices,unitTetrahedron v ∧ (1/4:ℝ)-ε < dist (wireCenter v) (solidCenter v) :=
  ⟨upper_bound,sharpness⟩
end D8Tetra

theorem OMA.solution : type_of% @OMA.S_mo_403778.main := D8Tetra.whole
