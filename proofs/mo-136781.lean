import OMAStatements.S_mo_136781

namespace D8RatioOptimizer
open OMA.S_mo_136781

lemma support_bound (A B X Y γ : ℝ) (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hscore : X/Y^γ ≤ A/B^γ) :
    X ≤ A+(A*γ/B)*(Y-B) := by
  have hpB : 0 < B^γ := Real.rpow_pos_of_pos hB γ
  have hpY : 0 < Y^γ := Real.rpow_pos_of_pos hY γ
  have hc : X*B^γ ≤ A*Y^γ := (div_le_div_iff₀ hpY hpB).mp hscore
  have hs : -1 ≤ Y/B-1 := by have := div_nonneg hY.le hB.le;linarith
  have hbernoulli := rpow_one_add_le_one_add_mul_self hs hγ0 hγ1
  have hpow : Y^γ/B^γ ≤ 1+γ*(Y/B-1) := by
    simpa only [show 1+(Y/B-1)=Y/B by ring,Real.div_rpow hY.le hB.le] using hbernoulli
  calc
    X ≤ A*Y^γ/B^γ := (le_div_iff₀ hpB).mpr hc
    _ = A*(Y^γ/B^γ) := by ring
    _ ≤ A*(1+γ*(Y/B-1)) := mul_le_mul_of_nonneg_left hpow hA.le
    _ = A+(A*γ/B)*(Y-B) := by field_simp [ne_of_gt hB] <;> ring

lemma whole {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ι → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ha : ∀ i,0 < a i) (hb : ∀ i,0 < b i) :
    ∃ S : Finset ι,S.Nonempty ∧
      (∀ T : Finset ι,T.Nonempty → score a b γ T ≤ score a b γ S) ∧
      ∀ i ∈ S,∀ j ∉ S,a j/b j ≤ a i/b i := by
  classical
  let C : Finset (Finset ι) := Finset.univ.filter (fun T => T.Nonempty)
  have hC : C.Nonempty := by
    let i : ι := Classical.choice inferInstance
    exact ⟨{i},by simp [C]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image C (score a b γ) hC
  have hSn : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hm (T : Finset ι) (hT : T.Nonempty) : score a b γ T ≤ score a b γ S :=
    hmax T (by simp [C,hT])
  let A : ℝ := ∑ i ∈ S,a i
  let B : ℝ := ∑ i ∈ S,b i
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hSn
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hSn
  have ht (T : Finset ι) : (∑ i ∈ T,a i) ≤ A+(A*γ/B)*((∑ i ∈ T,b i)-B) := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp only [Finset.sum_empty]
      have he : A+(A*γ/B)*(0-B)=A*(1-γ) := by field_simp [ne_of_gt hB] <;> ring
      rw [he]
      exact mul_nonneg hA.le (sub_nonneg.mpr hγ1.le)
    · exact support_bound A B _ _ γ hA hB
        (Finset.sum_pos (fun i _ => hb i) hT) hγ0.le hγ1.le (hm T hT)
  refine ⟨S,hSn,hm,?_⟩
  intro i hi j hj
  have herase := ht (S.erase i)
  have hAi : (∑ t ∈ S.erase i,a t)+a i=A := Finset.sum_erase_add S a hi
  have hBi : (∑ t ∈ S.erase i,b t)+b i=B := Finset.sum_erase_add S b hi
  rw [show (∑ t ∈ S.erase i,a t)=A-a i from (eq_sub_iff_add_eq).mpr hAi,
    show (∑ t ∈ S.erase i,b t)=B-b i from (eq_sub_iff_add_eq).mpr hBi] at herase
  have hselect : (A*γ/B)*b i ≤ a i := by nlinarith only [herase]
  have hadd := ht (insert j S)
  rw [Finset.sum_insert hj,Finset.sum_insert hj] at hadd
  have hother : a j ≤ (A*γ/B)*b j := by dsimp [A,B] at *;nlinarith [hadd]
  calc
    a j/b j ≤ A*γ/B := (div_le_iff₀ (hb j)).mpr (by nlinarith [hother])
    _ ≤ a i/b i := (le_div_iff₀ (hb i)).mpr (by nlinarith [hselect])

end D8RatioOptimizer

theorem OMA.solution : type_of% @OMA.S_mo_136781.main := D8RatioOptimizer.whole
