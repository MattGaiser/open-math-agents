import OMAStatements.S_mo_314038

namespace D8Heisenberg
open OMA.S_mo_314038
abbrev SL := Matrix.SpecialLinearGroup (Fin 3) ℝ

def M (a b c : ℝ) : SL := ⟨!![1,a,c;0,1,b;0,0,1],by simp [Matrix.det_fin_three]⟩

lemma mul_M (a b c d e f : ℝ) : M a b c * M d e f=M (a+d) (b+e) (c+f+a*e) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ((M a b c : Matrix (Fin 3) (Fin 3) ℝ) * (M d e f : Matrix (Fin 3) (Fin 3) ℝ)) i j=_
  fin_cases i <;> fin_cases j <;>
    simp [M,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

lemma M_zero : M 0 0 0=1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j;fin_cases i <;> fin_cases j <;> norm_num [M,Matrix.cons_val_two]

lemma inv_M (a b c : ℝ) : (M a b c)⁻¹=M (-a) (-b) (a*b-c) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_M]
  convert M_zero using 1 <;> ring

lemma M_inG (a b c : ℝ) : InG (M a b c) := by
  norm_num [InG,M,Matrix.cons_val_two]

lemma M_inH (c : ℝ) : InH (M 0 0 c) := by
  norm_num [InH,InG,M,Matrix.cons_val_two]

lemma normal_form (g : SL) (hg : InG g) : g=M (g 0 1) (g 1 2) (g 0 2) := by
  rcases hg with ⟨h00,h11,h22,h10,h20,h21⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simpa [M,Matrix.cons_val_two] using
    (by first | assumption | rfl)

lemma central_form (h : SL) (hh : InH h) : h=M 0 0 (h 0 2) := by
  simpa only [hh.2.1,hh.2.2] using normal_form h hh.1

lemma M_coords (a b c : ℝ) : (M a b c) 0 1=a ∧ (M a b c) 1 2=b ∧ (M a b c) 0 2=c := by
  simp [M,Matrix.cons_val_two]

end D8Heisenberg
namespace D8Heisenberg
open OMA.S_mo_314038

def sectionMap (p : ℝ × ℝ) : SL := M p.1 p.2 0

lemma section_continuous : Continuous (fun p => (sectionMap p : Matrix (Fin 3) (Fin 3) ℝ)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [sectionMap,M,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.vecHead,Matrix.vecTail]
  all_goals fun_prop

lemma section_factor (g : SL) (hg : InG g) :
    ∃! p : ℝ × ℝ,∃ h,InH h ∧ g=sectionMap p*h := by
  refine ⟨(g 0 1,g 1 2),⟨M 0 0 (g 0 2),M_inH _,?_⟩,?_⟩
  · rw [sectionMap,mul_M]
    simpa only [add_zero,zero_add,mul_zero] using normal_form g hg
  · rintro p ⟨h,hh,he⟩
    have hn := central_form h hh
    have hprod : g=M p.1 p.2 (h 0 2) := by
      calc
        g = sectionMap p*h := he
        _ = sectionMap p*M 0 0 (h 0 2) := congrArg (fun z => sectionMap p*z) hn
        _ = M p.1 p.2 (h 0 2) := by rw [sectionMap,mul_M];simp
    apply Prod.ext
    · have hv := congrArg (fun z : SL => z 0 1) hprod
      simpa only [M_coords] using hv.symm
    · have hv := congrArg (fun z : SL => z 1 2) hprod
      simpa [M,Matrix.cons_val_two] using hv.symm

lemma lift_M (K : Subgroup SL) (hKG : ∀ k ∈ K,InG k)
    (hcover : ∀ g,InG g → ∃ k ∈ K,∃ h,InH h ∧ g=k*h) (a b : ℝ) :
    ∃ c : ℝ,M a b c ∈ K := by
  obtain ⟨k,hk,h,hh,he⟩ := hcover (M a b 0) (M_inG a b 0)
  have hp : M a b 0=M (k 0 1) (k 1 2) (k 0 2+h 0 2) := by
    calc
      M a b 0 = k*h := he
      _ = M (k 0 1) (k 1 2) (k 0 2)*M 0 0 (h 0 2) :=
        congrArg₂ (fun x y : SL => x*y) (normal_form k (hKG k hk)) (central_form h hh)
      _ = _ := by rw [mul_M];simp
  have ha : k 0 1=a := by
    have hv := congrArg (fun z : SL => z 0 1) hp
    simpa [M,Matrix.cons_val_two] using hv.symm
  have hb : k 1 2=b := by
    have hv := congrArg (fun z : SL => z 1 2) hp
    simpa [M,Matrix.cons_val_two] using hv.symm
  have hn : k=M a b (k 0 2) := by
    simpa only [ha,hb] using normal_form k (hKG k hk)
  exact ⟨k 0 2,hn ▸ hk⟩

lemma no_complement : ¬ ∃ K : Subgroup SL,
    (∀ k ∈ K,InG k) ∧ (∀ k ∈ K,InH k → k=1) ∧
      ∀ g,InG g → ∃ k ∈ K,∃ h,InH h ∧ g=k*h := by
  rintro ⟨K,hKG,hKH,hcover⟩
  obtain ⟨u,hu⟩ := lift_M K hKG hcover 1 0
  obtain ⟨v,hv⟩ := lift_M K hKG hcover 0 1
  let c : SL := M 1 0 u*M 0 1 v*(M 0 1 v*M 1 0 u)⁻¹
  have hcK : c ∈ K := K.mul_mem (K.mul_mem hu hv) (K.inv_mem (K.mul_mem hv hu))
  have hcf : c=M 0 0 1 := by
    dsimp [c]
    rw [mul_M,mul_M,inv_M,mul_M]
    congr 1 <;> ring
  have hcH : InH c := by rw [hcf];exact M_inH 1
  have he : M 0 0 1=1 := hcf.symm.trans (hKH c hcK hcH)
  have hentry := congrArg (fun z : SL => z 0 2) he
  norm_num [M,Matrix.cons_val_two] at hentry
  change (1 : ℝ)=0 at hentry
  norm_num at hentry

lemma whole :
    (∃ s : ℝ × ℝ → SL,Continuous (fun p => (s p : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (∀ p,InG (s p)) ∧ ∀ g,InG g → ∃! p : ℝ × ℝ,∃ h,InH h ∧ g=s p*h) ∧
    ¬ ∃ K : Subgroup SL,(∀ k ∈ K,InG k) ∧ (∀ k ∈ K,InH k → k=1) ∧
      ∀ g,InG g → ∃ k ∈ K,∃ h,InH h ∧ g=k*h :=
  ⟨⟨sectionMap,section_continuous,fun p => M_inG p.1 p.2 0,section_factor⟩,no_complement⟩

end D8Heisenberg

theorem OMA.solution : type_of% @OMA.S_mo_314038.main := D8Heisenberg.whole
