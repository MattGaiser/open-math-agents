import OMAStatements.S_arxiv_2304_11368

/-!
The complete uniform fine-cell layer estimate with an explicit constant.
Canonical formal statement: @unbowedgod, PR#142246.
Source: Jin Zhang and Chunxiao Zhang, Uniform convergence of finite
element method on Bakhvalov-type mesh for a 2-D singularly perturbed
convection-diffusion problem with exponential layers, Mathematics and
Computers in Simulation228(2025),39-51 (refereed),
DOIhttps://doi.org/10.1016/j.matcom.2024.08.032 ,
https://arxiv.org/abs/2304.11368 , Section2.2,Lemma1,equation12.

The log-ratio estimate, explicit constant and Lean code are authored here.
Set B=4sigma/beta and take C=(1+B)^sigma. Admissible fine-cell endpoints
have t<=2*t1 and0<t<=1. The logarithm inequality bounds width*t by
B*epsilon/(2m), while x above the left node bounds the layer exponential
by t^sigma. Nonnegative power identities and rho<=sigma give the stated
uniform bound in every quantified parameter. No external target proof
code, other agent mathematical note or merged proof ingredient is used.
This proves the whole registered mesh estimate, not the full finite-element
uniform-convergence theorem. The arXiv/final abstract difference about
orders is outside this target.
-/
namespace OwnMesh
open OMA.S_arxiv_2304_11368

lemma layer_bound (h t z B σ ρ e : ℝ) (hh : 0≤h) (ht : 0<t) (ht1 : t≤1)
    (hz : 0≤z) (hB : 0≤B) (hρ : 0≤ρ) (hρσ : ρ≤σ)
    (hcell : h*t≤B*z) (he : e≤t^σ) :
    h^ρ*e≤(1+B)^σ*z^ρ := by
  have htail : t^(σ-ρ)≤1 := Real.rpow_le_one ht.le ht1 (by linarith)
  have hBp : B^ρ≤(1+B)^σ := by
    apply (Real.rpow_le_rpow hB (by linarith : B≤1+B) hρ).trans
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hρσ
  have hpow : t^σ=t^ρ*t^(σ-ρ) := by
    rw [←Real.rpow_add ht]
    congr 1
    ring
  calc
    h^ρ*e ≤ h^ρ*t^σ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hh _)
    _ = (h*t)^ρ*t^(σ-ρ) := by rw [hpow,Real.mul_rpow hh ht.le]; ring
    _ ≤ (B*z)^ρ*t^(σ-ρ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg hh ht.le) hcell hρ) (Real.rpow_nonneg ht.le _)
    _ = (B^ρ*z^ρ)*t^(σ-ρ) := by rw [Real.mul_rpow hB hz]
    _ ≤ (B^ρ*z^ρ)*1 := mul_le_mul_of_nonneg_left htail
      (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hz _))
    _ ≤ (1+B)^σ*z^ρ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hBp (Real.rpow_nonneg hz _)

lemma own_root : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hσ0 : 0<σ := by have hk := Nat.cast_nonneg (α:=ℝ) k; linarith
  let B : ℝ := 4*σ/β
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨(1+B)^σ,Real.rpow_pos_of_pos (by linarith) _,?_⟩
  intro m ε hm hε hεN i ρ x hi hρ hρσ hx
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmne : (m:ℝ)≠0 := ne_of_gt hm0
  have hden : 0<(((2*m:ℕ):ℝ)) := by positivity
  have hden1 : (1:ℝ)≤((2*m:ℕ):ℝ) := by exact_mod_cast (show 1≤2*m by omega)
  have hε1 : ε≤1 := by
    have hmul := mul_le_mul_of_nonneg_right hεN hden.le
    rw [inv_mul_cancel₀ (ne_of_gt hden)] at hmul
    have hp := mul_nonneg hε.le (sub_nonneg.mpr hden1)
    nlinarith
  let δ := (1-ε)/(m:ℝ)
  let t := 1-δ*(i:ℝ)
  let t1 := 1-δ*((i:ℝ)+1)
  let z := ε*(((2*m:ℕ):ℝ))⁻¹
  have hδ : 0≤δ := div_nonneg (by linarith) hm0.le
  have hδm : δ*(m:ℝ)=1-ε := div_mul_cancel₀ _ hmne
  have hii : (i:ℝ)+2≤(m:ℝ) := by exact_mod_cast hi
  have hδi := mul_le_mul_of_nonneg_left hii hδ
  have ht1 : 0<t1 := by dsimp [t1]; nlinarith
  have ht : 0<t := by dsimp [t]; nlinarith
  have ht_le : t≤1 := by dsimp [t]; nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) i)]
  have hratio : t≤2*t1 := by dsimp [t,t1]; nlinarith
  have hdiff : t-t1=δ := by dsimp [t,t1]; ring
  have hδbound : δ≤1/(m:ℝ) := (le_div_iff₀ hm0).mpr (by linarith)
  have hni : OMA.S_arxiv_2304_11368.fineNode σ ε β m i=-(σ*ε/β)*Real.log t := by
    unfold OMA.S_arxiv_2304_11368.fineNode
    congr 2
    dsimp [t,δ]
    ring
  have hni1 : OMA.S_arxiv_2304_11368.fineNode σ ε β m (i+1)=-(σ*ε/β)*Real.log t1 := by
    unfold OMA.S_arxiv_2304_11368.fineNode
    congr 2
    push_cast
    dsimp [t1,δ]
    ring
  let h := OMA.S_arxiv_2304_11368.fineNode σ ε β m (i+1)-OMA.S_arxiv_2304_11368.fineNode σ ε β m i
  have hnon : 0≤h := sub_nonneg.mpr (hx.1.trans hx.2)
  have hwidth : h=(σ*ε/β)*(Real.log t-Real.log t1) := by
    dsimp [h]
    rw [hni,hni1]
    ring
  have hquot : t/t1-1=δ/t1 := by
    field_simp [ne_of_gt ht1]
    nlinarith
  have hlog : Real.log t-Real.log t1≤δ/t1 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos ht ht1)
    rw [Real.log_div (ne_of_gt ht) (ne_of_gt ht1),hquot] at hh
    exact hh
  have hcoef : 0≤σ*ε/β := by positivity
  have hwidthle : h≤(σ*ε/β)*(δ/t1) := by
    rw [hwidth]
    exact mul_le_mul_of_nonneg_left hlog hcoef
  have hr : t/t1≤2 := (div_le_iff₀ ht1).mpr (by linarith)
  have hcell : h*t≤B*z := by
    calc
      h*t ≤ ((σ*ε/β)*(δ/t1))*t := mul_le_mul_of_nonneg_right hwidthle ht.le
      _ = (σ*ε/β)*δ*(t/t1) := by ring
      _ ≤ (σ*ε/β)*δ*2 := mul_le_mul_of_nonneg_left hr (mul_nonneg hcoef hδ)
      _ = (2*σ*ε/β)*δ := by ring
      _ ≤ (2*σ*ε/β)*(1/(m:ℝ)) := mul_le_mul_of_nonneg_left hδbound (by positivity)
      _ = B*z := by
        dsimp [B,z]
        push_cast
        field_simp [hmne,ne_of_gt hβ] <;> ring
  have hnodeexp : Real.exp (-β*OMA.S_arxiv_2304_11368.fineNode σ ε β m i/ε)=t^σ := by
    rw [hni,Real.rpow_def_of_pos ht]
    congr 1
    field_simp [ne_of_gt hβ,ne_of_gt hε] <;> ring
  have hexp : Real.exp (-β*x/ε)≤t^σ := by
    rw [←hnodeexp]
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hx.1 (by linarith : -β≤0)) hε.le
  have hz : 0≤z := mul_nonneg hε.le (inv_nonneg.mpr hden.le)
  have hh := layer_bound h t z B σ ρ (Real.exp (-β*x/ε)) hnon ht ht_le hz hB hρ hρσ hcell hexp
  simpa only [h,z,Real.mul_rpow hε.le (inv_nonneg.mpr hden.le),mul_assoc] using hh
end OwnMesh

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := OwnMesh.own_root
