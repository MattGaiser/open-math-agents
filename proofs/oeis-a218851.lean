import OMAStatements.S_oeis_a218851

open Set Filter
open scoped Topology
open OMA.S_oeis_a218851
namespace D7Gap

noncomputable def q : ℝ := (2*Real.sin (1/2))⁻¹
noncomputable def delta : ℝ := 2*(1-Real.cos (1/2))
noncomputable def height (x : ℝ) : ℝ := (x+q*Real.sin x)*Real.log x

lemma half_sin_pos : 0 < Real.sin (1/2 : ℝ) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

lemma half_cos_pos : 0 < Real.cos (1/2 : ℝ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

lemma delta_pos : 0 < delta := by
  have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1/2)
    (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num)
  rw [Real.cos_zero] at hh
  unfold delta
  linarith

lemma coef_lower (x : ℝ) : delta ≤ 2+q*(Real.sin (x+2)-Real.sin x) := by
  have he : q*(Real.sin (x+2)-Real.sin x) = 2*Real.cos (1/2)*Real.cos (x+1) := by
    rw [Real.sin_sub_sin,
      show ((x+2)-x)/2 = 1 by ring,
      show ((x+2)+x)/2 = x+1 by ring]
    have hs : Real.sin (1:ℝ) = 2*Real.sin (1/2)*Real.cos (1/2) := by
      convert! Real.sin_two_mul (1/2:ℝ) using 1 <;> norm_num
    rw [hs]
    unfold q
    rw [mul_inv_rev]
    calc
      _ = (2*Real.cos (1/2)*Real.cos (x+1)) *
          (Real.sin (1/2)*(Real.sin (1/2))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ half_sin_pos.ne', mul_one]
  rw [he]
  have hcos := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (x+1)) half_cos_pos.le
  unfold delta
  nlinarith

lemma gap_lower (x : ℝ) (hx : 1 ≤ x) (hq : q ≤ x+2) :
    delta*Real.log x ≤ height (x+2)-height x := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 ≤ q := by unfold q; exact inv_nonneg.mpr (by linarith [half_sin_pos])
  have hs := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (x+2)) hq0
  have ha : 0 ≤ x+2+q*Real.sin (x+2) := by nlinarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hld : 0 ≤ Real.log (x+2)-Real.log x :=
    sub_nonneg.mpr (Real.log_le_log hx0 (by linarith))
  have hp := mul_nonneg ha hld
  have hc := mul_le_mul_of_nonneg_right (coef_lower x) hl
  have he : height (x+2)-height x =
      (x+2+q*Real.sin (x+2))*(Real.log (x+2)-Real.log x) +
      (2+q*(Real.sin (x+2)-Real.sin x))*Real.log x := by unfold height; ring
  rw [he]
  linarith

lemma gap_tends : Tendsto (fun n : ℕ => height ((n:ℝ)+2)-height n) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => delta*Real.log (n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop delta_pos (Real.tendsto_log_atTop.comp hnat)
  apply tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [hnat.eventually_ge_atTop 1, hnat.eventually_ge_atTop q] with n hn hq
  exact gap_lower n hn (by linarith)

lemma seq_eq (n : ℕ) : OMA.S_oeis_a218851.sequence n = 2*Int.floor (height (n:ℝ))+1 := by
  unfold OMA.S_oeis_a218851.sequence height q
  congr 2
  ring

lemma whole : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  let b : Fin 2 → ℕ := fun i => 2*i.val+1
  have hb : StrictMono b := by
    intro i j hij
    dsimp only [b]
    have hv : i.val < j.val := hij
    omega
  have hbpos (i : Fin 2) : 0 < b i := by dsimp only [b]; omega
  have hi := h 2 b (by norm_num) hb hbpos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (gap_tends.eventually_ge_atTop 4)
  have hf : {n : ℕ | 1 ≤ n ∧ ∀ i : Fin 2,
      OMA.S_oeis_a218851.sequence (n+(i.val+1)) = OMA.S_oeis_a218851.sequence n+2*(b i : ℤ)}.Finite := by
    apply (Set.finite_Iio N).subset
    intro n hn
    change n < N
    by_contra hnN
    have hlarge := hN n (by omega)
    have he : OMA.S_oeis_a218851.sequence (n+2) = OMA.S_oeis_a218851.sequence n+6 := by simpa [b] using hn.2 (1 : Fin 2)
    rw [seq_eq,seq_eq] at he
    have hfloor : Int.floor (height (((n+2:ℕ):ℝ))) = Int.floor (height (n:ℝ))+3 := by omega
    have hfloorR : (Int.floor (height ((n:ℝ)+2)):ℝ) =
        (Int.floor (height (n:ℝ)):ℝ)+3 := by
      exact_mod_cast (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hfloor)
    have hl := Int.floor_le (height (n:ℝ))
    have hu := Int.lt_floor_add_one (height ((n:ℝ)+2))
    linarith
  exact hi hf

end D7Gap

theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := D7Gap.whole
