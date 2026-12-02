import OMAStatements.S_arxiv_2206_10180

/-!
Independent Euler/log-Gamma finite-product proof of the registered known Theorem8.
Credits: @ignaciobernardo statement #129136; Bernard, Müller and Oesting,
Lp-norm spherical copulas, J. Multivariate Anal.201(2024)105262,
DOI10.1016/j.jmva.2023.105262. See PR body for scope and other credits.
-/
open Set Filter Real
open scoped Topology
noncomputable section
namespace Gamma220610180

def fac (k x : ℝ) : ℝ := (x+k)*(3*x+k)/(2*x+k)^2
def logFac (k x : ℝ) : ℝ := Real.log (x+k)+Real.log (3*x+k)-2*Real.log (2*x+k)
def logRatio (x : ℝ) : ℝ :=
  2*Real.log (Real.Gamma (2*x))-Real.log (Real.Gamma x)-Real.log (Real.Gamma (3*x))
def ratio (x : ℝ) : ℝ := Real.Gamma (2*x)^2/(Real.Gamma x*Real.Gamma (3*x))
def approx (x : ℝ) (n : ℕ) : ℝ :=
  2*Real.BohrMollerup.logGammaSeq (2*x) n-Real.BohrMollerup.logGammaSeq x n-
    Real.BohrMollerup.logGammaSeq (3*x) n

lemma fac_pos {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x) : 0 < fac k x := by
  unfold fac
  exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))

lemma fac_identity {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x) :
    fac k x=1-(x/(2*x+k))^2 := by
  have hn : 2*x+k ≠ 0 := (show 0 < 2*x+k by linarith).ne'
  unfold fac
  field_simp [hn]
  <;> ring

lemma fac_antitone {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hxy : x ≤ y) :
    fac k y ≤ fac k x := by
  have hy : 0 < y := hx.trans_le hxy
  have hdx : 0 < 2*x+k := by linarith
  have hdy : 0 < 2*y+k := by linarith
  have hr : x/(2*x+k) ≤ y/(2*y+k) :=
    (div_le_div_iff₀ hdx hdy).mpr (by nlinarith [mul_nonneg hk (sub_nonneg.mpr hxy)])
  have hr0 : 0 ≤ x/(2*x+k) := div_nonneg hx.le hdx.le
  rw [fac_identity hk hx,fac_identity hk hy]
  nlinarith

lemma fac_strict {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    fac k y < fac k x := by
  have hy : 0 < y := hx.trans hxy
  have hdx : 0 < 2*x+k := by linarith
  have hdy : 0 < 2*y+k := by linarith
  have hr : x/(2*x+k) < y/(2*y+k) :=
    (div_lt_div_iff₀ hdx hdy).mpr (by nlinarith [mul_pos hk (sub_pos.mpr hxy)])
  have hr0 : 0 < x/(2*x+k) := div_pos hx hdx
  rw [fac_identity hk.le hx,fac_identity hk.le hy]
  nlinarith

lemma logFac_eq {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x) : logFac k x=Real.log (fac k x) := by
  unfold logFac fac
  rw [Real.log_div (mul_pos (by linarith) (by linarith)).ne'
    (sq_pos_of_pos (by linarith)).ne',Real.log_mul (by linarith) (by linarith),Real.log_pow]
  norm_num

lemma logFac_antitone {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hxy : x ≤ y) :
    logFac k y ≤ logFac k x := by
  rw [logFac_eq hk hx,logFac_eq hk (hx.trans_le hxy)]
  exact Real.log_le_log (fac_pos hk (hx.trans_le hxy)) (fac_antitone hk hx hxy)

lemma logFac_strict {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hxy : x < y) :
    logFac k y < logFac k x := by
  rw [logFac_eq hk.le hx,logFac_eq hk.le (hx.trans hxy)]
  exact Real.log_lt_log (fac_pos hk.le (hx.trans hxy)) (fac_strict hk hx hxy)

lemma approx_sum (x : ℝ) (n : ℕ) :
    approx x n=∑ k ∈ Finset.range (n+1),logFac k x := by
  simp only [approx,Real.BohrMollerup.logGammaSeq,logFac,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

lemma approx_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (approx x) atTop (𝓝 (logRatio x)) := by
  exact (((Real.BohrMollerup.tendsto_log_gamma (by positivity : 0 < 2*x)).const_mul 2).sub
    (Real.BohrMollerup.tendsto_log_gamma hx)).sub
    (Real.BohrMollerup.tendsto_log_gamma (by positivity : 0 < 3*x))

lemma logRatio_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) : logRatio y < logRatio x := by
  have hy : 0 < y := hx.trans hxy
  let δ := logFac 1 y-logFac 1 x
  have hδ : δ < 0 := sub_neg.mpr (logFac_strict (by norm_num : (0:ℝ) < 1) hx hxy)
  have hb : ∀ᶠ n : ℕ in atTop,approx y n-approx x n ≤ δ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [approx_sum,approx_sum,←Finset.sum_sub_distrib]
    have hone : 1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have hsum : ∑ k ∈ (Finset.range (n+1)).erase 1,(logFac k y-logFac k x) ≤ 0 :=
      Finset.sum_nonpos (fun k hk => sub_nonpos.mpr (logFac_antitone (Nat.cast_nonneg k) hx hxy.le))
    have he := Finset.sum_erase_add (Finset.range (n+1))
      (fun k : ℕ => logFac k y-logFac k x) hone
    norm_num only [Nat.cast_one] at he
    dsimp[δ]
    linarith
  have hlim := (approx_tendsto hy).sub (approx_tendsto hx)
  have hle := le_of_tendsto hlim hb
  linarith

lemma ratio_pos {x : ℝ} (hx : 0 < x) : 0 < ratio x := by
  unfold ratio
  exact div_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos (by positivity)))

lemma logRatio_eq {x : ℝ} (hx : 0 < x) : logRatio x=Real.log (ratio x) := by
  unfold logRatio ratio
  rw [Real.log_div (sq_pos_of_pos (Real.Gamma_pos_of_pos (by positivity))).ne'
    (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos (by positivity))).ne',
    Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (Real.Gamma_pos_of_pos (by positivity)).ne',
    Real.log_pow]
  ring

lemma ratio_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) : ratio y < ratio x := by
  have h := logRatio_strict hx hxy
  rw [logRatio_eq hx,logRatio_eq (hx.trans hxy)] at h
  exact (Real.log_lt_log_iff (ratio_pos (hx.trans hxy)) (ratio_pos hx)).mp h


def rho (p : ℝ) : ℝ :=
  4*Real.Gamma (2/p)^2/(Real.Gamma (1/p)*Real.Gamma (3/p))-3
def shiftedRatio (x : ℝ) : ℝ :=
  (3/4:ℝ)*Real.Gamma (1+2*x)^2/(Real.Gamma (1+x)*Real.Gamma (1+3*x))

lemma gamma_cont_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x := by
  exact (Real.differentiableAt_Gamma (fun m => by
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)).continuousAt

lemma ratio_eq_shifted {x : ℝ} (hx : 0 < x) : ratio x=shiftedRatio x := by
  unfold ratio shiftedRatio
  rw [show 1+2*x=2*x+1 by ring,show 1+x=x+1 by ring,show 1+3*x=3*x+1 by ring,
    Real.Gamma_add_one (show 2*x ≠ 0 by positivity),Real.Gamma_add_one hx.ne',
    Real.Gamma_add_one (show 3*x ≠ 0 by positivity)]
  have h1 := (Real.Gamma_pos_of_pos hx).ne'
  have h3 := (Real.Gamma_pos_of_pos (by positivity : 0 < 3*x)).ne'
  field_simp [hx.ne',h1,h3]
  <;> ring

lemma shifted_cont : ContinuousAt shiftedRatio 0 := by
  have h1 : ContinuousAt (fun x : ℝ => Real.Gamma (1+2*x)) 0 :=
    (gamma_cont_pos (by norm_num : 0 < 1+2*(0:ℝ))).comp
      (f:=fun x : ℝ => 1+2*x) (x:=0)
      (show ContinuousAt (fun x : ℝ => 1+2*x) 0 by fun_prop)
  have h2 : ContinuousAt (fun x : ℝ => Real.Gamma (1+x)) 0 :=
    (gamma_cont_pos (by norm_num : 0 < 1+(0:ℝ))).comp
      (f:=fun x : ℝ => 1+x) (x:=0)
      (show ContinuousAt (fun x : ℝ => 1+x) 0 by fun_prop)
  have h3 : ContinuousAt (fun x : ℝ => Real.Gamma (1+3*x)) 0 :=
    (gamma_cont_pos (by norm_num : 0 < 1+3*(0:ℝ))).comp
      (f:=fun x : ℝ => 1+3*x) (x:=0)
      (show ContinuousAt (fun x : ℝ => 1+3*x) 0 by fun_prop)
  exact (continuousAt_const.mul (h1.pow 2)).div (h2.mul h3) (by norm_num [Real.Gamma_one])

lemma rho_eq_ratio (p : ℝ) : rho p=4*ratio (1/p)-3 := by
  simp only [rho,ratio,div_eq_mul_inv,one_mul]
  ring

lemma gamma_two : Real.Gamma 2=1 := by
  simpa using Real.Gamma_nat_eq_factorial 1
lemma gamma_three : Real.Gamma 3=2 := by
  simpa using Real.Gamma_nat_eq_factorial 2

lemma rho_cont_one : ContinuousAt rho 1 := by
  have h1 : ContinuousAt (fun p : ℝ => Real.Gamma (2/p)) 1 :=
    (gamma_cont_pos (by norm_num : (0:ℝ) < 2/1)).comp
      (continuousAt_const.div continuousAt_id (by norm_num))
  have h2 : ContinuousAt (fun p : ℝ => Real.Gamma (1/p)) 1 :=
    (gamma_cont_pos (by norm_num : (0:ℝ) < 1/1)).comp
      (continuousAt_const.div continuousAt_id (by norm_num))
  have h3 : ContinuousAt (fun p : ℝ => Real.Gamma (3/p)) 1 :=
    (gamma_cont_pos (by norm_num : (0:ℝ) < 3/1)).comp
      (continuousAt_const.div continuousAt_id (by norm_num))
  exact ((continuousAt_const.mul (h1.pow 2)).div (h2.mul h3)
    (by norm_num [Real.Gamma_one,gamma_three])).sub continuousAt_const

lemma rho_limit_one : Tendsto rho (𝓝[>] 1) (𝓝 (-1)) := by
  have he : rho 1=(-1:ℝ) := by norm_num [rho,Real.Gamma_one,gamma_two,gamma_three]
  simpa only [he] using rho_cont_one.tendsto.mono_left nhdsWithin_le_nhds

lemma rho_limit_infty : Tendsto rho atTop (𝓝 0) := by
  have hinv : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hs : Tendsto (fun p : ℝ => 4*shiftedRatio (1/p)-3) atTop (𝓝 0) := by
    have h := ((shifted_cont.tendsto.comp hinv).const_mul 4).sub_const 3
    norm_num [shiftedRatio,Real.Gamma_one] at h
    simpa only [shiftedRatio,one_div] using h
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with p hp
  have hp0 : 0 < p := by linarith
  rw [rho_eq_ratio,ratio_eq_shifted (one_div_pos.mpr hp0)]

lemma rho_strict : StrictMonoOn rho (Ici 1) := by
  intro p hp q hq hpq
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hi : 1/q < 1/p := (one_div_lt_one_div hq0 hp0).mpr hpq
  have h := ratio_strict (one_div_pos.mpr hq0) hi
  rw [rho_eq_ratio,rho_eq_ratio]
  linarith

lemma root : Tendsto rho (𝓝[>] 1) (𝓝 (-1)) ∧ Tendsto rho atTop (𝓝 0) ∧
    StrictMonoOn rho (Ici 1) := ⟨rho_limit_one,rho_limit_infty,rho_strict⟩


end Gamma220610180

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10180.main := Gamma220610180.root
