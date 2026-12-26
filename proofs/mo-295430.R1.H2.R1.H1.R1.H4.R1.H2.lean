import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace OMA.P_mo_295430_R1_H2_R1_H1_R1_H4_R1_H2

open OMA.S_mo_295430 Set MeasureTheory

-- Tile and word lemmas from @bigdegenenergy, PR #360843.
private lemma norm_z_gt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : 1 < ‖z‖ := by
  have h1 : (1 : ℝ) < ‖z‖ ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  nlinarith [norm_nonneg z]

private lemma z_ne_zero {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : z ≠ 0 := by
  have h := norm_z_gt_one hn hz
  intro h0
  rw [h0, norm_zero] at h
  linarith

private lemma norm_inv_z_lt_one {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ (norm_z_gt_one hn hz)

private lemma mem_integers_of_words {n : ℕ} {z x : ℂ} {k : ℕ} (hx : x ∈ words n z k) :
    x ∈ integers n z :=
  mem_iUnion.mpr ⟨k, hx⟩

private lemma zero_mem_integers (n : ℕ) (z : ℂ) : (0 : ℂ) ∈ integers n z :=
  mem_integers_of_words (k := 0) rfl

private lemma step_mem_integers {n : ℕ} {z y : ℂ} {d : ℕ} (hy : y ∈ integers n z) (hd : d < n) :
    z * y + (d : ℂ) ∈ integers n z := by
  rcases mem_iUnion.mp hy with ⟨k, hk⟩
  exact mem_integers_of_words (k := k + 1) ⟨y, hk, d, hd, rfl⟩

private lemma summable_digits {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n) (f : ℕ → Fin n) :
    Summable (fun j : ℕ => ((f j).val : ℂ) * (z⁻¹) ^ (j + 1)) := by
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hs_geom : Summable (fun j : ℕ => (n : ℝ) * ‖z⁻¹‖ ^ j) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hinv_lt).mul_left (n : ℝ)
  refine Summable.of_norm_bounded (g := fun j => (n : ℝ) * ‖z⁻¹‖ ^ j) hs_geom ?_
  intro j
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hfj : ((f j).val : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (f j).isLt)
  have hpow : ‖z⁻¹‖ ^ (j + 1) ≤ ‖z⁻¹‖ ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) j) (le_of_lt hinv_lt)
  calc ((f j).val : ℝ) * ‖z⁻¹‖ ^ (j + 1)
      ≤ (n : ℝ) * ‖z⁻¹‖ ^ (j + 1) := mul_le_mul_of_nonneg_right hfj (pow_nonneg (norm_nonneg _) _)
    _ ≤ (n : ℝ) * ‖z⁻¹‖ ^ j := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)

private lemma digits_concat {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (d e : ℕ → Fin n) (k : ℕ) :
    digits z (fun j => if j < k then d j else e (j - k)) =
      (∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) + (z⁻¹) ^ k * digits z e := by
  let c : ℕ → Fin n := fun j => if j < k then d j else e (j - k)
  unfold digits
  rw [← (summable_digits hn hz c).sum_add_tsum_nat_add k]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp [c, hjk]
  · rw [← tsum_mul_left]
    refine tsum_congr ?_
    intro j
    have hnot : ¬ (j + k < k) := by omega
    simp only [c, hnot, ite_false, Nat.add_sub_cancel]
    ring

private lemma pos_vol_open_inter_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {t : ℂ} (ht : t ∈ tile n z) {U : Set ℂ} (hU : IsOpen U) (htU : t ∈ U) :
    0 < volume (U ∩ tile n z) := by
  have hz_ne := z_ne_zero hn hz
  have hinv_lt := norm_inv_z_lt_one hn hz
  have hinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz_ne)
  rcases Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) hzero with ⟨r, hr, hball_r0⟩
  have hball_r : Metric.ball (0 : ℂ) r ⊆ tile n z := hball_r0.trans interior_subset
  rcases Metric.isOpen_iff.mp hU t htU with ⟨ε, hε, hball_ε⟩
  rcases ht with ⟨d, rfl⟩
  have htend1 : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1))
      Filter.atTop (nhds (digits z d)) := (summable_digits hn hz d).hasSum.tendsto_sum_nat
  have htend2 : Filter.Tendsto (fun k => r * ‖z⁻¹‖ ^ k) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k => ‖z⁻¹‖ ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hinv_lt
    simpa using h0.const_mul r
  have hev1 : ∀ᶠ k in Filter.atTop,
      ‖(∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)) - digits z d‖ < ε / 2 := by
    have h := Metric.tendsto_atTop.mp htend1 (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with k hk
    simpa [dist_eq_norm] using h.choose_spec k hk
  have hev2 : ∀ᶠ k in Filter.atTop, r * ‖z⁻¹‖ ^ k < ε / 2 := by
    have h := Metric.tendsto_atTop.mp htend2 (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop h.choose] with k hk
    have hspec := h.choose_spec k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hr) (pow_nonneg (norm_nonneg _) k))] at hspec
    exact hspec
  rcases (hev1.and hev2).exists with ⟨k, hk1, hk2⟩
  let p : ℂ := ∑ j ∈ Finset.range k, ((d j).val : ℂ) * (z⁻¹) ^ (j + 1)
  let ρ : ℝ := r * ‖z⁻¹‖ ^ k
  have hρ_pos : 0 < ρ := mul_pos hr (pow_pos hinv_pos k)
  have hsub_tile : Metric.ball p ρ ⊆ tile n z := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    let s : ℂ := z ^ k * (x - p)
    have hs_ball : s ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm_s : ‖s‖ = ‖z‖ ^ k * ‖x - p‖ := by simp [s, norm_pow]
      rw [hnorm_s]
      have hmul : ‖z‖ ^ k * ρ = r := by
        dsimp [ρ]
        rw [norm_inv, inv_pow]
        have hzn : ‖z‖ ^ k ≠ 0 := pow_ne_zero k (norm_ne_zero_iff.mpr hz_ne)
        field_simp [hzn]
      calc ‖z‖ ^ k * ‖x - p‖ < ‖z‖ ^ k * ρ :=
            mul_lt_mul_of_pos_left hx (pow_pos (norm_pos_iff.mpr hz_ne) k)
        _ = r := hmul
    rcases hball_r hs_ball with ⟨e, he⟩
    refine ⟨fun j => if j < k then d j else e (j - k), ?_⟩
    rw [digits_concat hn hz d e k, he]
    dsimp [s, p]
    have hzk : (z⁻¹) ^ k * z ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
    calc p + (z⁻¹) ^ k * (z ^ k * (x - p))
        = p + ((z⁻¹) ^ k * z ^ k) * (x - p) := by ring
      _ = p + 1 * (x - p) := by rw [hzk]
      _ = x := by ring
  have hsub_U : Metric.ball p ρ ⊆ U := by
    intro x hx
    apply hball_ε
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - digits z d‖ = ‖(x - p) + (p - digits z d)‖ := by ring_nf
      _ ≤ ‖x - p‖ + ‖p - digits z d‖ := norm_add_le _ _
      _ < ρ + ε / 2 := add_lt_add hx hk1
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume p hρ_pos) (measure_mono (subset_inter hsub_U hsub_tile))

private lemma eq_of_mem_translate_tile {n : ℕ} {z : ℂ} (hn : 2 ≤ n) (hz : ‖z‖ ^ 2 = n)
    (hdisj : ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0)
    (hzero : (0 : ℂ) ∈ interior (tile n z))
    {a b : ℂ} (ha : a ∈ integers n z) (hb : b ∈ integers n z)
    (hmem : a ∈ (fun t => b + t) '' tile n z) : a = b := by
  by_contra hne
  rcases hmem with ⟨t, ht, hbt⟩
  let U : Set ℂ := (fun x => x - b) '' ((fun s => a + s) '' interior (tile n z))
  have hU_open : IsOpen U := by
    have h1 : IsOpen ((fun s => a + s) '' interior (tile n z)) :=
      (isOpenMap_add_left a) _ isOpen_interior
    have h2 : IsOpen ((fun x => -b + x) '' ((fun s => a + s) '' interior (tile n z))) :=
      (isOpenMap_add_left (-b)) _ h1
    convert h2 using 1
    ext x
    simp [U, sub_eq_add_neg, add_comm]
  have htU : t ∈ U := by
    refine ⟨a, ⟨0, hzero, by simp⟩, ?_⟩
    linear_combination -hbt
  have hpos : 0 < volume (U ∩ tile n z) := pos_vol_open_inter_tile hn hz hzero ht hU_open htU
  have hsub : (fun s => b + s) '' (U ∩ tile n z) ⊆
      ((fun s => a + s) '' tile n z) ∩ ((fun s => b + s) '' tile n z) := by
    rintro x ⟨s, ⟨hsU, hsT⟩, rfl⟩
    refine ⟨?_, ⟨s, hsT, rfl⟩⟩
    rcases hsU with ⟨y, ⟨w, hw, rfl⟩, hyw⟩
    exact ⟨w, interior_subset hw, by linear_combination hyw⟩
  have hvol_eq : volume ((fun s => b + s) '' (U ∩ tile n z)) = volume (U ∩ tile n z) := by
    simpa [image_add_left] using MeasureTheory.measure_preimage_add volume (-b) (U ∩ tile n z)
  have hle : volume (U ∩ tile n z) ≤ 0 := by
    rw [← hvol_eq, ← hdisj a ha b hb hne]
    exact measure_mono hsub
  exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)


private lemma takeDigit {n : ℤ} (hn : 2 ≤ n) (s : ℤ) :
    ∃ t : ℤ, -n < s - n*t ∧ s - n*t < n ∧
      (0 ≤ s → 0 ≤ t ∧ n*t ≤ s) ∧ (s ≤ 0 → t ≤ 0 ∧ s ≤ n*t) := by
  have hp : 0 < n := by omega
  by_cases hs : 0 ≤ s
  · refine ⟨s/n, ?_, ?_, ?_, ?_⟩
    · have := Int.emod_nonneg s hp.ne'
      rw [Int.emod_def] at this
      omega
    · have := Int.emod_lt_of_pos s hp
      rw [Int.emod_def] at this
      omega
    · exact fun _ => ⟨Int.ediv_nonneg hs hp.le, by rw [mul_comm]; exact Int.ediv_mul_le s hp.ne'⟩
    · intro h
      have : s = 0 := by omega
      subst s
      simp
  · refine ⟨-((-s)/n), ?_, ?_, ?_, ?_⟩
    · have := Int.emod_lt_of_pos (-s) hp
      rw [Int.emod_def] at this
      rw [mul_neg]
      omega
    · have := Int.emod_nonneg (-s) hp.ne'
      rw [Int.emod_def] at this
      rw [mul_neg]
      omega
    · omega
    · intro _
      refine ⟨by have := Int.ediv_nonneg (show 0 ≤ -s by omega) hp.le; omega, ?_⟩
      rw [mul_neg, mul_comm]
      have := Int.ediv_mul_le (-s) hp.ne'
      omega

private lemma stepBound {n a M x y t : ℤ} (hn : 2 ≤ n) (ha : 0 ≤ a) (ha' : a ≤ n)
    (hM : 0 < M) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hxy : 1 ≤ a → |x-y| ≤ M)
    (hp : 0 ≤ a*y-x → 0 ≤ t ∧ n*t ≤ a*y-x)
    (hm : a*y-x ≤ 0 → t ≤ 0 ∧ a*y-x ≤ n*t) :
    |t| ≤ M ∧ (1 ≤ a → |y-t| ≤ M) ∧
      (|t| = M → a = n ∧ x = 0 ∧ t = y) := by
  rw [abs_le] at hx hy
  by_cases he : a = n
  · subst a
    have h := abs_le.mp (hxy (by omega))
    have h1 : n * (M-y) + x ≥ 0 := by
      nlinarith
    have h2 : n * (M+y) - x ≥ 0 := by
      nlinarith
    have h3 : n * (M-y) + x = 0 → x = 0 ∧ y = M := by
      intro e
      have : y = M := by nlinarith
      subst y
      simp at e
      exact ⟨e,rfl⟩
    have h4 : n * (M+y) - x = 0 → x = 0 ∧ y = -M := by
      intro e
      have : y = -M := by nlinarith
      subst y
      simp at e
      exact ⟨e,rfl⟩
    have h5 : -M ≤ t ∧ t ≤ M := by
      rcases le_total 0 (n*y-x) with h|h
      · obtain ⟨hl,hu⟩ := hp h
        exact ⟨by omega, by nlinarith⟩
      · obtain ⟨hl,hu⟩ := hm h
        exact ⟨by nlinarith, by omega⟩
    refine ⟨abs_le.mpr h5, fun _ => abs_le.mpr ?_, ?_⟩
    · rcases le_total 0 (n*y-x) with h|h
      · obtain ⟨hl,hu⟩ := hp h
        constructor <;> nlinarith
      · obtain ⟨hl,hu⟩ := hm h
        constructor <;> nlinarith
    · intro ht
      refine ⟨rfl, ?_⟩
      rw [abs_eq (by omega : 0 ≤ M)] at ht
      rcases ht with rfl|rfl
      · obtain ⟨_,hu⟩ := hp (by rcases le_total 0 (n*y-x) with h|h; exact h; have := hm h; omega)
        obtain ⟨h1,h2⟩ := h3 (by nlinarith)
        exact ⟨h1,h2.symm⟩
      · obtain ⟨_,hu⟩ := hm (by rcases le_total 0 (n*y-x) with h|h; have := hp h; omega; exact h)
        obtain ⟨h1,h2⟩ := h4 (by nlinarith)
        exact ⟨h1,h2.symm⟩
  · have gap : a + 1 ≤ n := by omega
    have hg := mul_le_mul_of_nonneg_right gap hM.le
    have b1 : a*y - x < n*M := by
      by_cases ha1 : 1 ≤ a
      · have h := abs_le.mp (hxy ha1)
        nlinarith
      · have : a = 0 := by omega
        subst a
        nlinarith
    have b2 : -n*M < a*y - x := by
      by_cases ha1 : 1 ≤ a
      · have h := abs_le.mp (hxy ha1)
        nlinarith
      · have : a = 0 := by omega
        subst a
        nlinarith
    have ht : |t| < M := by
      rw [abs_lt]
      rcases le_total 0 (a*y-x) with h|h
      · obtain ⟨hl,hu⟩ := hp h
        exact ⟨by omega, by nlinarith⟩
      · obtain ⟨hl,hu⟩ := hm h
        exact ⟨by nlinarith, by omega⟩
    refine ⟨ht.le, fun h => abs_le.mpr ?_, fun h => (ht.ne h).elim⟩
    rw [abs_lt] at ht
    rcases le_total 0 (a*y-x) with h|h
    · obtain ⟨hl,hu⟩ := hp h
      constructor <;> nlinarith
    · obtain ⟨hl,hu⟩ := hm h
      constructor <;> nlinarith

private lemma balanced {n a : ℤ} (hn : 2 ≤ n) (ha : 0 ≤ a) (ha' : a ≤ n)
    (P : ℤ → ℤ → Prop) (h0 : P 0 0)
    (step : ∀ x y t : ℤ, -n < a*y-x-n*t → a*y-x-n*t < n → P y t → P x y) :
    ∀ x y : ℤ, P x y := by
  have all : ∀ m : ℕ, ∀ x y : ℤ, |x| ≤ m → |y| ≤ m →
      (1 ≤ a → |x-y| ≤ m) → P x y := by
    intro m
    induction m with
    | zero =>
      intro x y hx hy _
      norm_num at hx hy
      simpa [hx,hy] using h0
    | succ m ih =>
      let M : ℤ := m+1
      have hM : 0 < M := by dsimp [M]; omega
      have small : ∀ x y : ℤ, |x| ≤ M → |y| < M → (1 ≤ a → |x-y| ≤ M) → P x y := by
        intro x y hx hy hxy
        obtain ⟨t,hl,hu,hp,hm⟩ := takeDigit hn (a*y-x)
        obtain ⟨ht,_,he⟩ := stepBound hn ha ha' hM hx hy.le hxy hp hm
        have ht' : |t| < M := lt_of_le_of_ne ht (fun h => by rw [(he h).2.2] at h; exact hy.ne h)
        apply step x y t hl hu
        refine ih y t (by dsimp [M] at hy; omega) (by dsimp [M] at ht'; omega) ?_
        intro h
        rw [abs_lt] at hy ht'
        rw [abs_le] at hx
        rw [abs_le]
        dsimp [M] at *
        rcases le_total 0 (a*y-x) with h|h
        · obtain ⟨hl,hu⟩ := hp h
          constructor
          · nlinarith
          · omega
        · obtain ⟨hl,hu⟩ := hm h
          constructor
          · omega
          · nlinarith
      have large : ∀ x y : ℤ, |x| ≤ M → |y| ≤ M → (1 ≤ a → |x-y| ≤ M) → x ≠ 0 → P x y := by
        intro x y hx hy hxy hx0
        obtain ⟨t,hl,hu,hp,hm⟩ := takeDigit hn (a*y-x)
        obtain ⟨ht,hd,he⟩ := stepBound hn ha ha' hM hx hy hxy hp hm
        exact step x y t hl hu (small y t hy (lt_of_le_of_ne ht (fun h => hx0 (he h).2.1)) hd)
      intro x y hx hy hxy
      change |x| ≤ M at hx
      change |y| ≤ M at hy
      change 1 ≤ a → |x-y| ≤ M at hxy
      by_cases hx0 : x = 0
      · by_cases hy0 : y = 0
        · simpa [hx0,hy0] using h0
        obtain ⟨t,hl,hu,hp,hm⟩ := takeDigit hn (a*y-x)
        obtain ⟨ht,hd,_⟩ := stepBound hn ha ha' hM hx hy hxy hp hm
        exact step x y t hl hu (large y t hy ht hd hy0)
      exact large x y hx hy hxy hx0
  intro x y
  have := abs_nonneg x
  have := abs_nonneg y
  have := abs_nonneg (x-y)
  exact all (|x|+|y|+|x-y|).toNat x y (by omega) (by omega) (by intro; omega)
private def Lattice (z : ℂ) (w : ℂ) : Prop :=
  ∃ x y : ℤ, w = x + y*z

private lemma inLattice {n : ℕ} {z : ℂ} {a : ℤ} (hz : z^2 = a*z - n)
    {w : ℂ} (hw : w ∈ integers n z) : Lattice z w := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hw
  clear hw
  induction k generalizing w with
  | zero =>
    simp [words] at hk
    exact ⟨0,0,by simp [hk]⟩
  | succ k ih =>
    rw [words] at hk
    obtain ⟨u,hu,d,_,rfl⟩ := hk
    obtain ⟨x,y,rfl⟩ := ih hu
    refine ⟨(d : ℤ) - y*n, x + a*y, ?_⟩
    push_cast
    linear_combination y * hz

private def Diff (n : ℕ) (z w : ℂ) : Prop :=
  ∃ u ∈ integers n z, ∃ v ∈ integers n z, w = u-v

private lemma addDigit {n : ℕ} {z w : ℂ} {d : ℤ} (hn : 2 ≤ n)
    (hd : -(n : ℤ) < d) (hd' : d < n) (hw : Diff n z w) :
    Diff n z (z*w + d) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := hw
  by_cases h : 0 ≤ d
  · have hcast : ((d.toNat : ℕ) : ℂ) = (d : ℂ) := by exact_mod_cast Int.toNat_of_nonneg h
    refine ⟨_,step_mem_integers hu (show d.toNat < n by omega),_,
      step_mem_integers hv (show 0 < n by omega),?_⟩
    rw [hcast]
    push_cast
    ring
  · have hcast : (((-d).toNat : ℕ) : ℂ) = ((-d : ℤ) : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -d by omega)
    refine ⟨_,step_mem_integers hu (show 0 < n by omega),_,
      step_mem_integers hv (show (-d).toNat < n by omega),?_⟩
    rw [hcast]
    push_cast
    ring

private lemma latticeDiff {n : ℕ} {z : ℂ} {a : ℤ} (hn : 2 ≤ n)
    (hz : z^2 = a*z - n) (ha : |a| ≤ n) {w : ℂ} (hw : Lattice z w) : Diff n z w := by
  obtain ⟨u,v,rfl⟩ := hw
  have h0 : Diff n z 0 := ⟨0,zero_mem_integers n z,0,zero_mem_integers n z,by simp⟩
  have hn' : 2 ≤ (n : ℤ) := by omega
  rw [abs_le] at ha
  by_cases h : 0 ≤ a
  · let P := fun x y : ℤ => Diff n z (x + y*(z-a))
    have all : ∀ x y, P x y := by
      apply balanced hn' h ha.2 P (by simpa [P] using h0)
      intro x y t hl hu ht
      have hd := addDigit hn (d := x-a*y+n*t) (by omega) (by omega) ht
      unfold P at *
      push_cast at hd
      convert hd using 1
      linear_combination -t * hz
    convert all (u+a*v) v using 1
    push_cast
    ring
  · let P := fun x y : ℤ => Diff n z (x - y*(z-a))
    have all : ∀ x y, P x y := by
      apply balanced hn' (show 0 ≤ -a by omega) (show -a ≤ (n:ℤ) by omega) P
        (by simpa [P] using h0)
      intro x y t hl hu ht
      obtain ⟨b,hb,c,hc,hbc⟩ := ht
      have ht' : Diff n z (-(y - t*(z-a))) := ⟨c,hc,b,hb,by rw [hbc]; ring⟩
      rw [neg_mul] at hl hu
      have hd := addDigit hn (d := x+a*y+n*t) (by omega) (by omega) ht'
      unfold P
      push_cast at hd
      convert hd using 1
      linear_combination -t * hz
    convert all (u+a*v) (-v) using 1
    push_cast
    ring

private lemma coeffBound {n : ℕ} {z : ℂ} {a : ℤ} (hn : 2 ≤ n)
    (hz : ‖z‖^2 = n) (him : z.im ≠ 0) (he : z^2 = a*z - n) : |a| ≤ n := by
  have hi := congrArg Complex.im he
  simp [pow_two,Complex.mul_im] at hi
  have ht : (a:ℝ) = 2*z.re := by
    apply mul_right_cancel₀ him
    linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he' : (a:ℝ)^2 < 4*n := by
    rw [ht,←hz,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_pos_of_ne_zero him]
  have h : (|a|:ℝ) < (n:ℝ)+1 := by
    have : (a:ℝ)^2 < ((n:ℝ)+1)^2 := by nlinarith
    exact (abs_lt.mpr ⟨by nlinarith,by nlinarith⟩)
  have h' : |a| < (n:ℤ)+1 := by exact_mod_cast h
  omega

end OMA.P_mo_295430_R1_H2_R1_H1_R1_H4_R1_H2

open OMA.P_mo_295430_R1_H2_R1_H1_R1_H4_R1_H2 OMA.S_mo_295430 Set

theorem OMA.solution : OMA.R_mo_295430_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro n z hn hz hc him _ hdisj _ hzero _ _ _ _ hq
  obtain ⟨a,ha⟩ := hq
  have hbound := coeffBound hn hz him ha
  have whole : ∀ w, Lattice z w → w ∈ integers n z := by
    intro w hw
    obtain ⟨b,hb,ht⟩ := hc w
    have hd : Lattice z (w-b) := by
      obtain ⟨x,y,hxy⟩ := hw
      obtain ⟨p,q,hpq⟩ := inLattice ha hb
      refine ⟨x-p,y-q,?_⟩
      rw [hxy,hpq]
      push_cast
      ring
    obtain ⟨u,hu,v,hv,he⟩ := latticeDiff hn ha hbound hd
    have heq := eq_of_mem_translate_tile hn hz hdisj hzero hu hv
      ⟨w-b,ht,by linear_combination he⟩
    have : w = b := by linear_combination he + heq
    exact this ▸ hb
  have addOne : ∀ w ∈ integers n z, w+1 ∈ integers n z := by
    intro w hw
    obtain ⟨x,y,rfl⟩ := inLattice ha hw
    exact whole _ ⟨x+1,y,by push_cast; ring⟩
  have subOne : ∀ w ∈ integers n z, w-1 ∈ integers n z := by
    intro w hw
    obtain ⟨x,y,rfl⟩ := inLattice ha hw
    exact whole _ ⟨x-1,y,by push_cast; ring⟩
  refine ⟨z,him,Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hy
    obtain ⟨hm,t,ht,rfl⟩ := mem_iUnion.mp hw
    obtain ⟨u,hu,rfl⟩ := hm
    exact mem_iUnion.mpr ⟨z*(u+1),mem_iUnion.mpr
      ⟨⟨u+1,addOne u hu,rfl⟩,t,ht,by ring⟩⟩
  · intro hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    obtain ⟨hm,t,ht,rfl⟩ := mem_iUnion.mp hw
    obtain ⟨u,hu,rfl⟩ := hm
    exact ⟨z*(u-1)+t,mem_iUnion.mpr ⟨z*(u-1),mem_iUnion.mpr
      ⟨⟨u-1,subOne u hu,rfl⟩,t,ht,rfl⟩⟩,by ring⟩

