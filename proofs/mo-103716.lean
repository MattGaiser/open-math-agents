import OMAStatements.S_mo_103716

open Filter
open scoped Topology
namespace D7Necklace
open OMA.S_mo_103716

noncomputable def num (n : ℕ) : ℝ := ∏ p ∈ Finset.Icc 1 n, N p 2
noncomputable def den (n : ℕ) : ℝ :=
  (2 : ℝ)^n / (n.factorial : ℝ) * ∏ p ∈ Finset.Icc 1 n, ((2 : ℝ)^p - 1)
noncomputable def ratio (n : ℕ) : ℝ := num n / den n

lemma pow_gt_one {p : ℕ} (hp : 0 < p) : (1 : ℝ) < 2^p := by
  exact one_lt_pow₀ (by norm_num) hp.ne'

lemma den_ne_zero (n : ℕ) : den n ≠ 0 := by
  unfold den
  apply mul_ne_zero
  · exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero n)
  · apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact sub_ne_zero.mpr (pow_gt_one (by have := (Finset.mem_Icc.mp hp).1; omega)).ne'

lemma num_succ (n : ℕ) : num (n+1) = num n * N (n+1) 2 := by
  exact Finset.prod_Icc_succ_top (by omega) _

lemma den_succ (n : ℕ) : den (n+1) =
    den n * (2 * ((2 : ℝ)^(n+1) - 1) / (n+1 : ℝ)) := by
  unfold den
  rw [Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  <;> ring

lemma ratio_succ (n : ℕ) : ratio (n+1) = ratio n *
    (((n+1 : ℝ) * N (n+1) 2) / (2 * ((2 : ℝ)^(n+1) - 1))) := by
  unfold ratio
  rw [num_succ, den_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hh : (2 : ℝ)^(n+1) - 1 ≠ 0 := sub_ne_zero.mpr (pow_gt_one (by omega)).ne'
  field_simp [den_ne_zero n]
  <;> ring

lemma prime_mass {p : ℕ} (hp : p.Prime) :
    (p : ℝ) * N p 2 = (2 : ℝ)^p + 2*((p : ℝ)-1) := by
  rw [N, hp.divisors]
  have hone : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using hp.ne_one.symm
  rw [Finset.sum_insert hone, Finset.sum_singleton]
  simp only [Nat.totient_one, Nat.cast_one, Nat.div_one, Nat.totient_prime hp,
    Nat.div_self hp.pos, pow_one, one_mul]
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  <;> ring

noncomputable def factor (p : ℕ) : ℝ :=
  (1 + 2 * ((p : ℝ)/(2 : ℝ)^p - 1/(2 : ℝ)^p)) /
    (2 * (1 - 1/(2 : ℝ)^p))

lemma factor_limit : Tendsto factor atTop (𝓝 (1/2 : ℝ)) := by
  change Tendsto (fun p : ℕ => factor p) atTop (𝓝 (1/2 : ℝ))
  unfold factor
  have h1 : Tendsto (fun p : ℕ => (p : ℝ)/(2 : ℝ)^p) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h0 : Tendsto (fun p : ℕ => 1/(2 : ℝ)^p) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop 1
  convert! (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add ((h1.sub h0).const_mul 2)).div
    ((tendsto_const_nhds.sub h0).const_mul 2) (by norm_num : (2 : ℝ) * (1-0) ≠ 0)) using 1 <;> norm_num

lemma ratio_prime {p : ℕ} (hp : p.Prime) : ratio p = ratio (p-1) * factor p := by
  have h := ratio_succ (p-1)
  have hnat : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hnat] at h
  have hc : ((p-1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]; ring
  rw [hc, prime_mass hp] at h
  rw [h]
  congr 1
  unfold factor
  have hpw : (2 : ℝ)^p ≠ 0 := by positivity
  have hgt := pow_gt_one hp.pos
  have hsub : (2 : ℝ)^p - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  have hd : 1 - 1/(2 : ℝ)^p ≠ 0 := by
    have hh : 1/(2 : ℝ)^p < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hgt)
    linarith
  field_simp
  <;> ring

theorem whole : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro h
  have hR : Tendsto ratio atTop (𝓝 1) := by
    change Tendsto (fun n => num n / den n) atTop (𝓝 1)
    simpa only [ratio, num, den, Nat.cast_ofNat,
      show (1 - (2 : ℝ)) = -1 by norm_num, div_neg, div_one, neg_sub] using h 2 (by omega)
  choose p hpn hpp using (fun n : ℕ => Nat.exists_infinite_primes (n+2))
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono
    (fun n => by change n ≤ p n; have := hpn n; omega) tendsto_id
  have hm : Tendsto (fun n => p n - 1) atTop atTop := tendsto_atTop_mono
    (fun n => by change n ≤ p n - 1; have := hpn n; omega) tendsto_id
  have hprod : Tendsto (fun n => ratio (p n - 1) * factor (p n)) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using (hR.comp hm).mul (factor_limit.comp hp)
  have heq : (fun n => ratio (p n - 1) * factor (p n)) = (fun n => ratio (p n)) := by
    funext n
    exact (ratio_prime (hpp n)).symm
  rw [heq] at hprod
  have hbad : (1 : ℝ) = 1/2 := tendsto_nhds_unique (hR.comp hp) hprod
  norm_num at hbad

end D7Necklace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := D7Necklace.whole
