import OMAStatements.S_arxiv_2203_05234

open Filter Set
open scoped Topology
namespace D7Weighted

lemma weighted_zero (a d : ℕ → ℝ) (ha : ∀ k, 1 ≤ k → 0 ≤ a k)
    (hd : Tendsto d atTop (𝓝 0))
    (hA : Tendsto (fun N => ∑ k ∈ Finset.Ioc 0 N, a k) atTop atTop) :
    Tendsto (fun N => (∑ k ∈ Finset.Ioc 0 N, a k * d k) /
      (∑ k ∈ Finset.Ioc 0 N, a k)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hd (ε / 2) hε2
  let C : ℝ := |∑ k ∈ Finset.Ioc 0 K, a k * d k|
  have hC := hA.const_div_atTop C
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hC (ε / 2) hε2
  obtain ⟨P, hP⟩ := eventually_atTop.mp (tendsto_atTop.mp hA 1)
  refine ⟨max K (max M P), fun N hN => ?_⟩
  have hKN : K ≤ N := (le_max_left _ _).trans hN
  have hMN : M ≤ N := (le_max_left M P).trans ((le_max_right _ _).trans hN)
  have hPN : P ≤ N := (le_max_right M P).trans ((le_max_right _ _).trans hN)
  have hAN : 0 < ∑ k ∈ Finset.Ioc 0 N, a k := lt_of_lt_of_le zero_lt_one (hP N hPN)
  have htail : |∑ k ∈ Finset.Ioc K N, a k * d k| ≤
      (ε / 2) * (∑ k ∈ Finset.Ioc 0 N, a k) := by
    calc
      _ ≤ ∑ k ∈ Finset.Ioc K N, |a k * d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc K N, (ε / 2) * a k := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hdk := hK k (le_of_lt (Finset.mem_Ioc.mp hk).1)
        rw [Real.dist_eq, sub_zero] at hdk
        rw [abs_mul, abs_of_nonneg (ha k hk0), mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left hdk.le (ha k hk0)
      _ = (ε / 2) * (∑ k ∈ Finset.Ioc K N, a k) := by rw [Finset.mul_sum]
      _ ≤ (ε / 2) * (∑ k ∈ Finset.Ioc 0 N, a k) := by
        apply mul_le_mul_of_nonneg_left _ hε2.le
        rw [← Finset.sum_Ioc_consecutive a (Nat.zero_le K) hKN]
        have hh : 0 ≤ ∑ k ∈ Finset.Ioc 0 K, a k :=
          Finset.sum_nonneg (fun k hk => ha k (by have := (Finset.mem_Ioc.mp hk).1; omega))
        linarith
  have hbound : |∑ k ∈ Finset.Ioc 0 N, a k * d k| ≤
      C + (ε / 2) * (∑ k ∈ Finset.Ioc 0 N, a k) := by
    rw [← Finset.sum_Ioc_consecutive (fun k => a k * d k) (Nat.zero_le K) hKN]
    exact (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hsmall : C / (∑ k ∈ Finset.Ioc 0 N, a k) < ε / 2 := by
    have hs := hM N hMN
    rw [Real.dist_eq, sub_zero] at hs
    exact (le_abs_self _).trans_lt hs
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hAN]
  calc
    _ ≤ (C + (ε / 2) * (∑ k ∈ Finset.Ioc 0 N, a k)) /
        (∑ k ∈ Finset.Ioc 0 N, a k) := div_le_div_of_nonneg_right hbound hAN.le
    _ = C / (∑ k ∈ Finset.Ioc 0 N, a k) + ε / 2 := by field_simp
    _ < ε := by linarith

theorem whole : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha _ hb hL hA
  have hi (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by ext k; simp; omega
  simp_rw [hi] at hA ⊢
  have hz := weighted_zero a (fun k => b k - L) ha
    (by simpa using hb.sub_const L) hA
  have ht : Tendsto (fun N => ((∑ k ∈ Finset.Ioc 0 N, a k * (b k - L)) /
      (∑ k ∈ Finset.Ioc 0 N, a k)) / L + 1) atTop (𝓝 1) := by
    simpa using (hz.div_const L).add_const 1
  apply ht.congr'
  filter_upwards [hA.eventually_gt_atTop 0] with N hN
  rw [← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.Ioc 0 N, a k * (b k - L)) =
      (∑ k ∈ Finset.Ioc 0 N, a k * b k) - (∑ k ∈ Finset.Ioc 0 N, a k) * L := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hsum]
  field_simp [ne_of_gt hN, ne_of_gt hL]
  <;> ring

end D7Weighted

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := D7Weighted.whole
