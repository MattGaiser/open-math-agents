import OMAStatements.S_mo_478074

open MeasureTheory Filter Set
open scoped Topology
namespace D7Adaptive
open OMA.S_mo_478074

lemma total_succ (x : Path) (n : ℕ) :
    total x (n+1) = total x n + (if x n then 1 else 0) := by
  exact Finset.sum_range_succ _ _

lemma total_mono (x : Path) : Monotone (total x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total_succ]
  omega

lemma finite_success {x : Path} (h : ¬ Tendsto (total x) atTop atTop) :
    ∃ N, ∀ n ≥ N, x n = false := by
  have hh : ¬ (∀ b : ℕ, ∃ n, b ≤ total x n) := by
    intro hb
    exact h ((total_mono x).tendsto_atTop_atTop_iff.mpr hb)
  push_neg at hh
  obtain ⟨b, hb⟩ := hh
  have hB : BddAbove (range (total x)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hb n).le
  obtain ⟨m, ⟨⟨N, hN⟩, hm⟩⟩ :=
    hB.exists_isGreatest_of_nonempty (Set.range_nonempty _)
  refine ⟨N, fun n hn => ?_⟩
  have hlow : m ≤ total x n := by rw [← hN]; exact total_mono x hn
  have hhigh : total x (n+1) ≤ m := hm ⟨n+1, rfl⟩
  have heq := total_succ x n
  cases hx : x n <;> simp_all
  omega

def extend (N : ℕ) (w : Fin N → Bool) : Path :=
  fun n => if hn : n < N then w ⟨n, hn⟩ else false

lemma countable_bad : Set.Countable {x : Path | ∃ N, ∀ n ≥ N, x n = false} := by
  refine (Set.countable_iUnion (fun N => (Set.finite_range (extend N)).countable)).mono ?_
  rintro x ⟨N, hN⟩
  apply mem_iUnion.mpr
  refine ⟨N, ⟨fun i : Fin N => x i, ?_⟩⟩
  funext n
  by_cases hn : n < N
  · simp [extend, hn]
  · simp [extend, hn, hN n (by omega)]

lemma theta_after (σ : ℝ → ℝ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (x : Path) (N : ℕ) (hx : ∀ n ≥ N, x n = false) :
    ∀ n ≥ N, theta σ x N ≤ theta σ x n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [theta, hx n hn]
    simp only [Bool.false_eq_true, if_false, sub_zero]
    exact ih.trans (le_add_of_nonneg_right (by have := (hσ (theta σ x n)).1; linarith))

lemma singleton_null (σ : ℝ → ℝ) (hmono : Monotone σ)
    (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (htrans : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (x : Path) (N : ℕ) (hx : ∀ n ≥ N, x n = false) : μ {x} = 0 := by
  let q : ℝ := 1 - σ (theta σ x N)
  have hq0 : 0 ≤ q := by dsimp [q]; linarith [(hσ (theta σ x N)).2]
  have hq1 : q < 1 := by dsimp [q]; linarith [(hσ (theta σ x N)).1]
  have hgeom (j : ℕ) : μ.real (cylinder x (N+j)) ≤ μ.real (cylinder x N) * q^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hnj : N ≤ N+j := Nat.le_add_right _ _
      have ht : 1 - σ (theta σ x (N+j)) ≤ q := by
        have := hmono (theta_after σ hσ x N hx (N+j) hnj)
        dsimp [q]
        linarith
      calc
        _ = μ.real (cylinder x (N+j)) * (1 - σ (theta σ x (N+j))) := by
          rw [show N + (j+1) = N+j+1 by omega, htrans x (N+j), hx (N+j) hnj]
          simp
        _ ≤ μ.real (cylinder x (N+j)) * q :=
          mul_le_mul_of_nonneg_left ht measureReal_nonneg
        _ ≤ (μ.real (cylinder x N) * q^j) * q := mul_le_mul_of_nonneg_right ih hq0
        _ = μ.real (cylinder x N) * q^(j+1) := by rw [pow_succ, mul_assoc]
  have hlim : Tendsto (fun j : ℕ => μ.real (cylinder x N) * q^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (μ.real (cylinder x N))
  have hs : μ.real {x} ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall (fun j =>
    (measureReal_mono (μ := μ) (show {x} ⊆ cylinder x (N+j) by
      intro y hy; obtain rfl := mem_singleton_iff.mp hy; exact fun i hi => rfl)).trans (hgeom j)))
  exact (measureReal_eq_zero_iff (μ := μ) (s := {x}) (by finiteness)).mp (le_antisymm hs measureReal_nonneg)

theorem whole : type_of% @OMA.S_mo_478074.main := by
  intro σ hmono hσ μ _ htrans
  let bad : Set Path := {x | ∃ N, ∀ n ≥ N, x n = false}
  have hbad : μ bad = 0 := (measure_null_iff_singleton countable_bad).mpr (by
    rintro x ⟨N, hx⟩
    exact singleton_null σ hmono hσ μ htrans x N hx)
  have hae : ∀ᵐ x ∂μ, x ∉ bad := ae_iff.mpr (by simpa using hbad)
  filter_upwards [hae] with x hx
  by_contra hn
  exact hx (finite_success hn)

end D7Adaptive

theorem OMA.solution : type_of% @OMA.S_mo_478074.main := D7Adaptive.whole
