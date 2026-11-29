import OMAStatements.S_oeis_a299640
import Mathlib


open Filter
open scoped Topology

namespace RecordLows

variable (f : ℕ → ℝ)

noncomputable def index : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m : ℕ | index n < m ∧ f m < f (index n)}

lemma index_step (h : ∀ n, ∃ m, n < m ∧ f m < f n) (n : ℕ) :
    index f n < index f (n + 1) ∧ f (index f (n + 1)) < f (index f n) := by
  have hs := Nat.sInf_mem (s := {m : ℕ | index f n < m ∧ f m < f (index f n)})
    (h (index f n))
  change index f n < sInf {m : ℕ | index f n < m ∧ f m < f (index f n)} ∧
    f (sInf {m : ℕ | index f n < m ∧ f m < f (index f n)}) < f (index f n) at hs
  exact hs

lemma index_ge (h : ∀ n, ∃ m, n < m ∧ f m < f n) (n : ℕ) : n ≤ index f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := (index_step f h n).1
    omega

lemma record_min (h : ∀ n, ∃ m, n < m ∧ f m < f n) (n : ℕ) :
    ∀ m ≤ index f n, f (index f n) ≤ f m := by
  induction n with
  | zero =>
    intro m hm
    have : m = 0 := by simpa [index] using hm
    subst m
    simp [index]
  | succ n ih =>
    intro m hm
    have ht := index_step f h n
    by_cases hmold : m ≤ index f n
    · exact le_trans ht.2.le (ih m hmold)
    · by_cases heq : m = index f (n + 1)
      · simp [heq]
      · have hlt : m < index f (n + 1) := lt_of_le_of_ne hm heq
        have hnot : ¬ (index f n < m ∧ f m < f (index f n)) := by
          intro hh
          have hs : index f (n + 1) ≤ m := by
            simpa only [index] using (Nat.sInf_le hh)
          omega
        have hmval : f (index f n) ≤ f m := by
          apply le_of_not_gt
          intro hltval
          exact hnot ⟨by omega, hltval⟩
        exact le_trans ht.2.le hmval

lemma record_le_self (h : ∀ n, ∃ m, n < m ∧ f m < f n) (n : ℕ) :
    f (index f n) ≤ f n := record_min f h n n (index_ge f h n)

lemma tendsto_records (L : ℝ)
    (h : ∀ n, ∃ m, n < m ∧ f m < f n)
    (hbound : ∀ n, L ≤ f n)
    (hnear : ∀ b, L < b → ∃ n, f n < b) :
    Tendsto (fun n => f (index f n)) atTop (𝓝 L) := by
  have hanti : Antitone (fun n => f (index f n)) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (index_step f h n).2.le
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le hb (hbound _))
  · intro b hb
    obtain ⟨n, hn⟩ := hnear b hb
    refine Filter.eventually_atTop.2 ⟨n, ?_⟩
    intro m hm
    exact lt_of_le_of_lt (le_trans (hanti hm) (record_le_self f h n)) hn

end RecordLows


namespace RecordLows

lemma phase_identity (x : ℝ) :
    (Real.cos (x + 1) + Real.sin (x + 1)) - (Real.cos x + Real.sin x) =
      2 * Real.sqrt 2 * Real.sin (1 / 2) *
        Real.cos (x + 1 / 2 + Real.pi / 4) := by
  have hdouble_sin : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    convert Real.sin_two_mul (1 / 2 : ℝ) using 1 <;> norm_num
  have hdouble_cos : Real.cos 1 = Real.cos (1 / 2) ^ 2 - Real.sin (1 / 2) ^ 2 := by
    convert Real.cos_two_mul' (1 / 2 : ℝ) using 1 <;> norm_num
  have hunit := Real.sin_sq_add_cos_sq (1 / 2)
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_add, Real.sin_add, Real.cos_add, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, hdouble_sin, hdouble_cos]
  have hunit_scaled := congrArg (fun t : ℝ => t * (Real.cos x + Real.sin x)) hunit
  have hsqrt_scaled := congrArg (fun t : ℝ => t * Real.sin (1 / 2) *
    ((Real.cos x * Real.cos (1 / 2) - Real.sin x * Real.sin (1 / 2)) -
      (Real.sin x * Real.cos (1 / 2) + Real.cos x * Real.sin (1 / 2)))) hsqrt
  nlinarith [hunit_scaled, hsqrt_scaled]

lemma amplitude_identity :
    2 * Real.sqrt 2 * Real.sin (1 / 2) = 2 * Real.sqrt (1 - Real.cos 1) := by
  have hs : 0 ≤ Real.sin (1 / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith [Real.pi_gt_three]
  have hcos : 0 ≤ 1 - Real.cos 1 := sub_nonneg.mpr (Real.cos_le_one 1)
  have hdouble : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
    convert Real.cos_two_mul_eq_one_sub (1 / 2 : ℝ) using 1 <;> norm_num
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot : Real.sqrt (1 - Real.cos 1) ^ 2 = 1 - Real.cos 1 := Real.sq_sqrt hcos
  have hn := Real.sqrt_nonneg (1 - Real.cos 1)
  have h2 := Real.sqrt_nonneg 2
  nlinarith [mul_nonneg h2 hs, sq_nonneg (Real.sqrt 2 * Real.sin (1 / 2) - Real.sqrt (1 - Real.cos 1))]

lemma phase_ne_min (n : ℕ) :
    Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) ≠ -1 := by
  intro heq
  obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp heq
  have hkz : (3 + 8 * k : ℤ) ≠ 0 := by omega
  have hkr : (3 : ℝ) + 8 * (k : ℝ) ≠ 0 := by exact_mod_cast hkz
  have hpi : Real.pi = (4 * (n : ℝ) + 2) / (3 + 8 * (k : ℝ)) := by
    apply (eq_div_iff hkr).2
    nlinarith [hk]
  apply irrational_pi.ne_rat ((4 * (n : ℚ) + 2) / (3 + 8 * (k : ℚ)))
  push_cast
  exact hpi

lemma value_gt (n : ℕ) :
    -2 * Real.sqrt (1 - Real.cos 1) <
      (Real.cos ((n : ℝ) + 1) + Real.sin ((n : ℝ) + 1)) -
        (Real.cos (n : ℝ) + Real.sin (n : ℝ)) := by
  rw [phase_identity]
  have hmid : -2 * Real.sqrt (1 - Real.cos 1) =
      -(2 * Real.sqrt 2 * Real.sin (1 / 2)) := by linarith [amplitude_identity]
  rw [hmid]
  have hs : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : -1 < Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) :=
    lt_of_le_of_ne (Real.neg_one_le_cos _) (Ne.symm (phase_ne_min n))
  have ha : 0 < 2 * Real.sqrt 2 * Real.sin (1 / 2) := by positivity
  have hprod : 0 < (2 * Real.sqrt 2 * Real.sin (1 / 2)) *
      (Real.cos ((n : ℝ) + 1 / 2 + Real.pi / 4) + 1) := mul_pos ha (by linarith)
  nlinarith

end RecordLows


open Filter Set

namespace RecordLows

lemma angle_dense : DenseRange (fun n : ℕ => ((n : ℝ) : Real.Angle)) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hi : Irrational ((1 : ℝ) / (2 * Real.pi)) := by
    have hp : Irrational ((2 : ℝ) * Real.pi) := by
      simpa using irrational_pi.natCast_mul (m := 2) (by norm_num)
    simpa only [one_div] using hp.inv
  have hz : DenseRange (fun n : ℤ => n • ((1 : ℝ) : Real.Angle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hi
  have hn : DenseRange (fun n : ℕ => n • ((1 : ℝ) : Real.Angle)) :=
    denseRange_zsmul_iff_nsmul.mp hz
  simpa only [← Real.Angle.coe_nsmul, nsmul_eq_mul, mul_one] using hn

lemma angle_cluster (θ : Real.Angle) :
    MapClusterPt θ atTop (fun n : ℕ => ((n : ℝ) : Real.Angle)) := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hc : θ ∈ closure (Set.range (fun n : ℕ => n • ((1 : ℝ) : Real.Angle))) := by
    have hd := angle_dense
    have hr : (fun n : ℕ => n • ((1 : ℝ) : Real.Angle)) =
        (fun n : ℕ => ((n : ℝ) : Real.Angle)) := by
      funext n
      simp only [← Real.Angle.coe_nsmul, nsmul_eq_mul, mul_one]
    rw [hr]
    exact hd θ
  have ht := ((mapClusterPt_atTop_nsmul_tfae θ ((1 : ℝ) : Real.Angle)).out 2 0).mp hc
  simpa only [← Real.Angle.coe_nsmul, nsmul_eq_mul, mul_one] using ht

end RecordLows


open Filter Set
open scoped Topology

namespace RecordLows

noncomputable def g (θ : Real.Angle) : ℝ :=
  2 * Real.sqrt 2 * Real.sin (1 / 2) *
   Real.Angle.cos (θ + (((1 / 2 + Real.pi / 4 : ℝ)) : Real.Angle))

lemma near_lower (b : ℝ) (hb : -2 * Real.sqrt (1 - Real.cos 1) < b) (N : ℕ) :
    ∃ n : ℕ, N < n ∧
      (Real.cos ((n : ℝ) + 1) + Real.sin ((n : ℝ) + 1)) -
        (Real.cos (n : ℝ) + Real.sin (n : ℝ)) < b := by
  let θ : Real.Angle := ((3 * Real.pi / 4 - 1 / 2 : ℝ) : Real.Angle)
  have heq : θ + (((1 / 2 + Real.pi / 4 : ℝ)) : Real.Angle) =
      ((Real.pi : ℝ) : Real.Angle) := by
    change (((3 * Real.pi / 4 - 1 / 2 : ℝ) : Real.Angle) +
      (((1 / 2 + Real.pi / 4 : ℝ)) : Real.Angle)) = ((Real.pi : ℝ) : Real.Angle)
    rw [← Real.Angle.coe_add]
    have hr : (3 * Real.pi / 4 - 1 / 2) + (1 / 2 + Real.pi / 4) = Real.pi := by ring
    exact congrArg (fun x : ℝ => (x : Real.Angle)) hr
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul (Real.Angle.continuous_cos.comp (continuous_id.add continuous_const))
  have hmin : g θ = -2 * Real.sqrt (1 - Real.cos 1) := by
    simp only [g, heq, Real.Angle.cos_coe_pi, mul_neg, mul_one]
    linarith [amplitude_identity]
  have ht0 : g θ < b := by rw [hmin]; exact hb
  have ht : ∀ᶠ z in 𝓝 θ, g z < b :=
    (isOpen_lt hg continuous_const).mem_nhds ht0
  have hf := (angle_cluster θ).frequently ht
  rw [frequently_atTop] at hf
  obtain ⟨n, hn, hgn⟩ := hf (N + 1)
  refine ⟨n, by omega, ?_⟩
  have hgn' : g (((n : ℝ)) : Real.Angle) =
      (Real.cos ((n : ℝ) + 1) + Real.sin ((n : ℝ) + 1)) -
        (Real.cos (n : ℝ) + Real.sin (n : ℝ)) := by
    simp only [g, ← Real.Angle.coe_add, Real.Angle.cos_coe]
    rw [phase_identity]
    have hr : (n : ℝ) + (1 / 2 + Real.pi / 4) = (n : ℝ) + 1 / 2 + Real.pi / 4 := by ring
    rw [hr]
  linarith

end RecordLows


open OMA.S_oeis_a299640

theorem OMA.solution : type_of% @OMA.S_oeis_a299640.main := by
  have hstep : ∀ n : ℕ, ∃ m, n < m ∧ d m < d n := by
    intro n
    have hn : -2 * Real.sqrt (1 - Real.cos 1) < d n := by
      simpa only [d] using RecordLows.value_gt n
    obtain ⟨m, hnm, hm⟩ := RecordLows.near_lower (d n) hn n
    exact ⟨m, hnm, by simpa only [d] using hm⟩
  have hbound : ∀ n : ℕ, -2 * Real.sqrt (1 - Real.cos 1) ≤ d n := by
    intro n
    exact le_of_lt (by simpa only [d] using RecordLows.value_gt n)
  have hnear : ∀ b : ℝ, -2 * Real.sqrt (1 - Real.cos 1) < b → ∃ n, d n < b := by
    intro b hb
    obtain ⟨n, _, hn⟩ := RecordLows.near_lower b hb 0
    exact ⟨n, by simpa only [d] using hn⟩
  have ha : ∀ n : ℕ, a n = RecordLows.index d n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [a, RecordLows.index, ih]
  have heq : (fun n => d (a n)) = fun n => d (RecordLows.index d n) := by
    funext n
    rw [ha n]
  rw [heq]
  exact RecordLows.tendsto_records d _ hstep hbound hnear

