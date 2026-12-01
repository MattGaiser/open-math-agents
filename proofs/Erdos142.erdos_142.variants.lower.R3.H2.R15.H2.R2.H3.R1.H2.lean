import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open scoped BigOperators

theorem m1_dyadic_envelope_partial (S : Set ℕ) [DecidablePred (· ∈ S)]
    (b : ℕ → ℝ) (hb : Summable b)
    (hcount : ∀ t : ℕ, (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter (· ∈ S)).card : ℝ) ≤
      (2 : ℝ) ^ t * b t)
    (A : Finset ℕ) (hAS : (A : Set ℕ) ⊆ S) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ≤ ∑' t, b t := by
  classical
  have hb0 (t : ℕ) : 0 ≤ b t := by
    have hp : 0 < (2 : ℝ) ^ t := by positivity
    have hc : (0 : ℝ) ≤
        (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter (· ∈ S)).card : ℝ) :=
      Nat.cast_nonneg _
    by_contra h
    have hh := mul_neg_of_pos_of_neg hp (lt_of_not_ge h)
    linarith only [hc, hcount t, hh]
  let T : ℕ → Finset ℕ := fun t =>
    A.filter (fun n : ℕ => n ≠ 0 ∧ Nat.log 2 n = t)
  have hblock (t : ℕ) : (∑ n ∈ T t, (n : ℝ)⁻¹) ≤ b t := by
    have hp : 0 < (2 : ℝ) ^ t := by positivity
    have hsub : T t ⊆ (Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter (· ∈ S) := by
      intro n hn
      obtain ⟨hnA, hn0, he⟩ := Finset.mem_filter.mp hn
      have hl := Nat.pow_log_le_self 2 hn0
      have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      rw [he] at hl hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl, hu⟩, hAS hnA⟩
    have hc : ((T t).card : ℝ) ≤ (2 : ℝ) ^ t * b t := by
      have hcc : ((T t).card : ℝ) ≤
          (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter (· ∈ S)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcc.trans (hcount t)
    calc
      _ ≤ ∑ _n ∈ T t, ((2 : ℝ) ^ t)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hh := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hn)).1).1
        have hr : (2 : ℝ) ^ t ≤ (n : ℝ) := by exact_mod_cast hh
        simpa only [one_div] using one_div_le_one_div_of_le hp hr
      _ = ((T t).card : ℝ) * ((2 : ℝ) ^ t)⁻¹ := by simp
      _ ≤ ((2 : ℝ) ^ t * b t) * ((2 : ℝ) ^ t)⁻¹ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = b t := by field_simp
  let M := ∑ n ∈ A, n
  let I := Finset.range (M + 1)
  have hpart : (∑ t ∈ I, ∑ n ∈ T t, (n : ℝ)⁻¹) = ∑ n ∈ A, (n : ℝ)⁻¹ := by
    simp only [T, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hnM : n ≤ M := Finset.single_le_sum (fun a _ha => Nat.zero_le a) hn
      have hm : Nat.log 2 n ∈ I := by
        exact Finset.mem_range.mpr ((Nat.log_le_self 2 n).trans_lt (by omega))
      simp [hn0, hm]
  calc
    _ = ∑ t ∈ I, ∑ n ∈ T t, (n : ℝ)⁻¹ := hpart.symm
    _ ≤ ∑ t ∈ I, b t := Finset.sum_le_sum (fun t _ht => hblock t)
    _ ≤ ∑' t, b t := hb.sum_le_tsum I (fun t _ht => hb0 t)

theorem m1_dyadic_subtype (S : Set ℕ) [DecidablePred (· ∈ S)]
    (b : ℕ → ℝ) (hb : Summable b)
    (hcount : ∀ t : ℕ, (((Finset.Ico (2 ^ t) (2 ^ (t + 1))).filter (· ∈ S)).card : ℝ) ≤
      (2 : ℝ) ^ t * b t) :
    Summable (fun x : S => (x.val : ℝ)⁻¹) := by
  classical
  apply summable_of_sum_le (c := ∑' t, b t) (fun x => by positivity)
  intro F
  let A : Finset ℕ := F.image (fun x : S => x.val)
  have hAS : (A : Set ℕ) ⊆ S := by
    intro n hn
    obtain ⟨x, _hx, he⟩ := Finset.mem_image.mp hn
    exact he ▸ x.property
  have hh := m1_dyadic_envelope_partial S b hb hcount A hAS
  have he : (∑ n ∈ A, (n : ℝ)⁻¹) = ∑ x ∈ F, (x.val : ℝ)⁻¹ := by
    dsimp only [A]
    rw [Finset.sum_image]
    intro x _hx y _hy hxy
    exact Subtype.ext hxy
  rw [he] at hh
  exact hh
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R2_H3_R1.H2 := by
  exact m1_dyadic_subtype
