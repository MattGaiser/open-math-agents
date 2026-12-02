import OMAStatements.S_arxiv_2003_10940

/- Credit: @MattGaiser. Independent direct finite-sum lower bound and explicit
parameter construction for the registered scalar target. Statement:
@marcusbuffett #91951. Source: Diening–Kreuzer, DOI10.1515/cmam-2020-0041.
The adaptive mesh and PDE parts of the paper are outside this scalar model. -/

namespace Dorfler200310940
open Finset Filter Real
open scoped Topology

private lemma large_sum (s C : ℝ) (hs : 0 < s) :
    ∃ M : ℕ, 0 < M ∧ C < ∑ j ∈ range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j := by
  let c : ℝ := (2 : ℝ) ^ (-s)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (C / c))
  have hM1 : (1 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM0 : 0 < M := by exact_mod_cast (lt_trans (by norm_num : (0:ℝ)<1) hM1)
  have hMr : (0 : ℝ) < M := by positivity
  have hMC : C < M * c := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  refine ⟨M,hM0,hMC.trans_le ?_⟩
  let q : ℝ := (2 : ℝ) ^ (-s / (M : ℝ))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show -s / (M : ℝ) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by linarith) hMr.le)
  have hqM : q ^ M = c := by
    dsimp [q,c]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1
    field_simp
  calc
    M * c = ∑ _j ∈ range M, c := by simp
    _ ≤ ∑ j ∈ range M, q ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← hqM]
      exact pow_le_pow_of_le_one hq0 hq1 (Nat.le_of_lt (Finset.mem_range.mp hj))

private lemma parameter (θ ε S : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hS : 1 + 1 / θ + 1 / ε < S) :
    ∃ κ : ℝ, 0 < κ ∧ κ < θ ∧ θ < κ + ε ∧ κ + (1-κ) / S = θ := by
  have hθi : 0 < 1 / θ := by positivity
  have hεi : 0 < 1 / ε := by positivity
  have hS1 : 1 < S := by linarith
  have hSm : 0 < S - 1 := by linarith
  have hnum : 0 < θ*S-1 := by
    have hh : 1 / θ < S := by linarith
    have := (div_lt_iff₀ hθ).mp hh
    nlinarith
  refine ⟨(θ*S-1)/(S-1),div_pos hnum hSm,?_,?_,?_⟩
  · apply (div_lt_iff₀ hSm).2
    nlinarith
  · have hh : 1 / ε < S - 1 := by linarith
    have hh' := (div_lt_iff₀ hε).mp hh
    have hk : θ - ε < (θ*S-1)/(S-1) := by
      apply (lt_div_iff₀ hSm).2
      nlinarith
    linarith
  · field_simp
    <;> ring

private lemma rate_unbounded (M : ℕ) (α s : ℝ) (hM : 0 < M)
    (hs : 0 < s) (ha : α * (M : ℝ) < s)
    (N E : ℕ → ℝ) (hN : ∀ l, (M : ℝ) * 2^l ≤ N l)
    (hE : ∀ l, E l = ((2 : ℝ) ^ (-(α*(M : ℝ) + s)))^l) :
    ∀ B : ℝ, ∃ l, B < (N l)^(2*s) * E l := by
  let R : ℝ := (2 : ℝ) ^ (s-α*(M : ℝ))
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) (by linarith)
  have hMp : (1 : ℝ) ≤ (M : ℝ)^(2*s) :=
    Real.one_le_rpow (by exact_mod_cast hM : (1:ℝ)≤M) (by linarith)
  have hp (l : ℕ) : ((2:ℝ)^l)^(2*s) = ((2:ℝ)^(2*s))^l := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), mul_comm (l:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have hb : (2:ℝ)^(2*s) * (2:ℝ)^(-(α*(M:ℝ)+s)) = R := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hcalc (l : ℕ) :
      ((M : ℝ)*2^l)^(2*s) * ((2:ℝ)^(-(α*(M:ℝ)+s)))^l =
        (M:ℝ)^(2*s) * R^l := by
    rw [Real.mul_rpow (by positivity : (0:ℝ)≤M) (by positivity), hp, mul_assoc,
      ← mul_pow, hb]
  intro B
  obtain ⟨l,hl⟩ : ∃ l : ℕ, B < R^l :=
    ((tendsto_pow_atTop_atTop_of_one_lt hR).eventually (eventually_gt_atTop B)).exists
  refine ⟨l, hl.trans_le ?_⟩
  calc
    R^l ≤ (M:ℝ)^(2*s)*R^l := le_mul_of_one_le_left (by positivity) hMp
    _ = ((M:ℝ)*2^l)^(2*s) * E l := by rw [hE, hcalc]
    _ ≤ (N l)^(2*s) * E l :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (hN l) (by linarith))
        (by rw [hE]; positivity)

 theorem whole : ∀ θ ε s : ℝ, 0 < θ → θ < 1 → 0 < ε → 0 < s →
    ∃ (M : ℕ) (κ α : ℝ), 0 < M ∧ 0 < κ ∧ κ < θ ∧ θ < κ + ε ∧
      0 < α ∧ α * (M : ℝ) < s ∧
      (let S := ∑ j ∈ range M, ((2 : ℝ) ^ (-s / (M : ℝ))) ^ j
       κ + (1-κ) / S = θ) ∧
      ∀ N E : ℕ → ℝ,
        (∀ l, (M : ℝ) * 2^l ≤ N l) →
        (∀ l, E l = ((2 : ℝ) ^ (-(α*(M : ℝ) + s)))^l) →
        ∀ B : ℝ, ∃ l, B < (N l)^(2*s) * E l := by
  intro θ ε s hθ hθ1 hε hs
  obtain ⟨M,hM,hS⟩ := large_sum s (1+1/θ+1/ε) hs
  obtain ⟨κ,hκ,hκθ,hθε,heq⟩ := parameter θ ε _ hθ hθ1 hε hS
  let α : ℝ := s/(2*(M:ℝ))
  have hMr : (0:ℝ)<M := by positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hαM : α*(M:ℝ) = s/2 := by dsimp [α]; field_simp <;> ring
  have hαMs : α*(M:ℝ)<s := by rw [hαM]; linarith
  exact ⟨M,κ,α,hM,hκ,hκθ,hθε,hα,hαMs,heq,
    fun N E hN hE => rate_unbounded M α s hM hs hαMs N E hN hE⟩

end Dorfler200310940

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10940.main :=
  Dorfler200310940.whole
