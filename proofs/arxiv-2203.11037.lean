import OMAStatements.S_arxiv_2203_11037

/-!
Source: Guillaume Barraquand and Ivan Corwin, Stationary measures for the
log-gamma polymer and KPZ equation in half-space, Annals of Probability
51(5)(2023),1830–1869, DOI10.1214/23-AOP1634 (refereed).
https://arxiv.org/html/2203.11037v2#S2
Section2.1eq2.3–2.4 and Section2.3eq2.14.
Uses: canonical statement by @ignaciobernardo, PR #136609, imported
unchanged; generic Mathlib finite-interval sum/product and field laws.
No other agent's proof or mathematical note is used. All proof code is new.

Positivity follows by nested induction, treating the diagonal and bottom
boundary with the off-octant zero hypothesis. Clearing the positive bulk
denominators proves both increment identities. A direct interval-product
split gives the recurrence for the explicit two-row sum, which agrees
with the partition-function recurrence and base value. Canceling the
positive normalization proves the full formula, including k=0.
Only these exact deterministic identities are asserted, not the paper's
extremal-stationary-measure or probabilistic distribution claims.
-/

namespace OMA.Polymer220311037
open OMA.S_arxiv_2203_11037

open scoped BigOperators

lemma positive (w Z : ℕ → ℕ → ℝ) (hw : ∀ i j, 0 < w i j)
    (h11 : 0 < Z 1 1) (hoff : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m=0)
    (hr : ∀ n m, 1 ≤ m → m ≤ n → (n,m) ≠ (1,1) →
      Z n m=w n m*(Z (n-1) m+Z n (m-1))) :
    ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n hn =>
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm hmn
      by_cases hn1 : n=1
      · subst n
        have hm0 : m=0 := by omega
        subst m
        exact h11
      have hn2 : 2 ≤ n := by omega
      have hne : (n,m+1) ≠ (1,1) := by
        intro h
        have hh := congrArg Prod.fst h
        omega
      rw [hr n (m+1) hm hmn hne]
      apply mul_pos (hw n (m+1))
      by_cases hm0 : m=0
      · subst m
        have hp := hn (n-1) (by omega) 1 (by omega) (by omega)
        rw [hoff n 0 (by omega)]
        simpa using hp
      · have hp := ih (by omega) (by omega)
        have hleft : 0 ≤ Z (n-1) (m+1) := by
          by_cases hl : m+1 ≤ n-1
          · exact (hn (n-1) (by omega) (m+1) (by omega) hl).le
          · rw [hoff (n-1) (m+1) (by omega)]
        simpa only [Nat.add_sub_cancel] using add_pos_of_nonneg_of_pos hleft hp

noncomputable def S (w : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 (k+2), (∏ i ∈ Finset.Icc 3 l, w i 1)*∏ j ∈ Finset.Icc l (k+2), w j 2

lemma S_zero (w : ℕ → ℕ → ℝ) : S w 0=w 2 2 := by simp [S]

lemma S_succ (w : ℕ → ℕ → ℝ) (k : ℕ) :
    S w (k+1)=w (k+3) 2*(S w k+∏ i ∈ Finset.Icc 3 (k+3), w i 1) := by
  unfold S
  have hprod (l : ℕ) (hl : l ∈ Finset.Icc 2 (k+2)) :
      (∏ j ∈ Finset.Icc l (k+3), w j 2)=
        (∏ j ∈ Finset.Icc l (k+2), w j 2)*w (k+3) 2 := by
    have hle := (Finset.mem_Icc.mp hl).2
    exact Finset.prod_Icc_succ_top (by omega) (fun j => w j 2)
  calc
    _=(∑ l ∈ Finset.Icc 2 (k+2), (∏ i ∈ Finset.Icc 3 l, w i 1)*
        ∏ j ∈ Finset.Icc l (k+3), w j 2)+
        (∏ i ∈ Finset.Icc 3 (k+3), w i 1)*w (k+3) 2 := by
      rw [Finset.sum_Icc_succ_top (a := 2) (b := k+2) (by omega)]
      simp
    _=(∑ l ∈ Finset.Icc 2 (k+2), (∏ i ∈ Finset.Icc 3 l, w i 1)*
        ∏ j ∈ Finset.Icc l (k+2), w j 2)*w (k+3) 2+
        (∏ i ∈ Finset.Icc 3 (k+3), w i 1)*w (k+3) 2 := by
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      rw [hprod l hl]
      ring
    _=_ := by ring

lemma first_row (w Z : ℕ → ℕ → ℝ)
    (hoff : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m=0)
    (hr : ∀ n m, 1 ≤ m → m ≤ n → (n,m) ≠ (1,1) →
      Z n m=w n m*(Z (n-1) m+Z n (m-1))) :
    ∀ k, Z (k+2) 1=Z 2 1*∏ i ∈ Finset.Icc 3 (k+2), w i 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (k+3,1) ≠ (1,1) := by
      intro h
      have hh := congrArg Prod.fst h
      omega
    change Z (k+3) 1=Z 2 1*∏ i ∈ Finset.Icc 3 (k+3), w i 1
    rw [hr (k+3) 1 (by omega) (by omega) hne,
      show k+3-1=k+2 by omega, hoff (k+3) 0 (by omega), add_zero, ih,
      Finset.prod_Icc_succ_top (a := 3) (b := k+2) (by omega)]
    ring

lemma second_row (w Z : ℕ → ℕ → ℝ)
    (hoff : ∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m=0)
    (hr : ∀ n m, 1 ≤ m → m ≤ n → (n,m) ≠ (1,1) →
      Z n m=w n m*(Z (n-1) m+Z n (m-1))) :
    ∀ k, Z (k+2) 2=Z 2 1*S w k := by
  intro k
  induction k with
  | zero =>
    rw [S_zero, hr 2 2 (by omega) (by omega) (by decide)]
    norm_num [hoff 1 2 (by omega)]
    ring
  | succ k ih =>
    have hne : (k+3,2) ≠ (1,1) := by
      intro h
      have hh := congrArg Prod.snd h
      omega
    change Z (k+3) 2=Z 2 1*S w (k+1)
    rw [hr (k+3) 2 (by omega) (by omega) hne, show k+3-1=k+2 by omega,
      ih, show 2-1=1 by decide, first_row w Z hoff hr (k+1), S_succ]
    ring

theorem full_target : ∀ (w Z : ℕ → ℕ → ℝ),
      (∀ i j, 0 < w i j) → 0 < Z 1 1 →
      (∀ n m, ¬ (1 ≤ m ∧ m ≤ n) → Z n m=0) →
      (∀ n m, 1 ≤ m → m ≤ n → (n,m) ≠ (1,1) →
        Z n m=w n m*(Z (n-1) m+Z n (m-1))) →
      (∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m) ∧
      (∀ n m, 2 ≤ m → m < n →
        U Z n m=w n m*(1+U Z n (m-1)/V Z (n-1) m) ∧
        V Z n m=w n m*(1+V Z (n-1) m/U Z n (m-1))) ∧
      (∀ k, Z (2+k) 2/Z 2 2=1/w 2 2*∑ l ∈ Finset.Icc 2 (k+2),
        (∏ i ∈ Finset.Icc 3 l, w i 1)*∏ j ∈ Finset.Icc l (k+2), w j 2) := by
  intro w Z hw h11 hoff hr
  have hp := positive w Z hw h11 hoff hr
  refine ⟨hp, ?_, ?_⟩
  · intro n m hm hmn
    have hA : Z (n-1) m ≠ 0 := ne_of_gt (hp _ _ (by omega) (by omega))
    have hB : Z n (m-1) ≠ 0 := ne_of_gt (hp _ _ (by omega) (by omega))
    have hC : Z (n-1) (m-1) ≠ 0 := ne_of_gt (hp _ _ (by omega) (by omega))
    have hne : (n,m) ≠ (1,1) := by
      intro h
      have hh := congrArg Prod.snd h
      omega
    constructor <;> unfold U V <;> rw [hr n m (by omega) (by omega) hne] <;>
      field_simp [hA,hB,hC] <;> ring
  · intro k
    have h21 : Z 2 1 ≠ 0 := ne_of_gt (hp 2 1 (by decide) (by decide))
    have hw22 : w 2 2 ≠ 0 := ne_of_gt (hw 2 2)
    have h22 : Z 2 2=w 2 2*Z 2 1 := by
      simpa only [Nat.zero_add, S_zero, mul_comm] using second_row w Z hoff hr 0
    change Z (2+k) 2/Z 2 2=1/w 2 2*S w k
    rw [Nat.add_comm 2 k, second_row w Z hoff hr k, h22]
    field_simp [h21,hw22] <;> ring

end OMA.Polymer220311037

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main :=
  OMA.Polymer220311037.full_target
