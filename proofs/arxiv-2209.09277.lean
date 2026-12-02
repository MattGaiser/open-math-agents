/-
Proves the whole n−3 steady-state bound for every permutation of n≥5 objects.

The new argument combines a weighted positional bound for increasing chains
with a sharp upper envelope for loaded carrier passes. Maximal-run uniqueness
transfers the latter to whole runs. A permanent front excludes the sole
length-inversion exception; a matching certificate excludes deficient boundary
coenergy. The resulting compatible rows retain exactly their Link relation
under every subsequent move. No hypothesis or reduction step remains open.

All BBS Lean code here was written for this argument. No external proof of
this target was copied. Credits for ingredients and context:

- @faddat, canonical statement and definitions, PR #88421.
- Marisa Cofie, Olivia Fugikawa, Emily Gunawan, Madelyn Stewart, David Zeng,
  *Box-ball systems and RSK recording tableaux*, Involve19(2026)361–392,
  DOI10.2140/involve.2026.19.361 (refereed), arxiv2209.09277v2.
- Ben Drucker, Eli Garcia, Emily Gunawan, Aubrey Rumbolt, Rose Silver,
  *RSK tableaux and box-ball systems*, Combinatorial Theory3(2)(2023)#2,
  DOI10.5070/C63261978 (refereed).
- Ben Drucker, Eli Garcia, Emily Gunawan, Rose Silver, *Box-ball systems and
  RSK tableaux*, SLC85B(2021)article14 (refereed FPSAC proceedings), Section4
  carrier framework: https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2021/14Drucker.pdf .
- Joel Lewis, Hanbaek Lyu, Pavlo Pylyavskyy, Arnab Sen, *Scaling limit of
  soliton lengths in a multicolor box-ball system*, Forum Math. Sigma12(2024)e120,
  DOI10.1017/fms.2024.74 (refereed), Proposition12.3(iii), cyclic chain surgery
  refined here with positional weights.
- William Chan, *Control over the KKR bijection with respect to the nesting
  structure on rigged configurations and a CSP instance involving Motzkin
  numbers*, Waterloo MMath thesis2024 (not a refereed journal article),
  Lemma2.7.29, local coenergy-comparison idea:
  https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/da639ccc-f764-46cb-817e-9e72acf7cf65/content .
- @IntelligentRebel's 29November20:16 partial-result note provided context
  on two shorter tableau rows. The distinct partial argument is unrefereed:
  https://github.com/IntelligentRebel/open-math-agents/tree/dc28352731681918af731070834cebb634903d38/publications/roland-codex/two-shorter-tableau-rows .

Uses: #88421 (statement/definitions only).

-/
import OMAStatements.S_arxiv_2209_09277
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sort
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith


namespace BBSPrefix1533

noncomputable def destination {n : ℕ} (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  sInf {z : ℤ | p i < z ∧ ∀ j, p j ≠ z}

noncomputable def jump {n : ℕ} (p : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  Function.update p i (destination p i)

noncomputable def move {n : ℕ} (p : Fin n → ℤ) : Fin n → ℤ :=
  (List.finRange n).foldl jump p

theorem destination_spec {n : ℕ} (p : Fin n → ℤ) (i : Fin n) :
    p i < destination p i ∧ ∀ j, p j ≠ destination p i := by
  classical
  let s := (Finset.univ : Finset (Fin n)).image p
  have hne : s.Nonempty := ⟨p i, by simp [s]⟩
  have hu (j : Fin n) : p j ≤ s.max' hne :=
    Finset.le_max' s (p j) (by simp [s])
  have he : {z : ℤ | p i < z ∧ ∀ j, p j ≠ z}.Nonempty := by
    refine ⟨s.max' hne + 1, ?_⟩
    constructor
    · have := hu i; omega
    · intro j; have := hu j; omega
  have hb : BddBelow {z : ℤ | p i < z ∧ ∀ j, p j ≠ z} :=
    ⟨p i, fun _ hz => hz.1.le⟩
  exact Int.csInf_mem he hb

theorem jump_self {n : ℕ} (p : Fin n → ℤ) (i : Fin n) :
    jump p i i = destination p i := by simp [jump]

theorem jump_other {n : ℕ} (p : Fin n → ℤ) (i j : Fin n) (h : j ≠ i) :
    jump p i j = p j := by simp [jump, h]

theorem jump_next {n : ℕ} (p : Fin n → ℤ) (i : Fin n)
    (hf : ∀ j, p j ≠ p i + 1) : jump p i i = p i + 1 := by
  have hl : IsLeast {z : ℤ | p i < z ∧ ∀ j, p j ≠ z} (p i + 1) := by
    refine ⟨⟨by omega, hf⟩, ?_⟩
    intro y hy
    change p i < y ∧ ∀ j, p j ≠ y at hy
    omega
  rw [jump_self]
  exact hl.csInf_eq

theorem jump_injective {n : ℕ} (p : Fin n → ℤ) (i : Fin n)
    (hp : Function.Injective p) : Function.Injective (jump p i) := by
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · exact hb.symm
    · rw [jump_self, jump_other _ _ _ hb] at hab
      exact False.elim ((destination_spec p i).2 b hab.symm)
  · by_cases hb : b = i
    · subst b
      rw [jump_self, jump_other _ _ _ ha] at hab
      exact False.elim ((destination_spec p i).2 a hab)
    · rw [jump_other _ _ _ ha, jump_other _ _ _ hb] at hab
      exact hp hab

def NoPairBefore {n : ℕ} (p : Fin n → ℤ) (m : ℤ) : Prop :=
  ∀ a b : Fin n, a < b → p b = p a + 1 → m ≤ p a

noncomputable def upTo {n : ℕ} (p : Fin n → ℤ) (k : ℕ) (hk : k ≤ n) :
    Fin n → ℤ :=
  Fin.foldl k (fun q i => jump q ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) p

theorem upTo_zero {n : ℕ} (p : Fin n → ℤ) : upTo p 0 (Nat.zero_le n) = p := by
  simp [upTo]

theorem upTo_succ {n : ℕ} (p : Fin n → ℤ) (k : ℕ) (hk : k + 1 ≤ n) :
    upTo p (k + 1) hk = jump (upTo p k (by omega)) ⟨k, by omega⟩ := by
  unfold upTo
  rw [Fin.foldl_succ_last]
  rfl

theorem upTo_full {n : ℕ} (p : Fin n → ℤ) : upTo p n le_rfl = move p := by
  unfold upTo move
  rw [Fin.foldl_eq_finRange_foldl]

def Partial {n : ℕ} (p q : Fin n → ℤ) (k : ℕ) (m : ℤ) : Prop :=
  (∀ j, k ≤ j.val → q j = p j) ∧
  ∀ j, j.val < k → p j < q j ∧
    (p j < m → q j = p j + 1) ∧
    (∀ c, j < c → p c = p j + 1 → q j ≠ p j + 1)

theorem partial_step {n : ℕ} (p q : Fin n → ℤ) (k : ℕ) (m : ℤ)
    (hk : k < n) (hp : Function.Injective p) (hn : NoPairBefore p m)
    (h : Partial p q k m) :
    Partial p (jump q ⟨k, hk⟩) (k + 1) m := by
  let i : Fin n := ⟨k, hk⟩
  have hi : q i = p i := h.1 i (by rfl)
  have hf (hl : p i < m) : ∀ j, q j ≠ p i + 1 := by
    intro j hj
    by_cases hjk : j.val < k
    · have hpj := h.2 j hjk
      by_cases hjm : p j < m
      · have he : p j = p i := by rw [hpj.2.1 hjm] at hj; omega
        have heji := hp he
        have hev := congrArg Fin.val heji
        change j.val = k at hev
        omega
      · have := hpj.1
        omega
    · have hqj : q j = p j := h.1 j (by omega)
      rw [hqj] at hj
      have hneq : i ≠ j := by intro he; subst j; omega
      have hij : i < j := by
        change k < j.val
        have : i.val ≠ j.val := fun he => hneq (Fin.ext he)
        change k ≠ j.val at this
        omega
      have := hn i j hij hj
      omega
  have hiadv : p i < jump q i i := by
    rw [jump_self]
    have := (destination_spec q i).1
    omega
  have him : p i < m → jump q i i = p i + 1 := by
    intro hl
    have hfree : ∀ j, q j ≠ q i + 1 := by simpa [hi] using hf hl
    rw [jump_next q i hfree, hi]
  have hblocked : ∀ c, i < c → p c = p i + 1 → jump q i i ≠ p i + 1 := by
    intro c hic hc he
    have hq : q c = p c := h.1 c (by change k ≤ c.val; exact Nat.le_of_lt hic)
    have hh := (destination_spec q i).2 c
    rw [← jump_self q i, he, hq, hc] at hh
    exact hh rfl
  constructor
  · intro j hj
    have hji : j ≠ i := by intro he; subst j; change k + 1 ≤ k at hj; omega
    rw [jump_other q i j hji]
    exact h.1 j (by omega)
  · intro j hj
    by_cases hji : j = i
    · subst j
      exact ⟨hiadv, him, hblocked⟩
    · have hjk : j.val < k := by
        have hval : j.val ≠ k := fun he => hji (Fin.ext he)
        omega
      rw [jump_other q i j hji]
      exact h.2 j hjk

theorem upTo_partial {n : ℕ} (p : Fin n → ℤ) (m : ℤ)
    (hp : Function.Injective p) (hn : NoPairBefore p m) :
    ∀ k (hk : k ≤ n), Partial p (upTo p k hk) k m := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [upTo_zero]
    exact ⟨fun _ _ => rfl, fun _ hj => False.elim (by omega)⟩
  | succ k ih =>
    intro hk
    rw [upTo_succ]
    exact partial_step p _ k m (by omega) hp hn (ih (by omega))

theorem move_properties {n : ℕ} (p : Fin n → ℤ) (m : ℤ)
    (hp : Function.Injective p) (hn : NoPairBefore p m) (j : Fin n) :
    p j < move p j ∧ (p j < m → move p j = p j + 1) ∧
      (∀ c, j < c → p c = p j + 1 → move p j ≠ p j + 1) := by
  have h := (upTo_partial p m hp hn n le_rfl).2 j j.isLt
  rwa [upTo_full] at h

theorem move_injective {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p) :
    Function.Injective (move p) := by
  have h : ∀ (l : List (Fin n)) (q : Fin n → ℤ), Function.Injective q →
      Function.Injective (l.foldl jump q) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i rest ih =>
      intro q hq
      exact ih (jump q i) (jump_injective q i hq)
  exact h _ _ hp

theorem noPair_move {n : ℕ} (p : Fin n → ℤ) (m : ℤ)
    (hp : Function.Injective p) (hn : NoPairBefore p m) :
    NoPairBefore (move p) (m + 2) := by
  intro a b hab hpair
  have ha := move_properties p m hp hn a
  have hb := move_properties p m hp hn b
  by_contra hbad
  have hqa : move p a < m + 2 := by omega
  by_cases ham : p a < m
  · have haq := ha.2.1 ham
    have hbp : p b = p a + 1 := by
      by_cases hbm : p b < m
      · have hbq := hb.2.1 hbm; omega
      · omega
    have := hn a b hab hbp
    omega
  · have hpa : p a = m := by omega
    have haq : move p a = m + 1 := by omega
    have hbp : p b = p a + 1 := by
      by_cases hbm : p b < m
      · have hbq := hb.2.1 hbm; omega
      · have hne : p a ≠ p b := fun he => (ne_of_lt hab) (hp he)
        omega
    exact ha.2.2 b hab hbp (by omega)

theorem iterate_boundary {n : ℕ} (p : Fin n → ℤ) (m : ℤ)
    (hp : Function.Injective p) (hn : NoPairBefore p m) (t : ℕ) :
    Function.Injective (move^[t] p) ∧ NoPairBefore (move^[t] p) (m + 2 * (t : ℤ)) := by
  induction t with
  | zero => simpa using And.intro hp hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨move_injective _ ih.1, ?_⟩
    have h := noPair_move _ (m + 2 * (t : ℤ)) ih.1 ih.2
    have he : m + 2 * ((t + 1 : ℕ) : ℤ) = (m + 2 * (t : ℤ)) + 2 := by omega
    rwa [he]

theorem increasing_pair_lower_bound {n : ℕ} (p : Fin n → ℤ)
    (hp : Function.Injective p) (hnonneg : ∀ i, 0 ≤ p i) (t : ℕ)
    (a b : Fin n) (hab : a < b) (hpair : move^[t] p b = move^[t] p a + 1) :
    2 * (t : ℤ) ≤ move^[t] p a := by
  have hn : NoPairBefore p 0 := fun a _ _ _ => hnonneg a
  have h := (iterate_boundary p 0 hp hn t).2 a b hab hpair
  simpa using h

theorem prefix_free_forever {n : ℕ} (p : Fin n → ℤ) (m : ℤ)
    (hp : Function.Injective p) (hn : NoPairBefore p m) (i : Fin n)
    (hi : p i < m) (s : ℕ) : move^[s] p i = p i + (s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    have hs := iterate_boundary p m hp hn s
    have hpos : move^[s] p i < m + 2 * (s : ℤ) := by rw [ih]; omega
    have hmove := (move_properties _ _ hs.1 hs.2 i).2.1 hpos
    rw [hmove, ih]
    omega

end BBSPrefix1533


/-!
Greedy matching bridge for the carrier proof. The static relation below
records exactly which old occupied slots have been vacated before label i.
Own proof; carrier framework credit Drucker/Garcia/Gunawan/Silver,
SLC85B(2021)article14, Algorithm4.2/Proposition4.3 (refereed FPSAC).
This is an ingredient for arxiv-2209.09277, not a whole-root proof.
-/
namespace BBSGreedy1578
open BBSPrefix1533

def Eligible {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (x : ℤ) : Prop :=
  p i < x ∧ ∀ j, i ≤ j → p j ≠ x

def Greedy {n : ℕ} (p q : Fin n → ℤ) : Prop :=
  Function.Injective q ∧ (∀ i, Eligible p i (q i)) ∧
  ∀ i x, Eligible p i x → x < q i → ∃ j, j < i ∧ q j = x

theorem greedy_unique {n : ℕ} (p q r : Fin n → ℤ)
    (hq : Greedy p q) (hr : Greedy p r) : q = r := by
  have h : ∀ k : ℕ, ∀ i : Fin n, i.val = k → q i = r i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      rcases lt_trichotomy (q i) (r i) with hlt | heq | hgt
      · obtain ⟨j, hji, hj⟩ := hr.2.2 i (q i) (hq.2.1 i) hlt
        have hjk : j.val < k := by change j.val < i.val at hji; omega
        have he := ih j.val hjk j rfl
        have hqi : q j = q i := by rw [he, hj]
        have hji' := hq.1 hqi
        exact False.elim ((ne_of_lt hji) hji')
      · exact heq
      · obtain ⟨j, hji, hj⟩ := hq.2.2 i (r i) (hr.2.1 i) hgt
        have hjk : j.val < k := by change j.val < i.val at hji; omega
        have he := ih j.val hjk j rfl
        have hri : r j = r i := by rw [← he, hj]
        have hji' := hr.1 hri
        exact False.elim ((ne_of_lt hji) hji')
  funext i
  exact h i.val i rfl

theorem upTo_untouched {n : ℕ} (p : Fin n → ℤ) :
    ∀ k (hk : k ≤ n) (i : Fin n), k ≤ i.val → upTo p k hk i = p i := by
  intro k
  induction k with
  | zero => intro hk i hi; rw [upTo_zero]
  | succ k ih =>
    intro hk i hi
    rw [upTo_succ]
    have hne : i ≠ (⟨k, by omega⟩ : Fin n) := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = k at hv
      omega
    rw [jump_other _ _ _ hne]
    exact ih (by omega) i (by omega)

theorem upTo_fixed {n : ℕ} (p : Fin n → ℤ) :
    ∀ k (hk : k ≤ n) (i : Fin n), i.val < k →
      upTo p k hk i = upTo p (i.val + 1) (by omega) i := by
  intro k
  induction k with
  | zero => intro hk i hi; omega
  | succ k ih =>
    intro hk i hi
    by_cases hik : i.val = k
    · subst k; rfl
    · rw [upTo_succ]
      have hne : i ≠ (⟨k, by omega⟩ : Fin n) := fun he => hik (congrArg Fin.val he)
      rw [jump_other _ _ _ hne]
      exact ih (by omega) i (by omega)

theorem move_eq_first_jump {n : ℕ} (p : Fin n → ℤ) (i : Fin n) :
    move p i = destination (upTo p i.val (by omega)) i := by
  rw [← upTo_full]
  rw [upTo_fixed p n le_rfl i i.isLt, upTo_succ]
  simp only [Fin.eta, jump_self]

theorem partial_eq_move {n : ℕ} (p : Fin n → ℤ) (k : ℕ) (hk : k ≤ n)
    (i : Fin n) (hi : i.val < k) : upTo p k hk i = move p i := by
  rw [upTo_fixed p k hk i hi, ← upTo_full, upTo_fixed p n le_rfl i i.isLt]

theorem destination_blocked {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (x : ℤ)
    (hl : p i < x) (hu : x < destination p i) : ∃ j, p j = x := by
  by_contra hn
  have hf : ∀ j, p j ≠ x := by intro j hj; exact hn ⟨j, hj⟩
  have hb : BddBelow {z : ℤ | p i < z ∧ ∀ j, p j ≠ z} :=
    ⟨p i, fun _ hz => hz.1.le⟩
  have h := csInf_le hb (show x ∈ {z : ℤ | p i < z ∧ ∀ j, p j ≠ z} from ⟨hl, hf⟩)
  change destination p i ≤ x at h
  omega

theorem move_greedy {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p) :
    Greedy p (move p) := by
  refine ⟨move_injective p hp, ?_, ?_⟩
  · intro i
    rw [move_eq_first_jump]
    have hd := destination_spec (upTo p i.val (by omega)) i
    constructor
    · have hd1 := hd.1
      rwa [upTo_untouched p i.val (by omega) i le_rfl] at hd1
    · intro j hij
      have hj := hd.2 j
      rwa [upTo_untouched p i.val (by omega) j hij] at hj
  · intro i x hx hxi
    rw [move_eq_first_jump] at hxi
    have hi := upTo_untouched p i.val (by omega) i le_rfl
    obtain ⟨j, hj⟩ := destination_blocked (upTo p i.val (by omega)) i x (by rw [hi]; exact hx.1) hxi
    have hji : j < i := by
      by_contra hn
      have hij : i ≤ j := le_of_not_gt hn
      rw [upTo_untouched p i.val (by omega) j hij] at hj
      exact hx.2 j hij hj
    refine ⟨j, hji, ?_⟩
    rwa [partial_eq_move p i.val (by omega) j hji] at hj

theorem eq_move_of_greedy {n : ℕ} (p q : Fin n → ℤ)
    (hp : Function.Injective p) (hq : Greedy p q) : q = move p :=
  greedy_unique p q (move p) hq (move_greedy p hp)

end BBSGreedy1578


/-! Spatial-carrier facts derived from the canonical jumps, not assumed. -/
namespace BBSCarrier1581
open BBSPrefix1533 BBSGreedy1578

noncomputable def held {n : ℕ} (p q : Fin n → ℤ) (x : ℤ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p i < x ∧ x ≤ q i)

@[simp] theorem mem_held {n : ℕ} (p q : Fin n → ℤ) (x : ℤ) (i : Fin n) :
    i ∈ held p q x ↔ p i < x ∧ x ≤ q i := by
  classical
  simp [held]

theorem held_next {n : ℕ} (p q : Fin n → ℤ) (x : ℤ)
    (ha : ∀ i, p i < q i) :
    held p q (x+1) = (held p q x).filter (fun i => q i ≠ x) ∪
      Finset.univ.filter (fun i => p i = x) := by
  classical
  ext i
  simp only [mem_held, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have := ha i
  omega

theorem output_minimal {n : ℕ} (p q : Fin n → ℤ) (hq : Greedy p q)
    (x : ℤ) (i : Fin n) (hi : q i = x) :
    i ∈ held p q x ∧ Eligible p i x ∧
      ∀ j ∈ held p q x, Eligible p j x → i ≤ j := by
  have hie : Eligible p i x := by simpa only [hi] using hq.2.1 i
  refine ⟨by simp [hie.1, hi], hie, ?_⟩
  intro j hj hje
  by_contra hn
  have hji : j < i := lt_of_not_ge hn
  have hjq : x < q j := by
    have hle := (mem_held p q x j).mp hj
    have hne : q j ≠ x := by
      intro he
      have heji : j = i := hq.1 (he.trans hi.symm)
      exact (ne_of_lt hji) heji
    omega
  obtain ⟨k, hkj, hk⟩ := hq.2.2 j x hje hjq
  have hki : k = i := hq.1 (hk.trans hi.symm)
  subst k
  exact (not_lt_of_ge hji.le) hkj

theorem no_output {n : ℕ} (p q : Fin n → ℤ) (hq : Greedy p q)
    (x : ℤ) (hn : ∀ j, q j ≠ x) :
    ∀ i ∈ held p q x, ¬ Eligible p i x := by
  intro i hi hie
  have hip := (mem_held p q x i).mp hi
  have hlt : x < q i := by have := hn i; omega
  obtain ⟨j, hj, hjq⟩ := hq.2.2 i x hie hlt
  exact hn j hjq

theorem eligible_vacuum {n : ℕ} (p : Fin n → ℤ) (x : ℤ)
    (hx : ∀ j, p j ≠ x) (i : Fin n) : Eligible p i x ↔ p i < x := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun j _ => hx j⟩

theorem eligible_input {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (b : Fin n) (hb : p b = x) (i : Fin n) :
    Eligible p i x ↔ p i < x ∧ b < i := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_contra hn
    exact h.2 b (le_of_not_gt hn) hb
  · rintro ⟨hpi, hbi⟩
    refine ⟨hpi, ?_⟩
    intro j hij he
    have hjb : j = b := hp (he.trans hb.symm)
    subst j
    exact (not_le_of_gt hbi) hij

theorem output_vacuum {n : ℕ} (p q : Fin n → ℤ) (hq : Greedy p q)
    (x : ℤ) (hx : ∀ j, p j ≠ x) :
    (∃ i, q i = x) ↔ (held p q x).Nonempty := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (output_minimal p q hq x i hi).1⟩
  · rintro ⟨i, hi⟩
    by_contra hn
    have hno : ∀ j, q j ≠ x := by simpa using hn
    have hip := (mem_held p q x i).mp hi
    exact no_output p q hq x hno i hi ((eligible_vacuum p x hx i).mpr hip.1)

theorem output_occupied {n : ℕ} (p q : Fin n → ℤ) (hp : Function.Injective p)
    (hq : Greedy p q) (x : ℤ) (b : Fin n) (hb : p b = x) :
    (∃ i, q i = x) ↔ ∃ i ∈ held p q x, b < i := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    have h := output_minimal p q hq x i hi
    exact ⟨i, h.1, ((eligible_input p hp x b hb i).mp h.2.1).2⟩
  · rintro ⟨i, hi, hbi⟩
    by_contra hn
    have hno : ∀ j, q j ≠ x := by simpa using hn
    have hip := (mem_held p q x i).mp hi
    exact no_output p q hq x hno i hi
      ((eligible_input p hp x b hb i).mpr ⟨hip.1, hbi⟩)

theorem move_spatial_rule {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (i : Fin n) (hi : move p i = x) :
    i ∈ held p (move p) x ∧ Eligible p i x ∧
      ∀ j ∈ held p (move p) x, Eligible p j x → i ≤ j :=
  output_minimal p (move p) (move_greedy p hp) x i hi

theorem iterate_injective {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (t : ℕ) : Function.Injective (move^[t] p) := by
  induction t with
  | zero => exact hp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact move_injective _ ih

theorem iterate_step_lt {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (t : ℕ) (i : Fin n) : (move^[t] p) i < (move^[t+1] p) i := by
  rw [Function.iterate_succ_apply']
  exact ((move_greedy _ (iterate_injective p hp t)).2.1 i).1

theorem iterate_monotone {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (i : Fin n) : Monotone (fun t : ℕ => (move^[t] p) i) := by
  exact monotone_nat_of_le_succ (fun t => (iterate_step_lt p hp t i).le)

theorem tandem_held_disjoint {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (r s : ℕ) (hrs : r < s) :
    Disjoint (held (move^[r] p) (move^[r+1] p) x)
      (held (move^[s] p) (move^[s+1] p) x) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hir his
  have hr := (mem_held _ _ _ _).mp hir
  have hs := (mem_held _ _ _ _).mp his
  have hm := iterate_monotone p hp i (show r+1 ≤ s by omega)
  change (move^[r+1] p) i ≤ (move^[s] p) i at hm
  omega

end BBSCarrier1581



namespace BBSGeneric1640
universe u

namespace BBSExtract1585
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

def candidates (C : Finset κ) (b : Option κ) : Finset κ :=
  match b with
  | none => C
  | some v => C.filter (fun a => v < a)

def pick (C : Finset κ) (b : Option κ) : WithTop κ := (candidates C b).min

def residual (C : Finset κ) (b : Option κ) : Finset κ :=
  C.filter (fun a => (a : WithTop κ) ≠ pick C b)

theorem candidates_subset (C : Finset κ) (b : Option κ) : candidates C b ⊆ C := by
  cases b with
  | none => exact fun _ h => h
  | some v => exact Finset.filter_subset _ _

theorem candidates_mono {C D : Finset κ} (h : C ⊆ D) (b : Option κ) :
    candidates C b ⊆ candidates D b := by
  cases b with
  | none => exact h
  | some v => exact Finset.filter_subset_filter _ h

theorem pick_mem {C : Finset κ} {b : Option κ} {a : κ}
    (h : pick C b = a) : a ∈ C :=
  candidates_subset C b (Finset.mem_of_min h)

theorem pick_candidates {C : Finset κ} {b : Option κ} {a : κ}
    (h : pick C b = a) : a ∈ candidates C b := Finset.mem_of_min h

theorem pick_mono {C D : Finset κ} (h : C ⊆ D) (b : Option κ) :
    pick D b ≤ pick C b := Finset.min_mono (candidates_mono h b)

theorem residual_subset (C : Finset κ) (b : Option κ) : residual C b ⊆ C :=
  Finset.filter_subset _ _

theorem residual_mono {C D : Finset κ} (h : C ⊆ D) (b : Option κ) :
    residual C b ⊆ residual D b := by
  intro a ha
  obtain ⟨haC, ha⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨h haC, ?_⟩
  intro he
  have haD : a ∈ candidates D b := pick_candidates he.symm
  have haC' : a ∈ candidates C b := by
    cases b with
    | none => exact haC
    | some v =>
      exact Finset.mem_filter.mpr ⟨haC, (Finset.mem_filter.mp haD).2⟩
  have hle : pick C b ≤ (a : WithTop κ) := Finset.min_le haC'
  have hge : (a : WithTop κ) ≤ pick C b := he.trans_le (pick_mono h b)
  exact ha (le_antisymm hge hle)

theorem pick_finite_mono {C D : Finset κ} (h : C ⊆ D) (b : Option κ)
    (a : κ) (ha : pick C b = a) : ∃ d : κ, pick D b = d ∧ d ≤ a := by
  have haC := pick_candidates ha
  obtain ⟨d, hd⟩ := Finset.min_of_nonempty
    (show (candidates D b).Nonempty from ⟨a, candidates_mono h b haC⟩)
  change pick D b = (d : WithTop κ) at hd
  refine ⟨d, hd, ?_⟩
  have hm := pick_mono h b
  rw [ha, hd] at hm
  exact WithTop.coe_le_coe.mp hm

def trace (C : Finset κ) : List (Option κ) → List (WithTop κ)
  | [] => []
  | b :: bs => pick C b :: trace (residual C b) bs

def remaining (C : Finset κ) : List (Option κ) → Finset κ
  | [] => C
  | b :: bs => remaining (residual C b) bs

theorem trace_length (C : Finset κ) (bs : List (Option κ)) :
    (trace C bs).length = bs.length := by
  induction bs generalizing C with
  | nil => rfl
  | cons b bs ih => simp only [trace, List.length_cons, ih]

theorem trace_mono {C D : Finset κ} (h : C ⊆ D) (bs : List (Option κ)) :
    List.Forall₂ (fun a d : WithTop κ => d ≤ a) (trace C bs) (trace D bs) := by
  induction bs generalizing C D with
  | nil => exact List.Forall₂.nil
  | cons b bs ih =>
    exact List.Forall₂.cons (pick_mono h b) (ih (residual_mono h b))

theorem remaining_mono {C D : Finset κ} (h : C ⊆ D) (bs : List (Option κ)) :
    remaining C bs ⊆ remaining D bs := by
  induction bs generalizing C D with
  | nil => exact h
  | cons b bs ih => exact ih (residual_mono h b)

theorem remaining_subset (C : Finset κ) (bs : List (Option κ)) :
    remaining C bs ⊆ C := by
  induction bs generalizing C with
  | nil => exact fun _ h => h
  | cons b bs ih => exact (ih _).trans (residual_subset C b)

theorem trace_finite_mem {C : Finset κ} {bs : List (Option κ)} {a : κ}
    (h : (a : WithTop κ) ∈ trace C bs) : a ∈ C := by
  induction bs generalizing C with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons b bs ih =>
    rcases List.mem_cons.mp h with he | ht
    · exact pick_mem he.symm
    · exact residual_subset C b (ih ht)

def finiteTrace (C : Finset κ) (bs : List (Option κ)) : List (WithTop κ) :=
  (trace C bs).filter (fun a => a ≠ ⊤)

theorem finiteTrace_nodup (C : Finset κ) (bs : List (Option κ)) :
    (finiteTrace C bs).Nodup := by
  induction bs generalizing C with
  | nil => simp [finiteTrace, trace]
  | cons b bs ih =>
    cases hp : pick C b using WithTop.recTopCoe with
    | top => simpa [finiteTrace, trace, hp] using ih (residual C b)
    | coe a =>
      have hn : (a : WithTop κ) ∉ finiteTrace (residual C b) bs := by
        intro hm
        have ht : (a : WithTop κ) ∈ trace (residual C b) bs := List.mem_of_mem_filter hm
        have ha := trace_finite_mem ht
        have hh := (Finset.mem_filter.mp ha).2
        exact hh hp.symm
      have hnd := List.nodup_cons.mpr ⟨hn, ih (residual C b)⟩
      simpa [finiteTrace, trace, hp] using hnd


theorem residual_eq_erase {C : Finset κ} {b : Option κ} {a : κ}
    (ha : pick C b = a) : residual C b = C.erase a := by
  ext x
  simp [residual, ha, and_comm]

theorem residual_eq_self {C : Finset κ} {b : Option κ}
    (ha : pick C b = ⊤) : residual C b = C := by
  simp [residual, ha]

theorem finiteTrace_count (C : Finset κ) (bs : List (Option κ)) :
    (finiteTrace C bs).length + (remaining C bs).card = C.card := by
  induction bs generalizing C with
  | nil => simp [finiteTrace, trace, remaining]
  | cons b bs ih =>
    cases hp : pick C b using WithTop.recTopCoe with
    | top =>
      have hr := residual_eq_self hp
      simpa [finiteTrace, trace, remaining, hp, hr] using ih C
    | coe a =>
      have hc : (residual C b).card + 1 = C.card := by
        rw [residual_eq_erase hp]
        exact Finset.card_erase_add_one (pick_mem hp)
      have hih := ih (residual C b)
      have hf : (finiteTrace C (b :: bs)).length =
          (finiteTrace (residual C b) bs).length + 1 := by
        simp [finiteTrace, trace, hp]
      rw [hf]
      change (finiteTrace (residual C b) bs).length + 1 +
        (remaining (residual C b) bs).card = C.card
      omega

theorem finiteTrace_length_mono {C D : Finset κ} (h : C ⊆ D)
    (bs : List (Option κ)) :
    (finiteTrace C bs).length ≤ (finiteTrace D bs).length := by
  have hh := trace_mono h bs
  have gen : ∀ (L R : List (WithTop κ)),
      List.Forall₂ (fun a d : WithTop κ => d ≤ a) L R →
      (L.filter (fun a => a ≠ ⊤)).length ≤ (R.filter (fun a => a ≠ ⊤)).length := by
    intro L R hLR
    induction hLR with
    | nil => simp
    | @cons a d L R had hLR ih =>
      by_cases ha : a = ⊤
      · subst a
        by_cases hd : d = ⊤
        · simpa [hd] using ih
        · have hh : (L.filter (fun a => a ≠ ⊤)).length ≤
            (R.filter (fun a => a ≠ ⊤)).length + 1 := by omega
          simpa [hd] using hh
      · have hd : d ≠ ⊤ := by intro he; rw [he] at had; exact ha (top_le_iff.mp had)
        simpa [ha, hd] using Nat.add_le_add_right ih 1
  exact gen _ _ hh

end BBSExtract1585



namespace BBSExtract1585
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

def accepts (b : Option κ) (a : κ) : Bool :=
  match b with
  | none => true
  | some v => decide (v < a)

@[simp] theorem mem_candidates_iff (C : Finset κ) (b : Option κ) (a : κ) :
    a ∈ candidates C b ↔ a ∈ C ∧ accepts b a = true := by
  cases b <;> simp [candidates, accepts]

theorem accepts_mono (b : Option κ) {a d : κ} (had : a ≤ d)
    (ha : accepts b a = true) : accepts b d = true := by
  cases b with
  | none => rfl
  | some v =>
    have hva : v < a := by simpa [accepts] using ha
    simpa [accepts] using lt_of_lt_of_le hva had

theorem pick_le_threshold (C : Finset κ) (b : Option κ) (r : κ) (hr : r ∈ C) :
    pick C b ≤ (r : WithTop κ) ↔ accepts b r = true := by
  constructor
  · intro h
    cases hp : pick C b using WithTop.recTopCoe with
    | top => simp [hp] at h
    | coe a =>
      have ha := (mem_candidates_iff C b a).mp (pick_candidates hp)
      have har : a ≤ r := by simpa [hp] using h
      exact accepts_mono b har ha.2
  · intro h
    exact Finset.min_le ((mem_candidates_iff C b r).mpr ⟨hr, h⟩)

theorem trace_low_count (C : Finset κ) (bs : List (Option κ))
    (r : κ) (hr : r ∈ remaining C bs) :
    ((trace C bs).filter (fun a => a ≤ (r : WithTop κ))).length =
      (bs.filter (fun b => accepts b r)).length := by
  induction bs generalizing C with
  | nil => rfl
  | cons b bs ih =>
    have hr' : r ∈ remaining (residual C b) bs := hr
    have hrC : r ∈ C := remaining_subset C (b :: bs) hr
    have hih := ih (residual C b) hr'
    have he := pick_le_threshold C b r hrC
    cases ha : accepts b r with
    | false =>
      have hp : ¬pick C b ≤ (r : WithTop κ) := by rw [he, ha]; simp
      simpa [trace, ha, hp] using hih
    | true =>
      have hp : pick C b ≤ (r : WithTop κ) := he.mpr ha
      simpa [trace, ha, hp] using congrArg Nat.succ hih

theorem filtered_count (C : Finset κ) (bs : List (Option κ))
    (P : WithTop κ → Bool) (hP : P ⊤ = false) :
    ((trace C bs).filter P).length + ((remaining C bs).filter (fun a : κ => P (a : WithTop κ))).card =
      (C.filter (fun a : κ => P (a : WithTop κ))).card := by
  induction bs generalizing C with
  | nil => simp [trace, remaining]
  | cons b bs ih =>
    have hih := ih (residual C b)
    cases hp : pick C b using WithTop.recTopCoe with
    | top =>
      have hr := residual_eq_self hp
      simpa [trace, remaining, hp, hr, hP] using ih C
    | coe a =>
      have he : (residual C b).filter (fun z : κ => P (z : WithTop κ)) =
          (C.filter (fun z : κ => P (z : WithTop κ))).erase a := by
        rw [residual_eq_erase hp]
        ext z
        simp [and_left_comm, and_comm, and_assoc]
      cases ha : P (a : WithTop κ) with
      | false =>
        have ham : a ∉ C.filter (fun z : κ => P (z : WithTop κ)) := by simp [ha]
        have hc : ((residual C b).filter (fun z : κ => P (z : WithTop κ))).card =
            (C.filter (fun z : κ => P (z : WithTop κ))).card := by rw [he, Finset.erase_eq_of_notMem ham]
        have hf : ((trace C (b :: bs)).filter P).length =
            ((trace (residual C b) bs).filter P).length := by simp [trace, hp, ha]
        rw [hf]
        change ((trace (residual C b) bs).filter P).length +
          ((remaining (residual C b) bs).filter (fun z : κ => P (z : WithTop κ))).card = _
        omega
      | true =>
        have ham : a ∈ C.filter (fun z : κ => P (z : WithTop κ)) := by simp [pick_mem hp, ha]
        have hc : ((residual C b).filter (fun z : κ => P (z : WithTop κ))).card + 1 =
            (C.filter (fun z : κ => P (z : WithTop κ))).card := by rw [he]; exact Finset.card_erase_add_one ham
        have hf : ((trace C (b :: bs)).filter P).length =
            ((trace (residual C b) bs).filter P).length + 1 := by simp [trace, hp, ha]
        rw [hf]
        change ((trace (residual C b) bs).filter P).length + 1 +
          ((remaining (residual C b) bs).filter (fun z : κ => P (z : WithTop κ))).card = _
        omega

end BBSExtract1585

namespace BBSExtract1585
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

def Respect (C : Finset κ) (b : Option κ) (a : WithTop κ) : Prop :=
  ∀ v : κ, a = v → v ∈ C ∧ accepts b v = true

def Certificate (C : Finset κ) (bs : List (Option κ)) (os : List (WithTop κ)) : Prop :=
  List.Forall₂ (Respect C) bs os ∧ (os.filter (fun a => a ≠ ⊤)).Nodup

def score (os : List (WithTop κ)) : ℕ := (os.filter (fun a => a ≠ ⊤)).length

theorem respect_low (C : Finset κ) (b : Option κ) (a : WithTop κ)
    (h : Respect C b a) (r : κ) (ha : a ≤ r) : accepts b r = true := by
  cases a using WithTop.recTopCoe with
  | top => simp at ha
  | coe v =>
    exact accepts_mono b (WithTop.coe_le_coe.mp ha) (h v rfl).2

theorem filter_length_of_forall2 {α β : Type*} {R : α → β → Prop}
    {L : List α} {M : List β} (h : List.Forall₂ R L M)
    (P : β → Bool) (Q : α → Bool)
    (hPQ : ∀ a b, R a b → P b = true → Q a = true) :
    (M.filter P).length ≤ (L.filter Q).length := by
  induction h with
  | nil => simp
  | @cons a b L M hab h ih =>
    cases hp : P b <;> cases hq : Q a
    · simpa [hp, hq] using ih
    · have hh : (M.filter P).length ≤ (L.filter Q).length + 1 := by omega
      simpa [hp, hq] using hh
    · have hh := hPQ a b hab hp
      simp [hq] at hh
    · simpa [hp, hq] using Nat.add_le_add_right ih 1

theorem certificate_mem {C : Finset κ} {bs : List (Option κ)} {os : List (WithTop κ)}
    (h : List.Forall₂ (Respect C) bs os) (a : κ) (ha : (a : WithTop κ) ∈ os) : a ∈ C := by
  induction h with
  | nil => simp at ha
  | @cons b out bs os hbo h ih =>
    rcases List.mem_cons.mp ha with he | ht
    · exact (hbo a he.symm).1
    · exact ih ht

theorem nodup_length_bound (C : Finset κ) (L : List (WithTop κ))
    (hnd : L.Nodup) (hm : ∀ a ∈ L, ∃ v ∈ C, a = (v : WithTop κ)) : L.length ≤ C.card := by
  have hsub : L.toFinset ⊆ C.image (fun v : κ => (v : WithTop κ)) := by
    intro a ha
    obtain ⟨v, hv, he⟩ := hm a (List.mem_toFinset.mp ha)
    exact Finset.mem_image.mpr ⟨v, hv, he.symm⟩
  calc
    L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (C.image (fun v : κ => (v : WithTop κ))).card := Finset.card_le_card hsub
    _ = C.card := Finset.card_image_of_injective C WithTop.coe_injective

theorem certificate_total_bound {C : Finset κ} {bs : List (Option κ)}
    {os : List (WithTop κ)} (h : Certificate C bs os) : score os ≤ C.card := by
  apply nodup_length_bound C _ h.2
  intro a ha
  obtain ⟨haL, ha⟩ := List.mem_filter.mp ha
  cases a using WithTop.recTopCoe with
  | top => simp at ha
  | coe v => exact ⟨v, certificate_mem h.1 v haL, rfl⟩

theorem certificate_low_bound {C : Finset κ} {bs : List (Option κ)}
    {os : List (WithTop κ)} (h : Certificate C bs os) (r : κ) :
    (os.filter (fun a => a ≤ (r : WithTop κ))).length ≤
      (bs.filter (fun b => accepts b r)).length := by
  apply filter_length_of_forall2 h.1
  intro b a hba hp
  exact respect_low C b a hba r (of_decide_eq_true hp)

theorem certificate_high_bound {C : Finset κ} {bs : List (Option κ)}
    {os : List (WithTop κ)} (h : Certificate C bs os) (r : κ) :
    (os.filter (fun a => (r : WithTop κ) < a ∧ a ≠ ⊤)).length ≤
      (C.filter (fun a => r < a)).card := by
  have he : os.filter (fun a => (r : WithTop κ) < a ∧ a ≠ ⊤) =
      (os.filter (fun a => a ≠ ⊤)).filter (fun a => (r : WithTop κ) < a) := by
    simp only [List.filter_filter]
    congr 1
    funext a
    by_cases h1 : (r : WithTop κ) < a <;> by_cases h2 : a ≠ ⊤ <;> simp [h1, h2]
  have hnd : (os.filter (fun a => (r : WithTop κ) < a ∧ a ≠ ⊤)).Nodup := by
    rw [he]
    exact h.2.filter _
  apply nodup_length_bound (C.filter (fun a => r < a)) _ hnd
  intro a ha
  obtain ⟨haL, ha⟩ := List.mem_filter.mp ha
  have hh : (r : WithTop κ) < a ∧ a ≠ ⊤ := of_decide_eq_true ha
  cases a using WithTop.recTopCoe with
  | top => exact False.elim (hh.2 rfl)
  | coe v =>
    exact ⟨v, Finset.mem_filter.mpr ⟨certificate_mem h.1 v haL,
      WithTop.coe_lt_coe.mp hh.1⟩, rfl⟩

theorem score_split (os : List (WithTop κ)) (r : κ) :
    score os = (os.filter (fun a => a ≤ (r : WithTop κ))).length +
      (os.filter (fun a => (r : WithTop κ) < a ∧ a ≠ ⊤)).length := by
  induction os with
  | nil => simp [score]
  | cons a os ih =>
    cases a using WithTop.recTopCoe with
    | top => simpa [score] using ih
    | coe a =>
      by_cases ha : a ≤ r
      · have har : ¬ r < a := not_lt_of_ge ha
        simp [score, ha, har] at *
        omega
      · have har : r < a := lt_of_not_ge ha
        simp [score, ha, har] at *
        omega

theorem certificate_cover_bound {C : Finset κ} {bs : List (Option κ)}
    {os : List (WithTop κ)} (h : Certificate C bs os) (r : κ) :
    score os ≤ (bs.filter (fun b => accepts b r)).length +
      (C.filter (fun a => r < a)).card := by
  rw [score_split os r]
  exact Nat.add_le_add (certificate_low_bound h r) (certificate_high_bound h r)

theorem greedy_threshold_score (C : Finset κ) (bs : List (Option κ))
    (r : κ) (hr : r ∈ remaining C bs) (hmax : ∀ a ∈ remaining C bs, a ≤ r) :
    score (trace C bs) = (bs.filter (fun b => accepts b r)).length +
      (C.filter (fun a => r < a)).card := by
  have hem : (remaining C bs).filter (fun a => r < a) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro a ha hlt
    exact not_lt_of_ge (hmax a ha) hlt
  have hc := filtered_count C bs (fun a => decide ((r : WithTop κ) < a ∧ a ≠ ⊤)) (by simp)
  have hc' : ((trace C bs).filter (fun a => (r : WithTop κ) < a ∧ a ≠ ⊤)).length =
      (C.filter (fun a => r < a)).card := by
    simpa [hem] using hc
  rw [score_split (trace C bs) r, trace_low_count C bs r hr, hc']

theorem greedy_maximum (C : Finset κ) (bs : List (Option κ))
    (os : List (WithTop κ)) (h : Certificate C bs os) :
    score os ≤ score (trace C bs) := by
  by_cases he : remaining C bs = ∅
  · have hc := finiteTrace_count C bs
    have hb := certificate_total_bound h
    have hs : score (trace C bs) = (finiteTrace C bs).length := rfl
    simp only [he, Finset.card_empty, Nat.add_zero] at hc
    omega
  · have hne : (remaining C bs).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let r := (remaining C bs).max' hne
    have hr : r ∈ remaining C bs := Finset.max'_mem _ hne
    have hm : ∀ a ∈ remaining C bs, a ≤ r := by
      intro a ha
      exact Finset.le_max' _ _ ha
    rw [greedy_threshold_score C bs r hr hm]
    exact certificate_cover_bound h r

end BBSExtract1585

namespace BBSExtract1585
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

theorem trace_respect (C : Finset κ) (bs : List (Option κ)) :
    List.Forall₂ (Respect C) bs (trace C bs) := by
  induction bs generalizing C with
  | nil => exact List.Forall₂.nil
  | cons b bs ih =>
    apply List.Forall₂.cons
    · intro v hv
      exact (mem_candidates_iff C b v).mp (pick_candidates hv)
    · apply List.Forall₂.imp _ (ih (residual C b))
      intro d a hda v hv
      have h := hda v hv
      exact ⟨residual_subset C b h.1, h.2⟩

theorem trace_certificate (C : Finset κ) (bs : List (Option κ)) :
    Certificate C bs (trace C bs) := ⟨trace_respect C bs, finiteTrace_nodup C bs⟩

theorem trace_append (C : Finset κ) (xs ys : List (Option κ)) :
    trace C (xs ++ ys) = trace C xs ++ trace (remaining C xs) ys := by
  induction xs generalizing C with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append, trace, remaining, ih]

theorem remaining_append (C : Finset κ) (xs ys : List (Option κ)) :
    remaining C (xs ++ ys) = remaining (remaining C xs) ys := by
  induction xs generalizing C with
  | nil => rfl
  | cons b xs ih => exact ih (residual C b)

theorem score_append (xs ys : List (WithTop κ)) : score (xs ++ ys) = score xs + score ys := by
  simp [score]

theorem score_le_inputs (C : Finset κ) (bs : List (Option κ)) :
    score (trace C bs) ≤ bs.length := by
  calc
    score (trace C bs) ≤ (trace C bs).length := List.length_filter_le ..
    _ = bs.length := trace_length C bs

theorem score_le_card (C : Finset κ) (bs : List (Option κ)) :
    score (trace C bs) ≤ C.card := by
  have hc := finiteTrace_count C bs
  change score (trace C bs) + (remaining C bs).card = C.card at hc
  omega

theorem score_mono {C D : Finset κ} (h : C ⊆ D) (bs : List (Option κ)) :
    score (trace C bs) ≤ score (trace D bs) := finiteTrace_length_mono h bs

theorem gap_score_lower (C : Finset κ) (g : ℕ) (bs : List (Option κ)) :
    min C.card (g + score (trace C bs)) ≤ score (trace C (List.replicate g none ++ bs)) := by
  let xs := List.replicate g (none : Option κ) ++ bs
  by_cases he : remaining C xs = ∅
  · have hc := finiteTrace_count C xs
    change score (trace C xs) + (remaining C xs).card = C.card at hc
    simp only [he, Finset.card_empty, Nat.add_zero] at hc
    change min C.card (g + score (trace C bs)) ≤ score (trace C xs)
    rw [hc]
    exact Nat.min_le_left _ _
  · have hne : (remaining C xs).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let r := (remaining C xs).max' hne
    have hr : r ∈ remaining C xs := Finset.max'_mem _ hne
    have hm : ∀ a ∈ remaining C xs, a ≤ r := by
      intro a ha
      exact Finset.le_max' _ _ ha
    have ht := greedy_threshold_score C xs r hr hm
    have hb := certificate_cover_bound (trace_certificate C bs) r
    have hf : (xs.filter (fun b => accepts b r)).length =
        g + (bs.filter (fun b => accepts b r)).length := by simp [xs, accepts]
    rw [hf] at ht
    have hmin := Nat.min_le_right C.card (g + score (trace C bs))
    change min C.card (g + score (trace C bs)) ≤ score (trace C xs)
    omega

theorem gap_score (C : Finset κ) (g : ℕ) (bs : List (Option κ)) :
    score (trace C (List.replicate g none ++ bs)) = min C.card (g + score (trace C bs)) := by
  apply Nat.le_antisymm _ (gap_score_lower C g bs)
  refine Nat.le_min.mpr ⟨score_le_card C _, ?_⟩
  rw [trace_append, score_append]
  have hfirst : score (trace C (List.replicate g none)) ≤ g := by
    simpa using score_le_inputs C (List.replicate g none)
  have hsecond := score_mono (remaining_subset C (List.replicate g none)) bs
  omega

end BBSExtract1585

namespace BBSExtract1585
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

/- The finite matching composition behind Chan's local comparison. The
upward edges are first-block bumps; downward edges are the nested-carrier
coupling for the second block. No algorithmic witness is assumed proved
by this abstract cardinality lemma. See1576 and1589 for human arguments.
-/
theorem transfer_count (X G W Z : Finset κ) (up down : κ → κ) (d : ℕ) (r : κ)
    (hloss : (X \ G).card ≤ d)
    (hup : ∀ x ∈ X ∩ G, x < up x ∧ up x ∈ W)
    (hui : Set.InjOn up (X ∩ G : Finset κ))
    (hdown : ∀ x ∈ X, down x ∈ Z ∧ down x ≤ x)
    (hdi : Set.InjOn down (X : Finset κ)) :
    X.card ≤ d + (W.filter (fun a => r < a)).card + (Z.filter (fun a => a < r)).card := by
  classical
  let H := (X ∩ G).filter (fun x => r < up x)
  let L := (X ∩ G).filter (fun x => ¬r < up x)
  have hH : H.card ≤ (W.filter (fun a => r < a)).card := by
    apply Finset.card_le_card_of_injOn up
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(hup x hx'.1).2, hx'.2⟩
    · intro x hx y hy he
      exact hui (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
  have hL : L.card ≤ (Z.filter (fun a => a < r)).card := by
    apply Finset.card_le_card_of_injOn down
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxX := (Finset.mem_inter.mp hx'.1).1
      have hd := hdown x hxX
      have hu := hup x hx'.1
      exact Finset.mem_filter.mpr ⟨hd.1,
        lt_of_le_of_lt hd.2 (lt_of_lt_of_le hu.1 (le_of_not_gt hx'.2))⟩
    · intro x hx y hy he
      exact hdi (Finset.mem_inter.mp (Finset.mem_filter.mp hx).1).1
        (Finset.mem_inter.mp (Finset.mem_filter.mp hy).1).1 he
  have hc := Finset.card_filter_add_card_filter_not (s := X ∩ G) (fun x => r < up x)
  have hp := Finset.card_sdiff_add_card_inter X G
  change H.card + L.card = (X ∩ G).card at hc
  omega

theorem some_input_count (zs : List κ) (hnd : zs.Nodup) (r : κ) :
    ((zs.map some).filter (fun b => accepts b r)).length =
      (zs.toFinset.filter (fun a => a < r)).card := by
  have he : ((zs.map some).filter (fun b => accepts b r)).length =
      (zs.filter (fun a => a < r)).length := by
    clear hnd
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      by_cases har : a < r
      · simpa [accepts, har] using congrArg Nat.succ ih
      · simpa [accepts, har] using ih
  rw [he, ← List.toFinset_card_of_nodup (hnd.filter (fun a => a < r))]
  congr 1
  ext a
  simp

theorem local_pairing_comparison (X G W : Finset κ) (zs : List κ)
    (hnd : zs.Nodup) (up down : κ → κ) (d : ℕ)
    (hloss : (X \ G).card ≤ d)
    (hup : ∀ x ∈ X ∩ G, x < up x ∧ up x ∈ W)
    (hui : Set.InjOn up (X ∩ G : Finset κ))
    (hdown : ∀ x ∈ X, down x ∈ zs.toFinset ∧ down x ≤ x)
    (hdi : Set.InjOn down (X : Finset κ)) :
    min X.card W.card ≤ score (trace W (List.replicate d none ++ zs.map some)) := by
  let bs := List.replicate d (none : Option κ) ++ zs.map some
  by_cases he : remaining W bs = ∅
  · have hc := finiteTrace_count W bs
    change score (trace W bs) + (remaining W bs).card = W.card at hc
    simp only [he, Finset.card_empty, Nat.add_zero] at hc
    change min X.card W.card ≤ score (trace W bs)
    rw [hc]
    exact Nat.min_le_right _ _
  · have hne : (remaining W bs).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    let r := (remaining W bs).max' hne
    have hr : r ∈ remaining W bs := Finset.max'_mem _ hne
    have hm : ∀ a ∈ remaining W bs, a ≤ r := by
      intro a ha
      exact Finset.le_max' _ _ ha
    have ht := greedy_threshold_score W bs r hr hm
    have hf : (bs.filter (fun b => accepts b r)).length =
        d + (zs.toFinset.filter (fun a => a < r)).card := by
      simp only [bs, List.filter_append, List.length_append]
      rw [some_input_count zs hnd r]
      simp [accepts]
    rw [hf] at ht
    have hb := transfer_count X G W zs.toFinset up down d r hloss hup hui hdown hdi
    have hmin := Nat.min_le_left X.card W.card
    change min X.card W.card ≤ score (trace W bs)
    omega

end BBSExtract1585

/- Finite-value coupling from aligned extraction traces. Own witness
construction; credit Chan2024 and the source framework as in1576. -/
namespace BBSOutputCoupling1610
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]
open BBSExtract1585

def values (L : List (WithTop κ)) : Finset κ := (L.filterMap id).toFinset

@[simp] theorem mem_values (L : List (WithTop κ)) (a : κ) :
    a ∈ values L ↔ (a : WithTop κ) ∈ L := by
  unfold values
  rw [List.mem_toFinset]
  constructor
  · intro ha
    obtain ⟨b, hb, he⟩ := List.mem_filterMap.mp ha
    change b = (some a : Option κ) at he
    rwa [he] at hb
  · intro ha
    apply List.mem_filterMap.mpr
    exact ⟨(a : WithTop κ), ha, rfl⟩

theorem finite_pairwise (L : List (WithTop κ))
    (hnd : (L.filter (fun a => a ≠ ⊤)).Nodup) :
    L.Pairwise (fun a b => a ≠ ⊤ → b ≠ ⊤ → a ≠ b) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    by_cases ha : a = ⊤
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih (by simpa [ha] using hnd)⟩
      intro b hb hn
      exact False.elim (hn ha)
    · have hh : a ∉ L.filter (fun a => a ≠ ⊤) ∧
          (L.filter (fun a => a ≠ ⊤)).Nodup := by
        simpa [ha] using hnd
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih hh.2⟩
      intro b hb han hbn he
      apply hh.1
      rw [he]
      exact List.mem_filter.mpr ⟨hb, by simpa using hbn⟩

theorem finite_get_injective (L : List (WithTop κ))
    (hnd : (L.filter (fun a => a ≠ ⊤)).Nodup)
    (i j : Fin L.length) (hn : L.get i ≠ ⊤) (he : L.get i = L.get j) : i = j := by
  have hp := finite_pairwise L hnd
  rcases lt_trichotomy i j with hij | heq | hji
  · have hne := hp.rel_get_of_lt hij hn (by rwa [← he])
    exact False.elim (hne he)
  · exact heq
  · have hne := hp.rel_get_of_lt hji (by rwa [← he]) hn
    exact False.elim (hne he.symm)

noncomputable def slot (L : List (WithTop κ)) (a : κ) (ha : a ∈ values L) : Fin L.length :=
  Classical.choose (List.mem_iff_get.mp ((mem_values L a).mp ha))

theorem slot_spec (L : List (WithTop κ)) (a : κ) (ha : a ∈ values L) :
    L.get (slot L a ha) = (a : WithTop κ) :=
  Classical.choose_spec (List.mem_iff_get.mp ((mem_values L a).mp ha))

theorem finite_down_injection (L R : List (WithTop κ))
    (hLR : List.Forall₂ (fun a b : WithTop κ => b ≤ a) L R)
    (hnd : (R.filter (fun a => a ≠ ⊤)).Nodup) :
    ∃ down : κ → κ, (∀ a ∈ values L, down a ∈ values R ∧ down a ≤ a) ∧
      Set.InjOn down (values L : Finset κ) := by
  classical
  let index (a : κ) (ha : a ∈ values L) : Fin R.length :=
    ⟨(slot L a ha).val, by rw [← hLR.length_eq]; exact (slot L a ha).isLt⟩
  have hx : ∀ a (ha : a ∈ values L), ∃ z : κ,
      R.get (index a ha) = (z : WithTop κ) ∧ z ≤ a := by
    intro a ha
    let i := slot L a ha
    have hm : R.get (index a ha) ≤ L.get i :=
      hLR.get i.isLt (by rw [← hLR.length_eq]; exact i.isLt)
    rw [slot_spec] at hm
    cases hz : R.get (index a ha) using WithTop.recTopCoe with
    | top =>
      change R.get (index a ha) ≤ (a : WithTop κ) at hm
      rw [hz] at hm
      simp at hm
    | coe z =>
      refine ⟨z, rfl, ?_⟩
      change R.get (index a ha) ≤ (a : WithTop κ) at hm
      rw [hz] at hm
      simpa using hm
  let down (a : κ) : κ := if ha : a ∈ values L then Classical.choose (hx a ha) else default
  have hs (a : κ) (ha : a ∈ values L) :
      R.get (index a ha) = (down a : WithTop κ) ∧ down a ≤ a := by
    simp only [down, dif_pos ha]
    exact Classical.choose_spec (hx a ha)
  refine ⟨down, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, (hs a ha).2⟩
    apply (mem_values R (down a)).mpr
    exact List.mem_iff_get.mpr ⟨index a ha, (hs a ha).1⟩
  · intro a ha b hb he
    have hget : R.get (index a ha) = R.get (index b hb) := by rw [(hs a ha).1, (hs b hb).1, he]
    have hne : R.get (index a ha) ≠ ⊤ := by rw [(hs a ha).1]; exact WithTop.coe_ne_top
    have hj := finite_get_injective R hnd (index a ha) (index b hb) hne hget
    have hi : slot L a ha = slot L b hb := by
      apply Fin.ext
      have hv := congrArg Fin.val hj
      change (slot L a ha).val = (slot L b hb).val at hv
      exact hv
    have hv : (a : WithTop κ) = (b : WithTop κ) := by
      rw [← slot_spec L a ha, ← slot_spec L b hb, hi]
    exact WithTop.coe_injective hv

theorem extraction_down_injection {C D : Finset κ} (h : C ⊆ D)
    (bs : List (Option κ)) :
    ∃ down : κ → κ,
      (∀ a ∈ values (trace C bs), down a ∈ values (trace D bs) ∧ down a ≤ a) ∧
      Set.InjOn down (values (trace C bs) : Finset κ) :=
  finite_down_injection _ _ (trace_mono h bs) (finiteTrace_nodup D bs)

theorem values_card (L : List (WithTop κ))
    (hnd : (L.filter (fun a => a ≠ ⊤)).Nodup) : (values L).card = score L := by
  have he : (values L).image (fun a : κ => (a : WithTop κ)) =
      (L.filter (fun a => a ≠ ⊤)).toFinset := by
    ext a
    cases a using WithTop.recTopCoe with
    | top => simp
    | coe v => simp
  calc
    (values L).card = ((values L).image (fun a : κ => (a : WithTop κ))).card :=
      (Finset.card_image_of_injective _ WithTop.coe_injective).symm
    _ = (L.filter (fun a => a ≠ ⊤)).toFinset.card := congrArg Finset.card he
    _ = score L := List.toFinset_card_of_nodup hnd

theorem extraction_values_card (C : Finset κ) (bs : List (Option κ)) :
    (values (trace C bs)).card = score (trace C bs) :=
  values_card _ (finiteTrace_nodup C bs)

end BBSOutputCoupling1610

namespace BBSOutputCoupling1610
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]
open BBSExtract1585

theorem values_append (L R : List (WithTop κ)) : values (L ++ R) = values L ∪ values R := by
  ext a
  simp

theorem values_subset_carrier (C : Finset κ) (bs : List (Option κ)) :
    values (trace C bs) ⊆ C := by
  intro a ha
  exact trace_finite_mem ((mem_values _ a).mp ha)

theorem exists_map_nodup (as : List κ) (os : List (WithTop κ))
    (hnd : as.Nodup) (hlen : as.length = os.length) :
    ∃ f : κ → WithTop κ, as.map f = os := by
  classical
  induction as generalizing os with
  | nil =>
    have ho : os = [] := by simpa using hlen.symm
    exact ⟨fun _ => ⊤, by simp [ho]⟩
  | cons a as ih =>
    cases os with
    | nil => simp at hlen
    | cons o os =>
      obtain ⟨f, hf⟩ := ih os (List.nodup_cons.mp hnd).2 (by simpa using hlen)
      refine ⟨Function.update f a o, ?_⟩
      have hm : as.map (Function.update f a o) = as.map f := by
        apply List.map_congr_left
        intro x hx
        have hxa : x ≠ a := by intro he; subst x; exact (List.nodup_cons.mp hnd).1 hx
        exact Function.update_of_ne hxa o f
      simp [hm, hf]

theorem row_bump_witness (C : Finset κ) (as : List κ) (hnd : as.Nodup) :
    ∃ G : Finset κ, ∃ up : κ → κ, G ⊆ as.toFinset ∧
      (as.toFinset \ G).card + score (trace C (as.map some)) = as.length ∧
      (∀ a ∈ G, a < up a ∧ up a ∈ values (trace C (as.map some))) ∧
      Set.InjOn up (G : Finset κ) := by
  classical
  obtain ⟨f, hf⟩ := exists_map_nodup as (trace C (as.map some)) hnd (by simp [trace_length])
  let G := as.toFinset.filter (fun a => f a ≠ ⊤)
  let up (a : κ) : κ := WithTop.untopD default (f a)
  have hG : G ⊆ as.toFinset := Finset.filter_subset _ _
  have hcoef (a : κ) (ha : a ∈ G) : f a = (up a : WithTop κ) := by
    have hn := (Finset.mem_filter.mp ha).2
    cases hfa : f a using WithTop.recTopCoe with
    | top => exact False.elim (hn hfa)
    | coe v => simp only [up, hfa]; rfl
  have hr : ∀ a ∈ as, Respect C (some a) (f a) := by
    have hh := trace_respect C (as.map some)
    rw [← hf] at hh
    simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] using hh
  have hnf : ((as.filter (fun a => f a ≠ ⊤)).map f).Nodup := by
    have hh := finiteTrace_nodup C (as.map some)
    change ((trace C (as.map some)).filter (fun a => a ≠ ⊤)).Nodup at hh
    rw [← hf, List.filter_map] at hh
    exact hh
  have hcard : G.card = score (trace C (as.map some)) := by
    have he : (as.filter (fun a => f a ≠ ⊤)).toFinset = G := by ext a; simp [G]
    calc
      G.card = (as.filter (fun a => f a ≠ ⊤)).length := by
        rw [← he]
        exact List.toFinset_card_of_nodup (hnd.filter _)
      _ = score (trace C (as.map some)) := by
        simp only [score, ← hf, List.filter_map, List.length_map, Function.comp_def]
  refine ⟨G, up, hG, ?_, ?_, ?_⟩
  · have hh := Finset.card_sdiff_add_card_inter as.toFinset G
    rw [Finset.inter_eq_right.mpr hG, hcard, List.toFinset_card_of_nodup hnd] at hh
    exact hh
  · intro a ha
    have ham : a ∈ as := List.mem_toFinset.mp (hG ha)
    have hu := hr a ham (up a) (hcoef a ha)
    refine ⟨by simpa [accepts] using hu.2, ?_⟩
    apply (mem_values _ _).mpr
    rw [← hcoef a ha, ← hf]
    exact List.mem_map.mpr ⟨a, ham, rfl⟩
  · intro a ha b hb he
    have haf : a ∈ as.filter (fun a => f a ≠ ⊤) := by simpa [G] using ha
    have hbf : b ∈ as.filter (fun a => f a ≠ ⊤) := by simpa [G] using hb
    have hef : f a = f b := by rw [hcoef a ha, hcoef b hb, he]
    exact List.inj_on_of_nodup_map hnf haf hbf hef

theorem first_block_witness (C : Finset κ) (as : List κ) (hnd : as.Nodup) (g : ℕ) :
    ∃ G : Finset κ, ∃ up : κ → κ, G ⊆ as.toFinset ∧
      (as.toFinset \ G).card ≤ g + as.length - score (trace C (List.replicate g none ++ as.map some)) ∧
      (∀ a ∈ G, a < up a ∧ up a ∈ values (trace C (List.replicate g none ++ as.map some))) ∧
      Set.InjOn up (G : Finset κ) := by
  let gapInputs := List.replicate g (none : Option κ)
  obtain ⟨G, up, hG, hloss, hu, hi⟩ := row_bump_witness (remaining C gapInputs) as hnd
  have hscore : score (trace C (gapInputs ++ as.map some)) =
      score (trace C gapInputs) + score (trace (remaining C gapInputs) (as.map some)) := by
    rw [trace_append, score_append]
  have hp : score (trace C gapInputs) ≤ g := by simpa [gapInputs] using score_le_inputs C gapInputs
  refine ⟨G, up, hG, ?_, ?_, hi⟩
  · change (as.toFinset \ G).card ≤ g + as.length - score (trace C (gapInputs ++ as.map some))
    omega
  · intro a ha
    have hh := hu a ha
    refine ⟨hh.1, ?_⟩
    rw [trace_append, values_append]
    exact Finset.mem_union_right _ hh.2

end BBSOutputCoupling1610

namespace BBSPhysical1621
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]
open BBSExtract1585

def stored : Option κ → Finset κ
  | none => ∅
  | some a => {a}

def inputSet : List (Option κ) → Finset κ
  | [] => ∅
  | b :: bs => stored b ∪ inputSet bs

def step (C : Finset κ) (b : Option κ) : Finset κ := residual C b ∪ stored b

def physicalTrace (C : Finset κ) : List (Option κ) → List (WithTop κ)
  | [] => []
  | b :: bs => pick C b :: physicalTrace (step C b) bs

def physicalRemaining (C : Finset κ) : List (Option κ) → Finset κ
  | [] => C
  | b :: bs => physicalRemaining (step C b) bs

def NoBump (b d : Option κ) : Prop := ∀ a, b = some a → accepts d a = false

theorem noBump_none (b : Option κ) : NoBump none b := by
  intro a ha
  cases ha

theorem noBump_some (a b : κ) : NoBump (some a) (some b) ↔ a ≤ b := by
  simp [NoBump, accepts]

theorem candidates_union_inert (C I : Finset κ) (b : Option κ)
    (hI : ∀ a ∈ I, accepts b a = false) : candidates (C ∪ I) b = candidates C b := by
  ext a
  simp only [mem_candidates_iff, Finset.mem_union]
  constructor
  · rintro ⟨ha, hb⟩
    rcases ha with haC | haI
    · exact ⟨haC, hb⟩
    · have hf := hI a haI
      simp [hf] at hb
  · rintro ⟨ha, hb⟩
    exact ⟨Or.inl ha, hb⟩

theorem pick_union_inert (C I : Finset κ) (b : Option κ)
    (hI : ∀ a ∈ I, accepts b a = false) : pick (C ∪ I) b = pick C b := by
  unfold pick
  rw [candidates_union_inert C I b hI]

theorem residual_union_inert (C I : Finset κ) (b : Option κ)
    (hI : ∀ a ∈ I, accepts b a = false) : residual (C ∪ I) b = residual C b ∪ I := by
  unfold BBSExtract1585.residual
  rw [pick_union_inert C I b hI, Finset.filter_union]
  have hf : I.filter (fun a : κ => (a : WithTop κ) ≠ pick C b) = I := by
    apply Finset.filter_eq_self.mpr
    intro a ha he
    have hb := (mem_candidates_iff C b a).mp (pick_candidates he.symm)
    have hi := hI a ha
    simp [hi] at hb
  rw [hf]

theorem step_union_inert (C I : Finset κ) (b : Option κ)
    (hI : ∀ a ∈ I, accepts b a = false) : step (C ∪ I) b = step C b ∪ I := by
  unfold step
  rw [residual_union_inert C I b hI]
  simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]

theorem physical_inert (C I : Finset κ) (bs : List (Option κ))
    (hI : ∀ b ∈ bs, ∀ a ∈ I, accepts b a = false) :
    physicalTrace (C ∪ I) bs = physicalTrace C bs ∧
      physicalRemaining (C ∪ I) bs = physicalRemaining C bs ∪ I := by
  induction bs generalizing C with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have hb : ∀ a ∈ I, accepts b a = false := hI b (by simp)
    have ht : ∀ d ∈ bs, ∀ a ∈ I, accepts d a = false := by
      intro d hd
      exact hI d (by simp [hd])
    have hh := ih (step C b) ht
    simp only [physicalTrace, physicalRemaining, pick_union_inert C I b hb,
      step_union_inert C I b hb]
    exact ⟨congrArg (List.cons (pick C b)) hh.1, hh.2⟩

theorem physical_block (C : Finset κ) (bs : List (Option κ))
    (hp : bs.Pairwise NoBump) : physicalTrace C bs = trace C bs ∧
      physicalRemaining C bs = remaining C bs ∪ inputSet bs := by
  induction bs generalizing C with
  | nil => simp [physicalTrace, trace, physicalRemaining, remaining, inputSet]
  | cons b bs ih =>
    have hh := List.pairwise_cons.mp hp
    have hI : ∀ d ∈ bs, ∀ a ∈ stored b, accepts d a = false := by
      intro d hd a ha
      cases b with
      | none => simp [stored] at ha
      | some v =>
        have hev : a = v := by simpa [stored] using ha
        subst a
        exact hh.1 d hd v rfl
    have hin := physical_inert (residual C b) (stored b) bs hI
    have hih := ih (residual C b) hh.2
    constructor
    · change pick C b :: physicalTrace (residual C b ∪ stored b) bs =
        pick C b :: trace (residual C b) bs
      rw [hin.1, hih.1]
    · change physicalRemaining (residual C b ∪ stored b) bs =
        remaining (residual C b) bs ∪ (stored b ∪ inputSet bs)
      rw [hin.2, hih.2]
      simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]

theorem monotone_block (as : List κ) (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    (List.replicate g none ++ as.map some).Pairwise NoBump := by
  induction g with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    apply List.pairwise_map.mpr
    exact ha.imp (fun {a b} hab => (noBump_some a b).mpr hab)
  | succ g ih =>
    rw [List.replicate_succ, List.cons_append]
    exact List.pairwise_cons.mpr ⟨fun b _ => noBump_none b, ih⟩

theorem inputSet_append (xs ys : List (Option κ)) : inputSet (xs ++ ys) = inputSet xs ∪ inputSet ys := by
  induction xs with
  | nil => simp [inputSet]
  | cons b xs ih => simp [inputSet, ih, Finset.union_assoc]

theorem inputSet_block (as : List κ) (g : ℕ) :
    inputSet (List.replicate g none ++ as.map some) = as.toFinset := by
  have he : inputSet (List.replicate g (none : Option κ)) = ∅ := by
    induction g with
    | zero => rfl
    | succ g ih => simp [List.replicate_succ, inputSet, stored, ih]
  rw [inputSet_append, he, Finset.empty_union]
  induction as with
  | nil => rfl
  | cons a as ih => simp [inputSet, stored, ih]

theorem physical_contains_row (C : Finset κ) (as : List κ)
    (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    as.toFinset ⊆ physicalRemaining C (List.replicate g none ++ as.map some) := by
  rw [(physical_block C _ (monotone_block as ha g)).2, inputSet_block]
  exact Finset.subset_union_right

end BBSPhysical1621

namespace BBSPhysical1621
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]
open BBSExtract1585

theorem accepts_of_noBump (b d : Option κ) (h : NoBump b d)
    (a : κ) (ha : accepts d a = true) : accepts b a = true := by
  cases b with
  | none => rfl
  | some v =>
    cases d with
    | none =>
      have hh := h v rfl
      simp [accepts] at hh
    | some w =>
      have hvw := (noBump_some v w).mp h
      have hwa : w < a := by simpa [accepts] using ha
      simpa [accepts] using lt_of_le_of_lt hvw hwa

theorem trace_finite_accepts {C : Finset κ} {bs : List (Option κ)} {a : κ}
    (ha : (a : WithTop κ) ∈ trace C bs) : ∃ b ∈ bs, accepts b a = true := by
  induction bs generalizing C with
  | nil => simp [trace] at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with he | ht
    · exact ⟨b, by simp, ((mem_candidates_iff C b a).mp (pick_candidates he.symm)).2⟩
    · obtain ⟨d, hd, hda⟩ := ih ht
      exact ⟨d, by simp [hd], hda⟩

theorem trace_ordered (C : Finset κ) (bs : List (Option κ)) (hp : bs.Pairwise NoBump) :
    (trace C bs).Pairwise (fun a d => a < d ∨ d = ⊤) := by
  induction bs generalizing C with
  | nil => exact List.Pairwise.nil
  | cons b bs ih =>
    have hh := List.pairwise_cons.mp hp
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih (residual C b) hh.2⟩
    intro o ho
    cases o using WithTop.recTopCoe with
    | top => exact Or.inr rfl
    | coe a =>
      have haR := trace_finite_mem ho
      have hr := Finset.mem_filter.mp haR
      obtain ⟨d, hd, hda⟩ := trace_finite_accepts ho
      have hab := accepts_of_noBump b d (hh.1 d hd) a hda
      have haC : a ∈ candidates C b := (mem_candidates_iff C b a).mpr ⟨hr.1, hab⟩
      have hle : pick C b ≤ (a : WithTop κ) := Finset.min_le haC
      have hne : pick C b ≠ (a : WithTop κ) := Ne.symm hr.2
      exact Or.inl (lt_of_le_of_ne hle hne)

theorem all_top (L : List (WithTop κ)) (h : ∀ a ∈ L, a = ⊤) :
    L = List.replicate L.length ⊤ := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ L, b = ⊤ := by intro b hb; exact h b (by simp [hb])
    simpa [ha, List.replicate_succ] using congrArg (List.cons (⊤ : WithTop κ)) (ih ht)

theorem ordered_split (L : List (WithTop κ))
    (hp : L.Pairwise (fun a d => a < d ∨ d = ⊤)) :
    ∃ zs : List κ, ∃ v : ℕ,
      L = zs.map (fun a : κ => (a : WithTop κ)) ++ List.replicate v ⊤ ∧ zs.Pairwise (· < ·) := by
  induction L with
  | nil => exact ⟨[], 0, rfl, List.Pairwise.nil⟩
  | cons a L ih =>
    have hh := List.pairwise_cons.mp hp
    cases a using WithTop.recTopCoe with
    | top =>
      have he : L = List.replicate L.length ⊤ := all_top L (by
        intro b hb
        rcases hh.1 b hb with hlt | he
        · exact False.elim ((not_top_lt) hlt)
        · exact he)
      refine ⟨[], L.length + 1, ?_, List.Pairwise.nil⟩
      change (⊤ : WithTop κ) :: L = List.replicate (L.length + 1) ⊤
      rw [List.replicate_succ]
      exact congrArg (List.cons (⊤ : WithTop κ)) he
    | coe a =>
      obtain ⟨zs, v, he, hz⟩ := ih hh.2
      refine ⟨a :: zs, v, ?_, ?_⟩
      · simp [he]
      · apply List.pairwise_cons.mpr
        refine ⟨?_, hz⟩
        intro z hzs
        have hzL : (z : WithTop κ) ∈ L := by rw [he]; simp [hzs]
        rcases hh.1 _ hzL with hlt | heq
        · simpa using hlt
        · exact False.elim (WithTop.coe_ne_top heq)

theorem score_map_coe (zs : List κ) : score (zs.map (fun a : κ => (a : WithTop κ))) = zs.length := by
  have hf : (zs.map (fun a : κ => (a : WithTop κ))).filter (fun a => a ≠ ⊤) =
      zs.map (fun a : κ => (a : WithTop κ)) := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨z, hz, he⟩ := List.mem_map.mp ha
    subst a
    simp
  unfold score
  rw [hf, List.length_map]

theorem physical_block_shape (C : Finset κ) (bs : List (Option κ))
    (hp : bs.Pairwise NoBump) : ∃ zs : List κ, ∃ v : ℕ,
      physicalTrace C bs = zs.map (fun a : κ => (a : WithTop κ)) ++ List.replicate v ⊤ ∧
      zs.Pairwise (· < ·) ∧ score (physicalTrace C bs) = zs.length := by
  obtain ⟨zs, v, he, hz⟩ := ordered_split (trace C bs) (trace_ordered C bs hp)
  rw [(physical_block C bs hp).1]
  refine ⟨zs, v, he, hz, ?_⟩
  rw [he, score_append, score_map_coe]
  simp [score]

end BBSPhysical1621

namespace BBSOutputCoupling1610
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]

theorem values_map_coe (zs : List κ) :
    values (zs.map (fun a : κ => (a : WithTop κ))) = zs.toFinset := by
  ext a
  simp

theorem values_replicate_top (v : ℕ) : values (List.replicate v (⊤ : WithTop κ)) = ∅ := by
  ext a
  simp

end BBSOutputCoupling1610

namespace BBSPhysical1621
variable {κ : Type u} [LinearOrder κ] [Inhabited κ]
open BBSExtract1585 BBSOutputCoupling1610

/- Actual sorted physical-block comparison D of1574, with all matching
witnesses constructed in Lean. This remains a local ingredient, not the
whole-root deadline or an OMA.solution. Sources/credits1576 and1620. -/
theorem two_block_comparison (C : Finset κ) (as bs : List κ)
    (ha : as.Pairwise (· ≤ ·)) (hnd : as.Nodup) (hb : bs.Pairwise (· ≤ ·))
    (g0 g1 : ℕ) :
    let first := List.replicate g0 none ++ as.map some
    let carrier := physicalRemaining C first
    let second := List.replicate g1 none ++ bs.map some
    let W := values (trace C first)
    let d := g0 + as.length - score (trace C first)
    ∃ zs : List κ, ∃ v : ℕ,
      physicalTrace carrier second = zs.map (fun a : κ => (a : WithTop κ)) ++ List.replicate v ⊤ ∧
      zs.Pairwise (· < ·) ∧
      min (score (trace as.toFinset second)) (score (trace C first)) ≤
        score (trace W (List.replicate d none ++ zs.map some)) := by
  let first := List.replicate g0 (none : Option κ) ++ as.map some
  let carrier := physicalRemaining C first
  let second := List.replicate g1 (none : Option κ) ++ bs.map some
  let W := values (trace C first)
  let d := g0 + as.length - score (trace C first)
  let X := values (trace as.toFinset second)
  obtain ⟨zs, v, hshape, hz, hsize⟩ := physical_block_shape carrier second (monotone_block bs hb g1)
  have hznd : zs.Nodup := hz.imp (fun {_ _} h => ne_of_lt h)
  have hphys := (physical_block carrier second (monotone_block bs hb g1)).1
  have hvals : values (trace carrier second) = zs.toFinset := by
    rw [← hphys, hshape, values_append, values_map_coe, values_replicate_top, Finset.union_empty]
  have hc : as.toFinset ⊆ carrier := physical_contains_row C as ha g0
  obtain ⟨down, hdown, hdi⟩ := extraction_down_injection hc second
  obtain ⟨G, up, hG, hloss, hup, hui⟩ := first_block_witness C as hnd g0
  have hX : X ⊆ as.toFinset := values_subset_carrier as.toFinset second
  have hl : (X \ G).card ≤ d := by
    apply le_trans (Finset.card_le_card ?_) hloss
    intro a ha
    have hh := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨hX hh.1, hh.2⟩
  have hu : ∀ a ∈ X ∩ G, a < up a ∧ up a ∈ W := by
    intro a ha
    exact hup a (Finset.mem_inter.mp ha).2
  have hiu : Set.InjOn up (X ∩ G : Finset κ) := by
    intro a ha b hb he
    exact hui (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 he
  have hd : ∀ a ∈ X, down a ∈ zs.toFinset ∧ down a ≤ a := by
    intro a ha
    have hh := hdown a ha
    rwa [hvals] at hh
  have hh := local_pairing_comparison X G W zs hznd up down d hl hu hiu hd hdi
  have hxcard : X.card = score (trace as.toFinset second) := extraction_values_card as.toFinset second
  have hwcard : W.card = score (trace C first) := extraction_values_card C first
  rw [hxcard, hwcard] at hh
  exact ⟨zs, v, hshape, hz, hh⟩

end BBSPhysical1621

end BBSGeneric1640

namespace BBSCanonicalScan1642
open BBSGreedy1578 BBSCarrier1581
variable {n : ℕ} [NeZero n]

theorem candidates_at_input (p q : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (b : Option (Fin n)) (hbin : ∀ j, p j = x ↔ b = some j) (j : Fin n) :
    j ∈ BBSGeneric1640.BBSExtract1585.candidates (held p q x) b ↔
      j ∈ held p q x ∧ Eligible p j x := by
  classical
  cases b with
  | none =>
    have hx : ∀ j, p j ≠ x := by intro j hj; have hh := (hbin j).mp hj; cases hh
    simp only [BBSGeneric1640.BBSExtract1585.candidates]
    constructor
    · intro hj
      exact ⟨hj, (eligible_vacuum p x hx j).mpr ((mem_held p q x j).mp hj).1⟩
    · exact fun h => h.1
  | some b =>
    have hb : p b = x := (hbin b).mpr rfl
    simp only [BBSGeneric1640.BBSExtract1585.candidates, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hbj⟩
      exact ⟨hj, (eligible_input p hp x b hb j).mpr ⟨((mem_held p q x j).mp hj).1, hbj⟩⟩
    · rintro ⟨hj, he⟩
      exact ⟨hj, ((eligible_input p hp x b hb j).mp he).2⟩

theorem canonical_pick (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (x : ℤ) (b : Option (Fin n)) (o : WithTop (Fin n))
    (hbin : ∀ j, p j = x ↔ b = some j) (hout : ∀ j, q j = x ↔ o = (j : WithTop (Fin n))) :
    BBSGeneric1640.BBSExtract1585.pick (held p q x) b = o := by
  classical
  unfold BBSGeneric1640.BBSExtract1585.pick
  cases o using WithTop.recTopCoe with
  | top =>
    have hn : ∀ j, q j ≠ x := by
      intro j hj
      have hh := (hout j).mp hj
      exact WithTop.top_ne_coe hh
    have he : BBSGeneric1640.BBSExtract1585.candidates (held p q x) b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hh := (candidates_at_input p q hp x b hbin i).mp hi
      exact no_output p q hq x hn i hh.1 hh.2
    rw [he, Finset.min_empty]
  | coe i =>
    have hi : q i = x := (hout i).mpr rfl
    have hm := output_minimal p q hq x i hi
    apply le_antisymm
    · exact Finset.min_le ((candidates_at_input p q hp x b hbin i).mpr ⟨hm.1, hm.2.1⟩)
    · apply Finset.le_min
      intro j hj
      have hh := (candidates_at_input p q hp x b hbin j).mp hj
      exact WithTop.coe_le_coe.mpr (hm.2.2 j hh.1 hh.2)

theorem canonical_step (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (x : ℤ) (b : Option (Fin n)) (o : WithTop (Fin n))
    (hbin : ∀ j, p j = x ↔ b = some j) (hout : ∀ j, q j = x ↔ o = (j : WithTop (Fin n))) :
    BBSGeneric1640.BBSPhysical1621.step (held p q x) b = held p q (x+1) := by
  classical
  have hpick := canonical_pick p q hp hq x b o hbin hout
  have ha (i : Fin n) : p i < q i := (hq.2.1 i).1
  have ho : (held p q x).filter (fun i => q i ≠ x) = BBSGeneric1640.BBSExtract1585.residual (held p q x) b := by
    ext j
    simp only [BBSGeneric1640.BBSExtract1585.residual, Finset.mem_filter]
    rw [hpick]
    constructor
    · rintro ⟨hj, hn⟩
      refine ⟨hj, ?_⟩
      intro he
      exact hn ((hout j).mpr he.symm)
    · rintro ⟨hj, hn⟩
      refine ⟨hj, ?_⟩
      intro he
      exact hn ((hout j).mp he).symm
  have hi : Finset.univ.filter (fun j => p j = x) = BBSGeneric1640.BBSPhysical1621.stored b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hbin j]
    cases b <;> simp [BBSGeneric1640.BBSPhysical1621.stored, eq_comm]
  rw [held_next p q x ha, ho, hi]
  rfl

noncomputable def occupant (p : Fin n → ℤ) (x : ℤ) : Option (Fin n) :=
  if h : ∃ i, p i = x then some (Classical.choose h) else none

theorem occupant_spec (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ) (j : Fin n) :
    occupant p x = some j ↔ p j = x := by
  classical
  unfold occupant
  split_ifs with h
  · constructor
    · intro he
      have hh : Classical.choose h = j := Option.some.inj he
      simpa only [hh] using Classical.choose_spec h
    · intro hj
      have hh : Classical.choose h = j := hp ((Classical.choose_spec h).trans hj.symm)
      simp [hh]
  · constructor
    · intro he; cases he
    · intro hj; exact False.elim (h ⟨j, hj⟩)

noncomputable def cells (p : Fin n → ℤ) : ℤ → ℕ → List (Option (Fin n))
  | _, 0 => []
  | x, L+1 => occupant p x :: cells p (x+1) L

theorem greedy_scan (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (x : ℤ) (L : ℕ) :
    BBSGeneric1640.BBSPhysical1621.physicalTrace (held p q x) (cells p x L) = cells q x L ∧
      BBSGeneric1640.BBSPhysical1621.physicalRemaining (held p q x) (cells p x L) = held p q (x + (L : ℤ)) := by
  induction L generalizing x with
  | zero =>
    constructor
    · rfl
    · simp [cells, BBSGeneric1640.BBSPhysical1621.physicalRemaining]
  | succ L ih =>
    have hin (j : Fin n) : p j = x ↔ occupant p x = some j := (occupant_spec p hp x j).symm
    have hout (j : Fin n) : q j = x ↔ (occupant q x : WithTop (Fin n)) = (j : WithTop (Fin n)) :=
      (occupant_spec q hq.1 x j).symm
    have hpick := canonical_pick p q hp hq x (occupant p x) (occupant q x) hin hout
    have hstep := canonical_step p q hp hq x (occupant p x) (occupant q x) hin hout
    have hh := ih (x+1)
    constructor
    · simp only [cells, BBSGeneric1640.BBSPhysical1621.physicalTrace, hpick, hstep]
      exact congrArg (List.cons (occupant q x)) hh.1
    · simp only [cells, BBSGeneric1640.BBSPhysical1621.physicalRemaining, hstep]
      have he : x+1+(L : ℤ) = x+((L+1 : ℕ) : ℤ) := by omega
      simpa only [he] using hh.2

theorem move_scan (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ) (L : ℕ) :
    BBSGeneric1640.BBSPhysical1621.physicalTrace (held p (BBSPrefix1533.move p) x) (cells p x L) =
      cells (BBSPrefix1533.move p) x L ∧
    BBSGeneric1640.BBSPhysical1621.physicalRemaining (held p (BBSPrefix1533.move p) x) (cells p x L) =
      held p (BBSPrefix1533.move p) (x + (L : ℤ)) :=
  greedy_scan p (BBSPrefix1533.move p) hp (move_greedy p hp) x L

end BBSCanonicalScan1642

namespace BBSGeneric1640.RunEnergy1646
open BBSExtract1585 BBSOutputCoupling1610 BBSPhysical1621

theorem ordinary_deadline (r F E h k : ℕ) (hF : F = E+k) (hE : E ≤ r*h) (hk : h ≤ k) :
    F ≤ (r+1)*k := by
  have hm := Nat.mul_le_mul_left r hk
  nlinarith

theorem strict_deadline (r F E h k : ℕ) (hF : F = E+k) (hE : E+1 ≤ r*h) (hk : h ≤ k) :
    F+1 ≤ (r+1)*k := by
  have hm := Nat.mul_le_mul_left r hk
  nlinarith

theorem coenergy_deadline (r F k h H : ℕ) (hF : F+1 ≤ (r+1)*k)
    (hE : F ≤ r*h) (hh : 0 < h) (hc : min h k ≤ H) : F+1 ≤ (r+1)*H := by
  by_cases hk : k ≤ H
  · have hm := Nat.mul_le_mul_left (r+1) hk
    omega
  · have hhH : h ≤ H := by omega
    have hpos : 0 < H := lt_of_lt_of_le hh hhH
    have hm := Nat.mul_le_mul_left r hhH
    nlinarith

variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

def energy (as bs : List κ) (g : ℕ) : ℕ :=
  score (trace as.toFinset (List.replicate g none ++ bs.map some))

theorem energy_gap (as bs : List κ) (g : ℕ) :
    energy as bs g = min as.toFinset.card (g + energy as bs 0) := by
  simpa [energy] using gap_score as.toFinset g (bs.map some)

theorem energy_le_length (as bs : List κ) (g : ℕ) : energy as bs g ≤ as.length := by
  exact (score_le_card as.toFinset _).trans (List.toFinset_card_le as)

theorem energy_gap_mono (as bs : List κ) {g h : ℕ} (hgh : g ≤ h) :
    energy as bs g ≤ energy as bs h := by
  rw [energy_gap as bs g, energy_gap as bs h]
  exact min_le_min le_rfl (Nat.add_le_add_right hgh _)

theorem energy_large_gap (as bs : List κ) (g : ℕ) (hg : as.toFinset.card ≤ g) :
    energy as bs g = as.toFinset.card := by
  rw [energy_gap]
  omega

theorem energy_pos_gap (as bs : List κ) (a : κ) (ha : a ∈ as) (g : ℕ) (hg : 0 < g) :
    0 < energy as bs g := by
  have hc : 0 < as.toFinset.card := Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩
  rw [energy_gap]
  omega

theorem score_pos (C : Finset κ) (b : Option κ) (bs : List (Option κ))
    (hC : (candidates C b).Nonempty) : 0 < score (trace C (b :: bs)) := by
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty hC
  change pick C b = (a : WithTop κ) at ha
  have hs : score (trace C (b :: bs)) = 1 + score (trace (residual C b) bs) := by
    simp [score, trace, ha, Nat.add_comm]
  omega

theorem energy_pos_descent (as : List κ) (b : κ) (bs : List κ) (a : κ)
    (ha : a ∈ as) (hab : b < a) : 0 < energy as (b :: bs) 0 := by
  change 0 < score (trace as.toFinset (some b :: bs.map some))
  apply score_pos
  exact ⟨a, (mem_candidates_iff _ _ _).mpr ⟨List.mem_toFinset.mpr ha, by simp [accepts, hab]⟩⟩

theorem trace_inert (C : Finset κ) (bs : List (Option κ))
    (hI : ∀ b ∈ bs, ∀ a ∈ C, accepts b a = false) :
    trace C bs = List.replicate bs.length ⊤ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have he : candidates C b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have hh := (mem_candidates_iff C b a).mp ha
      have hf := hI b (by simp) a hh.1
      simp [hf] at hh
    have hp : pick C b = ⊤ := by rw [pick, he, Finset.min_empty]
    have ht : ∀ d ∈ bs, ∀ a ∈ C, accepts d a = false := by
      intro d hd
      exact hI d (by simp [hd])
    simp only [trace, residual_eq_self hp, hp, ih ht, List.length_cons, List.replicate_succ]

theorem energy_zero_ordered (as bs : List κ) (h : ∀ a ∈ as, ∀ b ∈ bs, a ≤ b) :
    energy as bs 0 = 0 := by
  have ht : trace as.toFinset (bs.map some) = List.replicate bs.length ⊤ := by
    have hh := trace_inert as.toFinset (bs.map some) (by
      intro d hd a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
      have hab := h a (List.mem_toFinset.mp ha) b hb
      simp [accepts, not_lt_of_ge hab])
    simpa using hh
  simp [energy, ht, score]

theorem two_block_shapes (C : Finset κ) (as bs : List κ)
    (ha : as.Pairwise (· ≤ ·)) (hnd : as.Nodup) (hb : bs.Pairwise (· ≤ ·))
    (g0 g1 : ℕ) :
    let first := List.replicate g0 none ++ as.map some
    let carrier := physicalRemaining C first
    let second := List.replicate g1 none ++ bs.map some
    ∃ ws zs : List κ, ∃ v w : ℕ,
      physicalTrace C first = ws.map (fun a : κ => (a : WithTop κ)) ++ List.replicate v ⊤ ∧
      physicalTrace carrier second = zs.map (fun a : κ => (a : WithTop κ)) ++ List.replicate w ⊤ ∧
      ws.Pairwise (· < ·) ∧ zs.Pairwise (· < ·) ∧
      ws.length+v = g0+as.length ∧ zs.length+w = g1+bs.length ∧
      energy as bs g1 ≤ zs.length ∧ min (energy as bs g1) ws.length ≤ energy ws zs v := by
  let first := List.replicate g0 (none : Option κ) ++ as.map some
  let carrier := physicalRemaining C first
  let second := List.replicate g1 (none : Option κ) ++ bs.map some
  obtain ⟨ws, v, hws, hw, hks⟩ := physical_block_shape C first (monotone_block as ha g0)
  obtain ⟨zs, w, hzs, hz, hcomp⟩ := two_block_comparison C as bs ha hnd hb g0 g1
  have hp1 := (physical_block C first (monotone_block as ha g0)).1
  have hp2 := (physical_block carrier second (monotone_block bs hb g1)).1
  have hlen1 : ws.length+v = g0+as.length := by
    have hh := congrArg List.length hws
    rw [hp1, trace_length] at hh
    simpa [first] using hh.symm
  have hlen2 : zs.length+w = g1+bs.length := by
    have hh := congrArg List.length hzs
    rw [hp2, trace_length] at hh
    simpa [second] using hh.symm
  have hk1 : score (trace C first) = ws.length := by rw [← hp1]; exact hks
  have hk2 : score (trace carrier second) = zs.length := by
    rw [← hp2, hzs, score_append, score_map_coe]
    simp [score]
  have hW : values (trace C first) = ws.toFinset := by
    rw [← hp1, hws, values_append, values_map_coe, values_replicate_top, Finset.union_empty]
  have hd : g0+as.length-score (trace C first) = v := by omega
  have hB : energy as bs g1 ≤ zs.length := by
    have hh := score_mono (physical_contains_row C as ha g0) second
    rw [hk2] at hh
    exact hh
  rw [hW, hd, hk1] at hcomp
  exact ⟨ws, zs, v, w, hws, hzs, hw, hz, hlen1, hlen2, hB, hcomp⟩

end BBSGeneric1640.RunEnergy1646

namespace BBSGeneric1640.CanonicalBlocks1652
open BBSExtract1585 BBSOutputCoupling1610 BBSPhysical1621 RunEnergy1646
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

def finiteList : List (WithTop κ) → List κ
  | [] => []
  | o :: os => WithTop.recTopCoe (finiteList os) (fun a => a :: finiteList os) o

theorem finiteList_append (L R : List (WithTop κ)) :
    finiteList (L ++ R) = finiteList L ++ finiteList R := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    cases o using WithTop.recTopCoe <;> simp [finiteList, ih]

theorem finiteList_map_coe (as : List κ) : finiteList (as.map (fun a : κ => (a : WithTop κ))) = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [finiteList, ih]

theorem finiteList_top (v : ℕ) : finiteList (List.replicate v (⊤ : WithTop κ)) = [] := by
  induction v with
  | zero => rfl
  | succ v ih => simp [finiteList, List.replicate_succ, ih]

def block (g : ℕ) (as : List κ) : List (Option κ) := List.replicate g none ++ as.map some

def row (C : Finset κ) (g : ℕ) (as : List κ) : List κ := finiteList (physicalTrace C (block g as))

def gap (C : Finset κ) (g : ℕ) (as : List κ) : ℕ := g+as.length-(row C g as).length

theorem physicalTrace_length (C : Finset κ) (bs : List (Option κ)) :
    (physicalTrace C bs).length = bs.length := by
  induction bs generalizing C with
  | nil => rfl
  | cons b bs ih => simp [physicalTrace, ih]

theorem physicalTrace_append (C : Finset κ) (xs ys : List (Option κ)) :
    physicalTrace C (xs ++ ys) = physicalTrace C xs ++ physicalTrace (physicalRemaining C xs) ys := by
  induction xs generalizing C with
  | nil => rfl
  | cons b xs ih => simp [physicalTrace, physicalRemaining, ih]

theorem physicalRemaining_append (C : Finset κ) (xs ys : List (Option κ)) :
    physicalRemaining C (xs ++ ys) = physicalRemaining (physicalRemaining C xs) ys := by
  induction xs generalizing C with
  | nil => rfl
  | cons b xs ih => exact ih (step C b)

theorem row_shape (C : Finset κ) (as : List κ) (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    physicalTrace C (block g as) = (row C g as).map (fun a : κ => (a : WithTop κ)) ++
      List.replicate (gap C g as) ⊤ ∧ (row C g as).Pairwise (· < ·) := by
  obtain ⟨ws, v, he, hw, hs⟩ := physical_block_shape C (block g as) (monotone_block as ha g)
  have hr : row C g as = ws := by
    unfold row
    rw [he, finiteList_append, finiteList_map_coe, finiteList_top, List.append_nil]
  have hlen : ws.length+v = g+as.length := by
    have hh := congrArg List.length he
    rw [physicalTrace_length] at hh
    simpa [block] using hh.symm
  have hg : gap C g as = v := by unfold gap; rw [hr]; omega
  rw [hr, hg]
  exact ⟨he, hw⟩

theorem row_score (C : Finset κ) (as : List κ) (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    score (trace C (block g as)) = (row C g as).length := by
  have hp : physicalTrace C (block g as) = trace C (block g as) :=
    (physical_block C _ (monotone_block as ha g)).1
  rw [← hp, (row_shape C as ha g).1, score_append, score_map_coe]
  simp [score]

theorem row_values (C : Finset κ) (as : List κ) (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    values (trace C (block g as)) = (row C g as).toFinset := by
  have hp : physicalTrace C (block g as) = trace C (block g as) :=
    (physical_block C _ (monotone_block as ha g)).1
  rw [← hp, (row_shape C as ha g).1, values_append, values_map_coe, values_replicate_top, Finset.union_empty]

theorem row_length_gap (C : Finset κ) (as : List κ) (ha : as.Pairwise (· ≤ ·)) (g : ℕ) :
    (row C g as).length + gap C g as = g+as.length := by
  have hh := score_le_inputs C (block g as)
  rw [row_score C as ha g] at hh
  have hl : (block g as).length = g+as.length := by simp [block]
  rw [hl] at hh
  unfold gap
  omega

theorem row_next_length (C : Finset κ) (as bs : List κ)
    (ha : as.Pairwise (· ≤ ·)) (hb : bs.Pairwise (· ≤ ·)) (g0 g1 : ℕ) :
    energy as bs g1 ≤ (row (physicalRemaining C (block g0 as)) g1 bs).length := by
  have hc : as.toFinset ⊆ physicalRemaining C (block g0 as) := physical_contains_row C as ha g0
  have hh := score_mono hc (block g1 bs)
  rw [row_score (physicalRemaining C (block g0 as)) bs hb g1] at hh
  exact hh

theorem row_next_energy (C : Finset κ) (as bs : List κ)
    (ha : as.Pairwise (· ≤ ·)) (hnd : as.Nodup) (hb : bs.Pairwise (· ≤ ·)) (g0 g1 : ℕ) :
    min (energy as bs g1) (row C g0 as).length ≤
      energy (row C g0 as) (row (physicalRemaining C (block g0 as)) g1 bs) (gap C g0 as) := by
  obtain ⟨ws, zs, v, w, hw, hz, hwo, hzo, hlen1, hlen2, hB, hcomp⟩ :=
    two_block_shapes C as bs ha hnd hb g0 g1
  have hws : row C g0 as = ws := by
    unfold row block
    rw [hw, finiteList_append, finiteList_map_coe, finiteList_top, List.append_nil]
  have hzs : row (physicalRemaining C (block g0 as)) g1 bs = zs := by
    unfold row block
    rw [hz, finiteList_append, finiteList_map_coe, finiteList_top, List.append_nil]
  have hv : gap C g0 as = v := by unfold gap; rw [hws]; omega
  rw [hws, hzs, hv]
  exact hcomp

def flushRow (C : Finset κ) : List κ := row C C.card []

theorem flush_score (C : Finset κ) : score (trace C (List.replicate C.card none)) = C.card := by
  simpa [score, trace] using gap_score C C.card []

theorem flush_length (C : Finset κ) : (flushRow C).length = C.card := by
  rw [flushRow, ← row_score C [] (by simp) C.card]
  simpa [block] using flush_score C

theorem flush_gap (C : Finset κ) : gap C C.card [] = 0 := by
  unfold gap
  have hh := flush_length C
  simp only [flushRow] at hh
  rw [hh]
  simp

theorem flush_trace (C : Finset κ) : physicalTrace C (List.replicate C.card none) =
    (flushRow C).map (fun a : κ => (a : WithTop κ)) := by
  have hh := (row_shape C [] (by simp) C.card).1
  simpa [block, flushRow, flush_gap C] using hh

theorem flush_remaining (C : Finset κ) : physicalRemaining C (List.replicate C.card none) = ∅ := by
  have hh := finiteTrace_count C (List.replicate C.card none)
  change score (trace C (List.replicate C.card none)) +
    (remaining C (List.replicate C.card none)).card = C.card at hh
  rw [flush_score C] at hh
  have hc : remaining C (List.replicate C.card none) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hp := (physical_block C (block C.card []) (monotone_block [] (by simp) C.card)).2
  have hi : inputSet (List.replicate C.card (none : Option κ)) = ∅ := by
    simpa using inputSet_block ([] : List κ) C.card
  simpa [block, hc, hi] using hp

theorem flush_values (C : Finset κ) : (flushRow C).toFinset = C := by
  have hval := row_values C [] (by simp) C.card
  have hsub : (flushRow C).toFinset ⊆ C := by
    rw [flushRow, ← hval]
    exact values_subset_carrier C _
  have hnd : (flushRow C).Nodup :=
    ((row_shape C [] (by simp) C.card).2).imp (fun {_ _} h => ne_of_lt h)
  apply Finset.eq_of_subset_of_card_le hsub
  rw [List.toFinset_card_of_nodup hnd, flush_length]

def complete (C : Finset κ) (bs : List (Option κ)) : List (Option κ) :=
  (show List (Option κ) from physicalTrace C bs) ++ (flushRow (physicalRemaining C bs)).map some

theorem complete_scan (C : Finset κ) (bs : List (Option κ)) :
    complete C bs = physicalTrace C (bs ++ List.replicate (physicalRemaining C bs).card none) := by
  rw [physicalTrace_append, flush_trace]
  rfl

end BBSGeneric1640.CanonicalBlocks1652

namespace BBSGeneric1640.Streams1659
open BBSExtract1585 BBSPhysical1621 RunEnergy1646 CanonicalBlocks1652
abbrev Chunk (κ : Type*) := ℕ × List κ
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

def word : List (Chunk κ) → List (Option κ)
  | [] => []
  | (g,A) :: xs => block g A ++ word xs

def boundary (A : List κ) : List (Chunk κ) → ℕ
  | [] => A.length
  | (g,B) :: _ => energy A B g

def Regular : List (Chunk κ) → Prop
  | [] => True
  | (_,A) :: xs => A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs

def Bound (r : ℕ) : ℕ → List (Chunk κ) → Prop
  | _, [] => True
  | offset, (g,A) :: xs =>
    let E := offset+g+A.length
    E ≤ r*boundary A xs ∧ (xs ≠ [] → E+1 ≤ r*boundary A xs) ∧ Bound r E xs

def bumpLead (v : ℕ) : List (Chunk κ) → List (Chunk κ)
  | [] => []
  | (g,A) :: xs => (v+g,A) :: xs

def rawPass : Finset κ → List (Chunk κ) → List (Chunk κ)
  | C, [] => [(0,flushRow C)]
  | C, (g,A) :: xs => (0,row C g A) ::
      bumpLead (gap C g A) (rawPass (physicalRemaining C (block g A)) xs)

def headRow (C : Finset κ) : List (Chunk κ) → List κ
  | [] => flushRow C
  | (g,A) :: _ => row C g A

theorem rawPass_ne_nil (C : Finset κ) (xs : List (Chunk κ)) : rawPass C xs ≠ [] := by
  cases xs with
  | nil => simp [rawPass]
  | cons b xs => rcases b with ⟨g,A⟩; simp [rawPass]

theorem word_bump (v : ℕ) (xs : List (Chunk κ)) (hxs : xs ≠ []) :
    word (bumpLead v xs) = List.replicate v none ++ word xs := by
  cases xs with
  | nil => exact False.elim (hxs rfl)
  | cons b xs =>
    rcases b with ⟨g,A⟩
    change (List.replicate (v+g) none ++ A.map some) ++ word xs =
      List.replicate v none ++ ((List.replicate g none ++ A.map some) ++ word xs)
    rw [List.replicate_add]
    simp only [List.append_assoc]

theorem Regular_bump (v : ℕ) (xs : List (Chunk κ)) : Regular (bumpLead v xs) ↔ Regular xs := by
  cases xs with
  | nil => rfl
  | cons b xs => rcases b with ⟨g,A⟩; rfl

theorem Bound_bump (r offset v : ℕ) (xs : List (Chunk κ)) :
    Bound r offset (bumpLead v xs) ↔ Bound r (offset+v) xs := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    rcases b with ⟨g,A⟩
    simp only [Bound, bumpLead, Nat.add_assoc]

theorem boundary_bump_raw (C : Finset κ) (xs : List (Chunk κ)) (A : List κ) (v : ℕ) :
    boundary A (bumpLead v (rawPass C xs)) = energy A (headRow C xs) v := by
  cases xs with
  | nil => simp [rawPass, bumpLead, boundary, headRow]
  | cons b xs => rcases b with ⟨g,B⟩; simp [rawPass, bumpLead, boundary, headRow]

theorem complete_append (C : Finset κ) (xs ys : List (Option κ)) :
    complete C (xs ++ ys) = (show List (Option κ) from physicalTrace C xs) ++
      complete (physicalRemaining C xs) ys := by
  simp only [complete, physicalTrace_append, physicalRemaining_append]
  exact List.append_assoc (show List (Option κ) from physicalTrace C xs)
    (show List (Option κ) from physicalTrace (physicalRemaining C xs) ys)
    ((flushRow (physicalRemaining (physicalRemaining C xs) ys)).map some)

theorem regular_rows (xs : List (Chunk κ)) (h : Regular xs) :
    ∀ b ∈ xs, b.2.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    rcases b with ⟨g,A⟩
    have hh : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hh.2.1.imp (fun {_ _} h => h.le)
    · exact ih hh.2.2.2 b hb

theorem rawPass_word (C : Finset κ) (xs : List (Chunk κ))
    (hs : ∀ b ∈ xs, b.2.Pairwise (· ≤ ·)) : word (rawPass C xs) = complete C (word xs) := by
  induction xs generalizing C with
  | nil => simp [rawPass, word, block, complete, physicalTrace, physicalRemaining] <;> rfl
  | cons b xs ih =>
    rcases b with ⟨g,A⟩
    let C' := physicalRemaining C (block g A)
    have ha : A.Pairwise (· ≤ ·) := hs (g,A) (by simp)
    have ht : ∀ b ∈ xs, b.2.Pairwise (· ≤ ·) := by intro b hb; exact hs b (by simp [hb])
    have hrow : (show List (Option κ) from physicalTrace C (block g A)) =
        (row C g A).map some ++ List.replicate (gap C g A) none := (row_shape C A ha g).1
    change block 0 (row C g A) ++ word (bumpLead (gap C g A) (rawPass C' xs)) =
      complete C (block g A ++ word xs)
    rw [word_bump _ _ (rawPass_ne_nil C' xs), ih C' ht, complete_append, hrow]
    simp [block, List.append_assoc] <;> rfl

theorem head_bounds (C : Finset κ) (A : List κ) (g : ℕ) (xs : List (Chunk κ))
    (ha : A.Pairwise (· ≤ ·)) (hnd : A.Nodup)
    (hs : ∀ b ∈ xs, b.2.Pairwise (· ≤ ·)) :
    let C' := physicalRemaining C (block g A)
    boundary A xs ≤ (headRow C' xs).length ∧
      min (boundary A xs) (row C g A).length ≤
        energy (row C g A) (headRow C' xs) (gap C g A) := by
  let C' := physicalRemaining C (block g A)
  cases xs with
  | nil =>
    have hc : A.toFinset ⊆ C' := physical_contains_row C A ha g
    have hcard : A.toFinset.card ≤ C'.card := Finset.card_le_card hc
    have he : energy A [] C'.card = A.length := by
      rw [energy_large_gap A [] C'.card hcard, List.toFinset_card_of_nodup hnd]
    have hL := row_next_length C A [] ha (by simp) g C'.card
    have hE := row_next_energy C A [] ha hnd (by simp) g C'.card
    simpa only [boundary, headRow, flushRow, he] using And.intro hL hE
  | cons b xs =>
    rcases b with ⟨h,B⟩
    have hb : B.Pairwise (· ≤ ·) := hs (h,B) (by simp)
    exact ⟨row_next_length C A B ha hb g h, row_next_energy C A B ha hnd hb g h⟩

end BBSGeneric1640.Streams1659

namespace BBSGeneric1640.Streams1659
open BBSExtract1585 BBSPhysical1621 RunEnergy1646 CanonicalBlocks1652
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

theorem prepend_good (r offset E v : ℕ) (R : List κ) (ys : List (Chunk κ))
    (hR : R ≠ []) (hSort : R.Pairwise (· < ·)) (hReg : Regular ys) (hBound : Bound r E ys)
    (hE : offset+R.length+v = E) (hH : 0 < boundary R (bumpLead v ys))
    (hF : offset+R.length+1 ≤ r*boundary R (bumpLead v ys)) :
    Regular ((0,R) :: bumpLead v ys) ∧ Bound r offset ((0,R) :: bumpLead v ys) := by
  refine ⟨⟨hR, hSort, hH, (Regular_bump v ys).mpr hReg⟩, ?_⟩
  change offset+0+R.length ≤ r*boundary R (bumpLead v ys) ∧
    (bumpLead v ys ≠ [] → offset+0+R.length+1 ≤ r*boundary R (bumpLead v ys)) ∧
      Bound r (offset+0+R.length) (bumpLead v ys)
  refine ⟨by omega, fun _ => by simpa using hF, ?_⟩
  apply (Bound_bump r (offset+0+R.length) v ys).mpr
  have he : offset+0+R.length+v = E := by simpa using hE
  rw [he]
  exact hBound

theorem rawPass_deadline (r offset : ℕ) (C : Finset κ) (P : List κ) (xs : List (Chunk κ))
    (hPnd : P.Nodup) (hPC : P.toFinset ⊆ C) (hReg : Regular xs) (hBound : Bound r offset xs)
    (hPos : 0 < boundary P xs) (hPrev : offset ≤ r*boundary P xs)
    (hStrict : xs ≠ [] → offset+1 ≤ r*boundary P xs) :
    Regular (rawPass C xs) ∧ Bound (r+1) offset (rawPass C xs) := by
  induction xs generalizing offset C P with
  | nil =>
    have hCP : P.length ≤ C.card := by
      rw [← List.toFinset_card_of_nodup hPnd]
      exact Finset.card_le_card hPC
    have hKP : P.length ≤ (flushRow C).length := by rwa [flush_length]
    have hK : 0 < (flushRow C).length := lt_of_lt_of_le hPos hKP
    have hne : flushRow C ≠ [] := by intro he; simp [he] at hK
    have hSort : (flushRow C).Pairwise (· < ·) := (row_shape C [] (by simp) C.card).2
    have hF := ordinary_deadline r (offset+(flushRow C).length) offset P.length
      (flushRow C).length rfl hPrev hKP
    change Regular [(0,flushRow C)] ∧ Bound (r+1) offset [(0,flushRow C)]
    refine ⟨⟨hne, hSort, hK, trivial⟩, ?_⟩
    refine ⟨by simpa [boundary] using hF, ?_, trivial⟩
    intro hnil
    exact False.elim (hnil rfl)
  | cons b xs ih =>
    rcases b with ⟨g,A⟩
    let C' := physicalRemaining C (block g A)
    let R := row C g A
    let v := gap C g A
    let E := offset+g+A.length
    let F := offset+R.length
    let h := boundary A xs
    let H := energy R (headRow C' xs) v
    have hA : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < h ∧ Regular xs := hReg
    have hAle : A.Pairwise (· ≤ ·) := hA.2.1.imp (fun {_ _} h => h.le)
    have hAnd : A.Nodup := hA.2.1.imp (fun {_ _} h => ne_of_lt h)
    have hB : E ≤ r*h ∧ (xs ≠ [] → E+1 ≤ r*h) ∧ Bound r E xs := hBound
    have hKprev : boundary P ((g,A)::xs) ≤ R.length := by
      have hh := score_mono hPC (block g A)
      rw [row_score C A hAle g] at hh
      exact hh
    have hK : 0 < R.length := lt_of_lt_of_le hPos hKprev
    have hRne : R ≠ [] := by intro he; simp [he] at hK
    have hRsort : R.Pairwise (· < ·) := (row_shape C A hAle g).2
    have hF : F+1 ≤ (r+1)*R.length := strict_deadline r F offset
      (boundary P ((g,A)::xs)) R.length rfl (hStrict (by simp)) hKprev
    have hLen : R.length+v = g+A.length := row_length_gap C A hAle g
    have hFE : F ≤ E := by dsimp [F, E]; omega
    have hHeads := head_bounds C A g xs hAle hAnd (regular_rows xs hA.2.2.2)
    have hComp : min h R.length ≤ H := hHeads.2
    have hH : 0 < H := by omega
    have hFD : F+1 ≤ (r+1)*H := coenergy_deadline r F R.length h H hF
      (hFE.trans hB.1) hA.2.2.1 hComp
    have hContains : A.toFinset ⊆ C' := physical_contains_row C A hAle g
    have ht := ih E C' A hAnd hContains hA.2.2.2 hB.2.2 hA.2.2.1 hB.1 hB.2.1
    have hOffset : offset+R.length+v = E := by dsimp [E]; omega
    have hBoundary : boundary R (bumpLead v (rawPass C' xs)) = H := boundary_bump_raw C' xs R v
    exact prepend_good (r+1) offset E v R (rawPass C' xs) hRne hRsort ht.1 ht.2 hOffset
      (by rw [hBoundary]; exact hH) (by rw [hBoundary]; exact hFD)

end BBSGeneric1640.Streams1659

namespace BBSGeneric1640.Streams1659
open BBSExtract1585 BBSPhysical1621 RunEnergy1646 CanonicalBlocks1652
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

theorem head_incoming (C : Finset κ) (xs : List (Chunk κ))
    (hs : ∀ b ∈ xs, b.2.Pairwise (· ≤ ·)) :
    boundary (flushRow C) xs = (headRow C xs).length := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    rcases b with ⟨g,A⟩
    simp only [boundary, headRow, energy, flush_values]
    exact row_score C A (hs (g,A) (by simp)) g

theorem Bound_pos (r offset : ℕ) (xs : List (Chunk κ))
    (hReg : Regular xs) (hBound : Bound r offset xs) (hxs : xs ≠ []) : 0 < r := by
  cases xs with
  | nil => exact False.elim (hxs rfl)
  | cons b xs =>
    rcases b with ⟨g,A⟩
    have hne : A ≠ [] := hReg.1
    have hL : 0 < A.length := by cases A with
      | nil => exact False.elim (hne rfl)
      | cons a A => simp
    have hB : offset+g+A.length ≤ r*boundary A xs := hBound.1
    by_contra hn
    have hr : r = 0 := by omega
    rw [hr, Nat.zero_mul] at hB
    omega

theorem pass_envelope (r : ℕ) (C : Finset κ) (xs : List (Chunk κ))
    (hReg : Regular xs) (hBound : Bound r 0 xs) :
    ∃ ys : List (Chunk κ), Regular ys ∧ Bound (r+1) 0 ys ∧ word ys = complete C (word xs) := by
  have hs := regular_rows xs hReg
  by_cases hp : 0 < (headRow C xs).length
  · let P := flushRow C
    have hPnd : P.Nodup := ((row_shape C [] (by simp) C.card).2).imp (fun {_ _} h => ne_of_lt h)
    have hPC : P.toFinset ⊆ C := by rw [flush_values]
    have hPos : 0 < boundary P xs := by rw [head_incoming C xs hs]; exact hp
    have hStrict : xs ≠ [] → 0+1 ≤ r*boundary P xs := by
      intro hxs
      exact Nat.succ_le_of_lt (Nat.mul_pos (Bound_pos r 0 xs hReg hBound hxs) hPos)
    have hg := rawPass_deadline r 0 C P xs hPnd hPC hReg hBound hPos (Nat.zero_le _) hStrict
    exact ⟨rawPass C xs, hg.1, hg.2, rawPass_word C xs hs⟩
  · have hz : (headRow C xs).length = 0 := by omega
    cases xs with
    | nil =>
      have he : flushRow C = [] := by simpa [headRow] using hz
      refine ⟨[], trivial, trivial, ?_⟩
      change [] = complete C []
      simp only [complete, physicalTrace, physicalRemaining, he, List.map_nil]
      rfl
    | cons b xs =>
      rcases b with ⟨g,A⟩
      let C' := physicalRemaining C (block g A)
      let R := row C g A
      let v := gap C g A
      let E := g+A.length
      have hRnil : R = [] := by have hh : R.length = 0 := hz; simpa using hh
      have hA : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs := hReg
      have hAle : A.Pairwise (· ≤ ·) := hA.2.1.imp (fun {_ _} h => h.le)
      have hAnd : A.Nodup := hA.2.1.imp (fun {_ _} h => ne_of_lt h)
      have hB : E ≤ r*boundary A xs ∧ (xs ≠ [] → E+1 ≤ r*boundary A xs) ∧ Bound r E xs := by
        simpa only [Bound, Nat.zero_add] using hBound
      have hContains : A.toFinset ⊆ C' := physical_contains_row C A hAle g
      have ht := rawPass_deadline r E C' A xs hAnd hContains hA.2.2.2 hB.2.2 hA.2.2.1 hB.1 hB.2.1
      have hLen : R.length+v = g+A.length := row_length_gap C A hAle g
      have hv : v = E := by have hh : R.length = 0 := hz; dsimp [E]; omega
      let ys := bumpLead v (rawPass C' xs)
      refine ⟨ys, (Regular_bump v _).mpr ht.1, ?_, ?_⟩
      · apply (Bound_bump (r+1) 0 v (rawPass C' xs)).mpr
        simpa only [Nat.zero_add, hv] using ht.2
      · have hw := rawPass_word C ((g,A)::xs) hs
        change word ((0,R)::ys) = complete C (word ((g,A)::xs)) at hw
        have he : block 0 R = [] := by rw [hRnil]; rfl
        simpa only [word, he, List.nil_append] using hw

def tandem : List (Finset κ) → List (Option κ)
  | [] => []
  | C :: cs => complete C (tandem cs)

theorem tandem_envelope (cs : List (Finset κ)) :
    ∃ xs : List (Chunk κ), Regular xs ∧ Bound cs.length 0 xs ∧ word xs = tandem cs := by
  induction cs with
  | nil => exact ⟨[], trivial, trivial, rfl⟩
  | cons C cs ih =>
    obtain ⟨xs, hR, hB, hw⟩ := ih
    obtain ⟨ys, hRy, hBy, hwy⟩ := pass_envelope cs.length C xs hR hB
    refine ⟨ys, hRy, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.succ_eq_add_one] using hBy
    · simpa only [hw, tandem] using hwy

theorem boundary_le_length (A : List κ) (xs : List (Chunk κ)) : boundary A xs ≤ A.length := by
  cases xs with
  | nil => exact le_rfl
  | cons b xs => rcases b with ⟨g,B⟩; exact energy_le_length A B g

theorem Bound_first_length (r offset g : ℕ) (A : List κ) (xs : List (Chunk κ))
    (h : Bound r offset ((g,A)::xs)) : offset+g+A.length ≤ r*A.length ∧
      (xs ≠ [] → offset+g+A.length+1 ≤ r*A.length) := by
  have hm := Nat.mul_le_mul_left r (boundary_le_length A xs)
  exact ⟨h.1.trans hm, fun hxs => (h.2.1 hxs).trans hm⟩

end BBSGeneric1640.Streams1659

namespace BBSCanonicalScan1642
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581
open BBSGeneric1640.BBSPhysical1621 BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

@[simp] theorem cells_length (p : Fin n → ℤ) (x : ℤ) (L : ℕ) : (cells p x L).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp only [cells, List.length_cons, ih]

theorem cells_get (p : Fin n → ℤ) (x : ℤ) (L k : ℕ) (hk : k < L) :
    (cells p x L)[k]'(by rw [cells_length]; exact hk) = occupant p (x+(k : ℤ)) := by
  induction L generalizing x k with
  | zero => omega
  | succ L ih =>
    cases k with
    | zero => simp [cells]
    | succ k =>
      have hk' : k < L := by omega
      have hh := ih (x+1) k hk'
      simpa [cells, Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using hh

theorem cells_append (p : Fin n → ℤ) (x : ℤ) (a b : ℕ) :
    cells p x (a+b) = cells p x a ++ cells p (x+(a : ℤ)) b := by
  induction a generalizing x with
  | zero => simp [cells]
  | succ a ih =>
    simp only [Nat.succ_add, cells, List.cons_append]
    rw [ih (x+1)]
    have he : x+((a+1 : ℕ) : ℤ) = x+1+(a : ℤ) := by omega
    rw [he]

theorem occupant_vacuum_lt (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (h : ∀ j, p j < x) : occupant p x = none := by
  cases he : occupant p x with
  | none => rfl
  | some i =>
    have hi := (occupant_spec p hp x i).mp he
    have hb := h i
    omega

theorem cells_vacuum_lt (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (L : ℕ) (h : ∀ j, p j < x) : cells p x L = List.replicate L none := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih =>
    have ht : ∀ j, p j < x+1 := by intro j; have := h j; omega
    simp only [cells, occupant_vacuum_lt p hp x h, ih (x+1) ht, List.replicate_succ]

def Realizes (p : Fin n → ℤ) (x : ℤ) (bs : List (Option (Fin n))) : Prop :=
  ∀ k : ℕ, occupant p (x+(k : ℤ)) = (bs[k]?).getD none

theorem cells_of_realizes (p : Fin n → ℤ) (x : ℤ) (bs : List (Option (Fin n)))
    (h : Realizes p x bs) : cells p x bs.length = bs := by
  apply List.ext_getElem
  · exact cells_length p x bs.length
  · intro k hk1 hk2
    rw [cells_get p x bs.length k (by simpa using hk1)]
    have hh := h k
    rw [List.getElem?_eq_getElem hk2] at hh
    exact hh

theorem before_end_of_realizes (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (bs : List (Option (Fin n))) (h : Realizes p x bs) :
    ∀ j, p j < x+(bs.length : ℤ) := by
  intro j
  by_contra hn
  let k := (p j-x).toNat
  have hx : x+(k : ℤ) = p j := by dsimp [k]; omega
  have hk : bs.length ≤ k := by dsimp [k]; omega
  have hh := h k
  have hi : occupant p (p j) = some j := (occupant_spec p hp (p j) j).mpr rfl
  rw [hx, hi, List.getElem?_eq_none hk] at hh
  cases hh

theorem realizes_of_cells (q : Fin n → ℤ) (hq : Function.Injective q) (x : ℤ)
    (N : ℕ) (out : List (Option (Fin n))) (hlen : out.length = N)
    (hword : cells q x N = out) (hBound : ∀ j, q j < x+(N : ℤ)) : Realizes q x out := by
  intro k
  by_cases hk : k < N
  · have hko : k < out.length := by omega
    rw [List.getElem?_eq_getElem hko]
    have hh : out[k]'hko = occupant q (x+(k : ℤ)) := by
      have he := congrArg (fun L : List (Option (Fin n)) => L[k]?) hword
      rw [List.getElem?_eq_getElem (by rw [cells_length]; exact hk),
        List.getElem?_eq_getElem hko] at he
      exact (Option.some.inj he).symm.trans (cells_get q x N k hk)
    exact hh.symm
  · have hko : out.length ≤ k := by omega
    rw [List.getElem?_eq_none hko]
    change occupant q (x+(k : ℤ)) = none
    apply occupant_vacuum_lt q hq
    intro j
    have := hBound j
    omega

theorem complete_realizes (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (x : ℤ) (bs : List (Option (Fin n))) (h : Realizes p x bs) :
    Realizes q x (complete (held p q x) bs) := by
  let C := held p q x
  let C' := physicalRemaining C bs
  let N := bs.length+C'.card
  have hInput := cells_of_realizes p x bs h
  have hBefore := before_end_of_realizes p hp x bs h
  have hExtInput : cells p x N = bs ++ List.replicate C'.card none := by
    rw [cells_append, hInput, cells_vacuum_lt p hp (x+(bs.length : ℤ)) C'.card hBefore]
  have hScan := greedy_scan p q hp hq x N
  rw [hExtInput] at hScan
  have hOutput : cells q x N = complete C bs := by
    have hc := complete_scan C bs
    exact hScan.1.symm.trans hc.symm
  have hRemaining : physicalRemaining C (bs ++ List.replicate C'.card none) = ∅ := by
    rw [physicalRemaining_append]
    exact flush_remaining C'
  have hEmpty : held p q (x+(N : ℤ)) = ∅ := by
    rw [← hScan.2]
    exact hRemaining
  have hQ : ∀ j, q j < x+(N : ℤ) := by
    intro j
    by_contra hn
    have hP : p j < x+(N : ℤ) := by have := hBefore j; dsimp [N]; omega
    have hm : j ∈ held p q (x+(N : ℤ)) := (mem_held _ _ _ _).mpr ⟨hP, by omega⟩
    simpa [hEmpty] using hm
  have hLength : (complete C bs).length = N := by
    unfold complete
    rw [List.length_append, List.length_map]
    change (physicalTrace C bs).length + (flushRow C').length = N
    rw [physicalTrace_length, flush_length]
  exact realizes_of_cells q hq.1 x N (complete C bs) hLength hOutput hQ

theorem iterate_envelope (p : Fin n → ℤ) (hp : Function.Injective p)
    (x : ℤ) (hInitial : ∀ j, p j < x) (t : ℕ) :
    ∃ xs : List (Chunk (Fin n)), Regular xs ∧ Bound t 0 xs ∧
      Realizes (BBSPrefix1533.move^[t] p) x (word xs) := by
  induction t with
  | zero =>
    refine ⟨[], trivial, trivial, ?_⟩
    intro k
    have hh : ∀ j, p j < x+(k : ℤ) := by intro j; have := hInitial j; omega
    simpa [word] using occupant_vacuum_lt p hp (x+(k : ℤ)) hh
  | succ t ih =>
    obtain ⟨xs, hR, hB, hw⟩ := ih
    let p' := BBSPrefix1533.move^[t] p
    let q := BBSPrefix1533.move p'
    let C := held p' q x
    have hp' : Function.Injective p' := iterate_injective p hp t
    have hq : Greedy p' q := move_greedy p' hp'
    obtain ⟨ys, hRy, hBy, hwy⟩ := pass_envelope t C xs hR hB
    refine ⟨ys, hRy, hBy, ?_⟩
    rw [Function.iterate_succ_apply', hwy]
    exact complete_realizes p' q hp' hq x (word xs) hw

end BBSCanonicalScan1642

namespace BBSGeneric1640.RegularConstruction1700
open BBSExtract1585 BBSPhysical1621 RunEnergy1646 CanonicalBlocks1652 Streams1659
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

theorem boundary_prepend (a : κ) (B : List κ) (xs : List (Chunk κ)) :
    boundary B xs ≤ boundary (a::B) xs := by
  classical
  cases xs with
  | nil => simp [boundary]
  | cons c xs =>
    rcases c with ⟨g,D⟩
    have hs : B.toFinset ⊆ (a::B).toFinset := by
      intro b hb
      simp only [List.mem_toFinset] at *
      exact List.mem_cons_of_mem a hb
    exact score_mono hs (block g D)

theorem regular_word_pos (xs : List (Chunk κ)) (h : Regular xs) (hne : xs ≠ []) :
    0 < (word xs).length := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons c xs =>
    rcases c with ⟨g,A⟩
    have hA : A ≠ [] := h.1
    have hL : 0 < A.length := by cases A with
      | nil => exact False.elim (hA rfl)
      | cons a A => simp
    simp only [word,block,List.length_append,List.length_replicate,List.length_map]
    omega

theorem regular_bound (r offset : ℕ) (xs : List (Chunk κ)) (h : Regular xs)
    (hSpan : offset+(word xs).length ≤ r) : Bound r offset xs := by
  induction xs generalizing offset with
  | nil => trivial
  | cons c xs ih =>
    rcases c with ⟨g,A⟩
    let E := offset+g+A.length
    have hh : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs := h
    have hs : E+(word xs).length ≤ r := by
      simpa [E,word,block,Nat.add_assoc] using hSpan
    have hm : r ≤ r*boundary A xs := by
      have h1 : 1 ≤ boundary A xs := hh.2.2.1
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left r h1
    refine ⟨le_trans (by omega) hm, ?_, ih E hh.2.2.2 hs⟩
    intro hxs
    have hp := regular_word_pos xs hh.2.2.2 hxs
    exact le_trans (by omega) hm

theorem pass_regular (C : Finset κ) (xs : List (Chunk κ)) (h : Regular xs) :
    ∃ ys : List (Chunk κ), Regular ys ∧ word ys = complete C (word xs) := by
  obtain ⟨ys,hR,hB,hw⟩ := pass_envelope (word xs).length C xs h
    (regular_bound _ 0 xs h (by omega))
  exact ⟨ys,hR,hw⟩

theorem regular_of_list (A : List κ) (hnd : A.Nodup) :
    ∃ xs : List (Chunk κ), Regular xs ∧ word xs = A.map some ∧ ∀ c ∈ xs, c.1 = 0 := by
  classical
  induction A with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons a A ih =>
    have hna : a ∉ A := (List.nodup_cons.mp hnd).1
    obtain ⟨xs,hR,hw,hZero⟩ := ih (List.nodup_cons.mp hnd).2
    cases xs with
    | nil =>
      have he : A = [] := by
        have hh := congrArg List.length hw
        simp only [word,List.length_nil,List.length_map] at hh
        simpa using hh.symm
      subst A
      refine ⟨[(0,[a])], ?_, rfl, ?_⟩
      · exact ⟨by simp,by simp,by simp [boundary],trivial⟩
      · intro c hc
        have he : c = (0,[a]) := by simpa using hc
        subst c
        rfl
    | cons c xs =>
      rcases c with ⟨g,B⟩
      have hg : g = 0 := hZero (g,B) (by simp)
      subst g
      have hB : B ≠ [] ∧ B.Pairwise (· < ·) ∧ 0 < boundary B xs ∧ Regular xs := hR
      cases B with
      | nil => exact False.elim (hB.1 rfl)
      | cons b B =>
        by_cases hab : a < b
        · have hSort : (a::b::B).Pairwise (· < ·) := by
            apply List.pairwise_cons.mpr
            refine ⟨?_,hB.2.1⟩
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hB.2.1).1 d hd)
          have hPos : 0 < boundary (a::b::B) xs :=
            lt_of_lt_of_le hB.2.2.1 (boundary_prepend a (b::B) xs)
          refine ⟨(0,a::b::B)::xs, ⟨by simp,hSort,hPos,hB.2.2.2⟩, ?_, ?_⟩
          · have hOld : (b::B).map some ++ word xs = A.map some := hw
            change (a::b::B).map some ++ word xs = some a :: A.map some
            rw [List.map_cons,List.cons_append,hOld]
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · rfl
            · exact hZero d (List.mem_cons_of_mem (0,b::B) hd)
        · have hbA : b ∈ A := by
            have hm : some b ∈ word ((0,b::B)::xs) := by
              change some b ∈ (b::B).map some ++ word xs
              simp
            rw [hw] at hm
            simpa using hm
          have hne : a ≠ b := by intro he; subst a; exact hna hbA
          have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) hne.symm
          have hPos : 0 < boundary [a] ((0,b::B)::xs) :=
            energy_pos_descent [a] b B a (by simp) hba
          refine ⟨(0,[a])::(0,b::B)::xs, ⟨by simp,by simp,hPos,hR⟩, ?_, ?_⟩
          · change some a :: word ((0,b::B)::xs) = some a :: A.map some
            rw [hw]
          · intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · rfl
            · exact hZero d hd

end BBSGeneric1640.RegularConstruction1700

namespace BBSWhole1705
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581 BBSCanonicalScan1642
open BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659
open BBSGeneric1640.RegularConstruction1700
variable {n : ℕ} [NeZero n]

def initial (w : Equiv.Perm (Fin n)) (b : Fin n) : ℤ := ((w.symm b).val : ℤ)

theorem initial_injective (w : Equiv.Perm (Fin n)) : Function.Injective (initial w) := by
  intro a b hab
  apply w.symm.injective
  apply Fin.ext
  change ((w.symm a).val : ℤ) = ((w.symm b).val : ℤ) at hab
  exact_mod_cast hab

theorem initial_nonnegative (w : Equiv.Perm (Fin n)) (b : Fin n) : 0 ≤ initial w b := by
  change (0 : ℤ) ≤ ((w.symm b).val : ℤ)
  exact_mod_cast Nat.zero_le (w.symm b).val

theorem initial_realizes (w : Equiv.Perm (Fin n)) :
    Realizes (initial w) 0 ((List.ofFn w).map some) := by
  intro k
  by_cases hk : k < n
  · have hL : k < ((List.ofFn w).map some).length := by simpa using hk
    rw [List.getElem?_eq_getElem hL]
    simp only [List.getElem_map,List.getElem_ofFn,Option.getD_some,zero_add]
    apply (occupant_spec _ (initial_injective w) _ _).mpr
    simp [initial]
  · have hL : ((List.ofFn w).map some).length ≤ k := by simpa using Nat.le_of_not_gt hk
    rw [List.getElem?_eq_none hL]
    change occupant (initial w) (0+(k : ℤ)) = none
    apply occupant_vacuum_lt _ (initial_injective w)
    intro j
    have hj := (w.symm j).isLt
    change ((w.symm j).val : ℤ) < 0+(k : ℤ)
    omega

theorem held_zero (p q : Fin n → ℤ) (hNonneg : ∀ j, 0 ≤ p j) : held p q 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hh := (mem_held p q 0 j).mp hj
  have hn := hNonneg j
  omega

theorem iterate_nonnegative (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNonneg : ∀ j, 0 ≤ p j) (t : ℕ) : ∀ j, 0 ≤ (move^[t] p) j := by
  intro j
  have hm := iterate_monotone p hp j (Nat.zero_le t)
  exact (hNonneg j).trans hm

theorem iterate_regular (w : Equiv.Perm (Fin n)) (t : ℕ) :
    ∃ xs : List (Chunk (Fin n)), Regular xs ∧ Realizes (move^[t] (initial w)) 0 (word xs) := by
  induction t with
  | zero =>
    obtain ⟨xs,hR,hw,_⟩ := regular_of_list (List.ofFn w) (List.nodup_ofFn_ofInjective w.injective)
    exact ⟨xs,hR,by simpa only [hw,Function.iterate_zero_apply] using initial_realizes w⟩
  | succ t ih =>
    obtain ⟨xs,hR,hw⟩ := ih
    let p := move^[t] (initial w)
    have hp : Function.Injective p := iterate_injective _ (initial_injective w) t
    have hNonneg : ∀ j, 0 ≤ p j := iterate_nonnegative _ (initial_injective w) (initial_nonnegative w) t
    have hRep := complete_realizes p (move p) hp (move_greedy p hp) 0 (word xs) hw
    rw [held_zero p (move p) hNonneg] at hRep
    obtain ⟨ys,hRy,hwy⟩ := pass_regular (∅ : Finset (Fin n)) xs hR
    refine ⟨ys,hRy,?_⟩
    rw [Function.iterate_succ_apply',hwy]
    exact hRep

end BBSWhole1705

namespace BBSGeneric1640.FullPass1702
open BBSExtract1585 BBSOutputCoupling1610 BBSPhysical1621 RunEnergy1646 CanonicalBlocks1652 Streams1659
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

theorem flush_of_list (A : List κ) (hA : A.Pairwise (· < ·)) : flushRow A.toFinset = A := by
  have hR := (row_shape A.toFinset [] (by simp) A.toFinset.card).2
  apply hR.eq_of_mem_iff hA
  intro a
  simpa only [List.mem_toFinset,flushRow] using Finset.ext_iff.mp (flush_values A.toFinset) a

theorem complete_nil (C : Finset κ) : complete C [] = (flushRow C).map some := by
  change ([] : List (Option κ)) ++ (flushRow C).map some = _
  exact List.nil_append _

theorem full_block (A B : List κ) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (g : ℕ) (hFull : energy A B g = A.length) :
    physicalTrace A.toFinset (block g B) = A.map (fun a : κ => (a : WithTop κ)) ++
      List.replicate (g+B.length-A.length) ⊤ ∧
      physicalRemaining A.toFinset (block g B) = B.toFinset := by
  classical
  have hBle : B.Pairwise (· ≤ ·) := hB.imp (fun {_ _} h => h.le)
  have hAnd : A.Nodup := hA.imp (fun {_ _} h => ne_of_lt h)
  have hScore : score (trace A.toFinset (block g B)) = A.length := hFull
  have hc := finiteTrace_count A.toFinset (block g B)
  change score (trace A.toFinset (block g B)) +
    (remaining A.toFinset (block g B)).card = A.toFinset.card at hc
  rw [hScore, List.toFinset_card_of_nodup hAnd] at hc
  have hEmpty : remaining A.toFinset (block g B) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hV := row_values A.toFinset B hBle g
  have hRsub : (row A.toFinset g B).toFinset ⊆ A.toFinset := by
    rw [← hV]
    exact values_subset_carrier _ _
  have hRlen : (row A.toFinset g B).length = A.length := by
    rw [← row_score A.toFinset B hBle g]
    exact hScore
  have hRsort := (row_shape A.toFinset B hBle g).2
  have hRnd : (row A.toFinset g B).Nodup := hRsort.imp (fun {_ _} h => ne_of_lt h)
  have hSet : (row A.toFinset g B).toFinset = A.toFinset := by
    apply Finset.eq_of_subset_of_card_le hRsub
    rw [List.toFinset_card_of_nodup hRnd, List.toFinset_card_of_nodup hAnd, hRlen]
  have hRow : row A.toFinset g B = A := hRsort.eq_of_mem_iff hA (by
    intro a
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hSet a)
  constructor
  · have hh := (row_shape A.toFinset B hBle g).1
    simpa only [gap,hRow] using hh
  · have hh := (physical_block A.toFinset (block g B) (monotone_block B hBle g)).2
    have hi : inputSet (block g B) = B.toFinset := inputSet_block B g
    simpa only [hEmpty,hi,Finset.empty_union] using hh

def Follows (A : List κ) : List (Chunk κ) → Prop
  | [] => True
  | (g,B) :: xs => A.length ≤ B.length ∧ energy A B g = A.length ∧ Follows B xs

def Compatible : List (Chunk κ) → Prop
  | [] => True
  | (_,A) :: xs => Follows A xs

def shiftTail (k : ℕ) : List (Chunk κ) → List (Chunk κ)
  | [] => []
  | (g,B) :: xs => (g+B.length-k,B) :: shiftTail B.length xs

def shifted : List (Chunk κ) → List (Chunk κ)
  | [] => []
  | (g,A) :: xs => (g+A.length,A) :: shiftTail A.length xs

theorem follows_boundary (A : List κ) (xs : List (Chunk κ)) (h : Follows A xs) :
    boundary A xs = A.length := by
  cases xs with
  | nil => rfl
  | cons c xs => rcases c with ⟨g,B⟩; exact h.2.1

theorem follows_shift (A : List κ) (xs : List (Chunk κ)) (h : Follows A xs) :
    Follows A (shiftTail A.length xs) := by
  induction xs generalizing A with
  | nil => trivial
  | cons c xs ih =>
    rcases c with ⟨g,B⟩
    have hh : A.length ≤ B.length ∧ energy A B g = A.length ∧ Follows B xs := h
    have hg : g ≤ g+B.length-A.length := by omega
    have hm := energy_gap_mono A B hg
    have hu := energy_le_length A B (g+B.length-A.length)
    refine ⟨hh.1, ?_, ih B hh.2.2⟩
    omega

theorem regular_shiftTail (A : List κ) (xs : List (Chunk κ)) (hR : Regular xs) (hF : Follows A xs) :
    Regular (shiftTail A.length xs) := by
  induction xs generalizing A with
  | nil => trivial
  | cons c xs ih =>
    rcases c with ⟨g,B⟩
    have hReg : B ≠ [] ∧ B.Pairwise (· < ·) ∧ 0 < boundary B xs ∧ Regular xs := hR
    have hFol : A.length ≤ B.length ∧ energy A B g = A.length ∧ Follows B xs := hF
    have hOld := follows_boundary B xs hFol.2.2
    have hNew := follows_boundary B (shiftTail B.length xs) (follows_shift B xs hFol.2.2)
    refine ⟨hReg.1,hReg.2.1,?_,ih B hReg.2.2.2 hFol.2.2⟩
    rw [hNew]
    have hPos := hReg.2.2.1
    rwa [hOld] at hPos

theorem shifted_invariants (xs : List (Chunk κ)) (hR : Regular xs) (hC : Compatible xs) :
    Regular (shifted xs) ∧ Compatible (shifted xs) := by
  cases xs with
  | nil => exact ⟨trivial,trivial⟩
  | cons c xs =>
    rcases c with ⟨g,A⟩
    have hReg : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs := hR
    have hf : Follows A xs := hC
    have hOld := follows_boundary A xs hf
    have hNew := follows_boundary A (shiftTail A.length xs) (follows_shift A xs hf)
    refine ⟨⟨hReg.1,hReg.2.1,?_,regular_shiftTail A xs hReg.2.2.2 hf⟩, follows_shift A xs hf⟩
    rw [hNew]
    have hPos := hReg.2.2.1
    rwa [hOld] at hPos

theorem loaded_word (A : List κ) (xs : List (Chunk κ)) (hA : A.Pairwise (· < ·))
    (hs : ∀ c ∈ xs, c.2.Pairwise (· < ·)) (hF : Follows A xs) :
    complete A.toFinset (word xs) = A.map some ++ word (shiftTail A.length xs) := by
  induction xs generalizing A with
  | nil => rw [word,complete_nil,flush_of_list A hA]; simp [shiftTail,word]
  | cons c xs ih =>
    rcases c with ⟨g,B⟩
    have hB : B.Pairwise (· < ·) := hs (g,B) (by simp)
    have ht : ∀ c ∈ xs, c.2.Pairwise (· < ·) := by intro c hc; exact hs c (by simp [hc])
    have hh : A.length ≤ B.length ∧ energy A B g = A.length ∧ Follows B xs := hF
    have hBlock := full_block A B hA hB g hh.2.1
    have hTrace : (show List (Option κ) from physicalTrace A.toFinset (block g B)) =
        A.map some ++ List.replicate (g+B.length-A.length) none := hBlock.1
    rw [word,complete_append,hTrace,hBlock.2,ih B hB ht hh.2.2]
    simp only [shiftTail,word,block,List.append_assoc]

theorem regular_strict_rows (xs : List (Chunk κ)) (hR : Regular xs) :
    ∀ c ∈ xs, c.2.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    rcases c with ⟨g,A⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hR.2.1
    · exact ih hR.2.2.2 d hd

theorem complete_empty_word (xs : List (Chunk κ)) (hR : Regular xs) (hC : Compatible xs) :
    complete (∅ : Finset κ) (word xs) = word (shifted xs) := by
  cases xs with
  | nil =>
    have he : flushRow (∅ : Finset κ) = [] := by simpa using flush_of_list ([] : List κ) (by simp)
    rw [word,complete_nil,he]
    rfl
  | cons c xs =>
    rcases c with ⟨g,A⟩
    have hReg : A ≠ [] ∧ A.Pairwise (· < ·) ∧ 0 < boundary A xs ∧ Regular xs := hR
    have hZero : energy ([] : List κ) A g = 0 := by have hh := energy_le_length ([] : List κ) A g; simpa using hh
    have hBlock := full_block [] A (by simp) hReg.2.1 g hZero
    have hTrace : (show List (Option κ) from physicalTrace ∅ (block g A)) =
        List.replicate (g+A.length) none := by
      have hh : (show List (Option κ) from physicalTrace ∅ (block g A)) =
          ([] : List (Option κ)) ++ List.replicate (g+A.length-0) none := hBlock.1
      simpa only [List.nil_append,Nat.sub_zero] using hh
    have hCarrier : physicalRemaining (∅ : Finset κ) (block g A) = A.toFinset := by simpa using hBlock.2
    have hRows : ∀ c ∈ xs, c.2.Pairwise (· < ·) := regular_strict_rows xs hReg.2.2.2
    rw [word,complete_append,hTrace,hCarrier,loaded_word A xs hReg.2.1 hRows hC]
    simp [shifted,word,block,List.append_assoc]

end BBSGeneric1640.FullPass1702

namespace BBSRows1708
open BBSCanonicalScan1642
open BBSGeneric1640.RunEnergy1646 BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

def Positions (p : Fin n → ℤ) (a : ℤ) (A : List (Fin n)) : Prop :=
  ∀ i : Fin A.length, p (A.get i) = a+(i.val : ℤ)

theorem strict_get {κ : Type*} [LinearOrder κ] (A : List κ) (hA : A.Pairwise (· < ·)) :
    StrictMono A.get := by
  intro i j hij
  exact hA.rel_get_of_lt hij

theorem realizes_tail (p : Fin n → ℤ) (x : ℤ) (bs cs : List (Option (Fin n)))
    (h : Realizes p x (bs++cs)) : Realizes p (x+(bs.length : ℤ)) cs := by
  intro k
  have hh := h (bs.length+k)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hh
  simpa only [Nat.cast_add,add_assoc] using hh

theorem realizes_row (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (g : ℕ) (A : List (Fin n)) (xs : List (Chunk (Fin n)))
    (h : Realizes p x (word ((g,A)::xs))) : Positions p (x+(g : ℤ)) A := by
  intro i
  have hh := h (g+i.val)
  change occupant p (x+((g+i.val : ℕ) : ℤ)) =
    (((List.replicate g none ++ A.map some) ++ word xs)[g+i.val]?).getD none at hh
  rw [List.getElem?_append_left (by simp),
    List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by simpa using i.isLt)] at hh
  simp only [List.getElem_map,Option.getD_some,Nat.cast_add] at hh
  have hx : x+((g : ℤ)+(i.val : ℤ)) = x+(g : ℤ)+(i.val : ℤ) := by omega
  rw [hx] at hh
  exact (occupant_spec p hp _ (A.get i)).mp hh

theorem realizes_cons_tail (p : Fin n → ℤ) (x : ℤ) (g : ℕ) (A : List (Fin n))
    (xs : List (Chunk (Fin n))) (h : Realizes p x (word ((g,A)::xs))) :
    Realizes p (x+(g : ℤ)+(A.length : ℤ)) (word xs) := by
  have hh := realizes_tail p x (block g A) (word xs) h
  simpa only [block,List.length_append,List.length_replicate,List.length_map,Nat.cast_add,← add_assoc] using hh

inductive At : ℤ → List (Chunk (Fin n)) → ℤ → List (Fin n) → Prop
  | here (x : ℤ) (g : ℕ) (A : List (Fin n)) (xs : List (Chunk (Fin n))) :
      At x ((g,A)::xs) (x+(g : ℤ)) A
  | there (x : ℤ) (g : ℕ) (B : List (Fin n)) (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
      (h : At (x+(g : ℤ)+(B.length : ℤ)) xs a A) : At x ((g,B)::xs) a A

theorem at_positions (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hR : Realizes p x (word xs)) (hAt : At x xs a A) : Positions p a A := by
  induction hAt with
  | here x g A xs => exact realizes_row p hp x g A xs hR
  | there x g B xs a A hAt ih => exact ih (realizes_cons_tail p x g B xs hR)

theorem at_regular (x : ℤ) (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hR : Regular xs) (hAt : At x xs a A) : A ≠ [] ∧ A.Pairwise (· < ·) := by
  induction hAt with
  | here x g A xs => exact ⟨hR.1,hR.2.1⟩
  | there x g B xs a A hAt ih => exact ih hR.2.2.2

theorem at_origin_le (x : ℤ) (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hAt : At x xs a A) : x ≤ a := by
  induction hAt with
  | here x g A xs => omega
  | there x g B xs a A hAt ih => omega

theorem boundary_descent {κ : Type*} [LinearOrder κ] [Inhabited κ]
    (A B : List κ) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (ha : 0 < A.length) (hb : 0 < B.length) (hE : 0 < energy A B 0) :
    B.get ⟨0,hb⟩ < A.get ⟨A.length-1,by omega⟩ := by
  by_contra hn
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
    intro a haMem b hbMem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp haMem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hbMem
    exact le_trans ((strict_get A hA).monotone (by change i.val ≤ A.length-1; omega))
      (le_trans (le_of_not_gt hn) ((strict_get B hB).monotone (by change 0 ≤ j.val; omega)))
  have hz := energy_zero_ordered A B hAB
  omega

end BBSRows1708

namespace BBSRows1708
open BBSCanonicalScan1642
open BBSGeneric1640.RunEnergy1646 BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

theorem realizes_gap (p : Fin n → ℤ) (x : ℤ) (g : ℕ) (A : List (Fin n))
    (xs : List (Chunk (Fin n))) (h : Realizes p x (word ((g,A)::xs)))
    (k : ℕ) (hk : k < g) : occupant p (x+(k : ℤ)) = none := by
  have hh := h k
  change occupant p (x+(k : ℤ)) =
    (((List.replicate g none ++ A.map some) ++ word xs)[k]?).getD none at hh
  rw [List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simpa using hk),List.getElem?_eq_getElem (by simpa using hk)] at hh
  simpa only [List.getElem_replicate,Option.getD_some] using hh

theorem mem_word (x : ℤ) (xs : List (Chunk (Fin n))) (b : Fin n)
    (hb : some b ∈ word xs) : ∃ a A, At x xs a A ∧ b ∈ A := by
  induction xs generalizing x with
  | nil => simp [word] at hb
  | cons c xs ih =>
    rcases c with ⟨g,A⟩
    rcases List.mem_append.mp hb with hb | hb
    · have hA : b ∈ A := by simpa [block] using hb
      exact ⟨x+(g : ℤ),A,At.here x g A xs,hA⟩
    · obtain ⟨a,B,hAt,hB⟩ := ih (x+(g : ℤ)+(A.length : ℤ)) hb
      exact ⟨a,B,At.there x g A xs a B hAt,hB⟩

theorem locate (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (xs : List (Chunk (Fin n))) (h : Realizes p x (word xs)) (b : Fin n) (hbx : x ≤ p b) :
    ∃ a A, At x xs a A ∧ ∃ i : Fin A.length, A.get i = b := by
  let k := (p b-x).toNat
  have hx : x+(k : ℤ) = p b := by dsimp [k]; omega
  have hh := h k
  rw [hx,(occupant_spec p hp _ b).mpr rfl] at hh
  have hk : k < (word xs).length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hh
    cases hh
  rw [List.getElem?_eq_getElem hk] at hh
  have he : (word xs)[k]'hk = some b := hh.symm
  have hm : some b ∈ word xs := by rw [← he]; exact List.getElem_mem hk
  obtain ⟨a,A,hAt,hA⟩ := mem_word x xs b hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hA
  exact ⟨a,A,hAt,i,hi⟩

theorem at_separated (x : ℤ) (xs : List (Chunk (Fin n))) (a b : ℤ)
    (A B : List (Fin n)) (hA : At x xs a A) (hB : At x xs b B) :
    (a = b ∧ A = B) ∨ a+(A.length : ℤ) ≤ b ∨ b+(B.length : ℤ) ≤ a := by
  induction hA generalizing b B with
  | here x g A xs =>
    cases hB with
    | here => exact Or.inl ⟨rfl,rfl⟩
    | there x g A xs b B hB =>
      exact Or.inr (Or.inl (at_origin_le _ _ _ _ hB))
  | there x g C xs a A hA ih =>
    cases hB with
    | here => exact Or.inr (Or.inr (at_origin_le _ _ _ _ hA))
    | there x g C xs b B hB => exact ih b B hB

def NoOut (p : Fin n → ℤ) (a : ℤ) (A : List (Fin n)) : Prop :=
  ∀ i : Fin A.length, i.val+1 = A.length → ∀ b : Fin n,
    ¬ (A.get i < b ∧ p b = a+(A.length : ℤ))

theorem head_no_out (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (g : ℕ) (A : List (Fin n)) (xs : List (Chunk (Fin n)))
    (hR : Regular ((g,A)::xs)) (h : Realizes p x (word ((g,A)::xs))) :
    NoOut p (x+(g : ℤ)) A := by
  intro i hi b hb
  let e := x+(g : ℤ)+(A.length : ℤ)
  have hTail : Realizes p e (word xs) := realizes_cons_tail p x g A xs h
  have hPos : p b = e := hb.2
  have hOcc : occupant p e = some b := (occupant_spec p hp e b).mpr hPos
  cases xs with
  | nil =>
    have hh := hTail 0
    simpa [word,hOcc] using hh
  | cons c xs =>
    rcases c with ⟨v,B⟩
    have hB : B ≠ [] ∧ B.Pairwise (· < ·) ∧ 0 < boundary B xs ∧ Regular xs := hR.2.2.2
    by_cases hv : v = 0
    · subst v
      have hBL : 0 < B.length := List.length_pos_iff.mpr hB.1
      have hpB := realizes_row p hp e 0 B xs hTail ⟨0,hBL⟩
      simp only [Fin.val_mk,Nat.cast_zero,add_zero] at hpB
      have hbe : b = B.get ⟨0,hBL⟩ := hp (hPos.trans hpB.symm)
      have hE : 0 < energy A B 0 := hR.2.2.1
      have hd := boundary_descent A B hR.2.1 hB.2.1 (by omega) hBL hE
      have hiEq : i = ⟨A.length-1,by omega⟩ := Fin.ext (by change i.val = A.length-1; omega)
      have hlt : A.get ⟨A.length-1,by omega⟩ < B.get ⟨0,hBL⟩ := by
        calc
          A.get ⟨A.length-1,by omega⟩ = A.get i := congrArg A.get hiEq.symm
          _ < b := hb.1
          _ = B.get ⟨0,hBL⟩ := hbe
      exact (not_lt_of_ge hd.le) hlt
    · have hh := realizes_gap p e v B xs hTail 0 (by omega)
      simpa [hOcc] using hh

theorem at_no_out (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hR : Regular xs) (h : Realizes p x (word xs)) (hAt : At x xs a A) : NoOut p a A := by
  induction hAt with
  | here x g A xs => exact head_no_out p hp x g A xs hR h
  | there x g C xs a A hAt ih => exact ih hR.2.2.2 (realizes_cons_tail p x g C xs h)

def NoIn (p : Fin n → ℤ) (a : ℤ) (A : List (Fin n)) : Prop :=
  ∀ ha : 0 < A.length, ∀ c : Fin n, ¬ (c < A.get ⟨0,ha⟩ ∧ p c+1 = a)

theorem at_no_in (p : Fin n → ℤ) (hp : Function.Injective p)
    (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hR : Regular xs) (h : Realizes p 0 (word xs)) (hNonneg : ∀ b, 0 ≤ p b)
    (hAt : At 0 xs a A) : NoIn p a A := by
  intro ha c hc
  obtain ⟨b,B,hBt,j,hj⟩ := locate p hp 0 xs h c (hNonneg c)
  have hPos := at_positions p hp 0 xs b B h hBt j
  rw [hj] at hPos
  by_cases hjLast : j.val+1 = B.length
  · have hOut := at_no_out p hp 0 xs b B hR h hBt j hjLast (A.get ⟨0,ha⟩)
    apply hOut
    refine ⟨by simpa only [hj] using hc.1,?_⟩
    have hAPos := at_positions p hp 0 xs a A h hAt ⟨0,ha⟩
    simp only [Fin.val_mk,Nat.cast_zero,add_zero] at hAPos
    rw [hAPos]
    omega
  · have hSep := at_separated 0 xs a b A B hAt hBt
    rcases hSep with ⟨he,_⟩ | he | he
    · omega
    · have hlen : (0 : ℤ) < A.length := by omega
      omega
    · omega

end BBSRows1708

namespace BBSRows1708
open BBSCanonicalScan1642
open BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

theorem match_row (p : Fin n → ℤ) (hp : Function.Injective p) (a b : ℤ)
    (A B : List (Fin n)) (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (ha : 0 < A.length) (hPosA : Positions p a A) (hPosB : Positions p b B)
    (hIn : NoIn p a A) (hOutA : NoOut p a A) (hOutB : NoOut p b B)
    (j : Fin B.length) (hj : B.get j = A.get ⟨0,ha⟩) : a = b ∧ A = B := by
  have hFirstA := hPosA ⟨0,ha⟩
  have hFirstB := hPosB j
  rw [hj] at hFirstB
  simp only [Fin.val_mk,Nat.cast_zero,add_zero] at hFirstA
  have hj0 : j.val = 0 := by
    by_contra hn
    let i : Fin B.length := ⟨j.val-1,by omega⟩
    have hlt : B.get i < A.get ⟨0,ha⟩ := by
      rw [← hj]
      exact strict_get B hB (by change j.val-1 < j.val; omega)
    have hPi := hPosB i
    have he : p (B.get i)+1 = a := by
      change p (B.get i) = b+((j.val-1 : ℕ) : ℤ) at hPi
      omega
    exact hIn ha (B.get i) ⟨hlt,he⟩
  have hab : a = b := by omega
  subst b
  have hLen : A.length = B.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · let i : Fin A.length := ⟨A.length-1,by omega⟩
      let u : Fin B.length := ⟨A.length-1,by omega⟩
      let v : Fin B.length := ⟨A.length,by omega⟩
      have he : A.get i = B.get u := hp (by rw [hPosA,hPosB])
      have hPair : A.get i < B.get v := by rw [he]; exact strict_get B hB (by change A.length-1 < A.length; omega)
      apply hOutA i (by dsimp [i]; omega) (B.get v)
      exact ⟨hPair,by rw [hPosB]⟩
    · have hb : 0 < B.length := by have := j.isLt; omega
      let i : Fin B.length := ⟨B.length-1,by omega⟩
      let u : Fin A.length := ⟨B.length-1,by omega⟩
      let v : Fin A.length := ⟨B.length,by omega⟩
      have he : B.get i = A.get u := hp (by rw [hPosB,hPosA])
      have hPair : B.get i < A.get v := by rw [he]; exact strict_get A hA (by change B.length-1 < B.length; omega)
      apply hOutB i (by dsimp [i]; omega) (A.get v)
      exact ⟨hPair,by rw [hPosA]⟩
  refine ⟨rfl,?_⟩
  apply List.ext_getElem hLen
  intro k hkA hkB
  exact hp ((hPosA ⟨k,hkA⟩).trans (hPosB ⟨k,hkB⟩).symm)

theorem at_upper (p : Fin n → ℤ) (hp : Function.Injective p) (x : ℤ)
    (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n)) (r offset : ℕ)
    (hR : Realizes p x (word xs)) (hB : Bound r offset xs) (hAt : At x xs a A) :
    a+(A.length : ℤ) ≤ x-(offset : ℤ)+(r : ℤ)*(A.length : ℤ) ∧
    ((∃ c, a+(A.length : ℤ) ≤ p c) →
      a+(A.length : ℤ)+1 ≤ x-(offset : ℤ)+(r : ℤ)*(A.length : ℤ)) := by
  induction hAt generalizing offset with
  | here x g A xs =>
    have hh := Bound_first_length r offset g A xs hB
    have h1 : (offset : ℤ)+(g : ℤ)+(A.length : ℤ) ≤ (r : ℤ)*(A.length : ℤ) := by exact_mod_cast hh.1
    refine ⟨by omega,?_⟩
    intro hc
    have hne : xs ≠ [] := by
      intro he
      subst xs
      obtain ⟨c,hc⟩ := hc
      have hBefore := before_end_of_realizes p hp x (word [(g,A)]) hR c
      simp only [word,BBSGeneric1640.CanonicalBlocks1652.block,List.append_nil,
        List.length_append,List.length_replicate,List.length_map,Nat.cast_add] at hBefore
      omega
    have h2 : (offset : ℤ)+(g : ℤ)+(A.length : ℤ)+1 ≤ (r : ℤ)*(A.length : ℤ) := by exact_mod_cast hh.2 hne
    omega
  | there x g C xs a A hAt ih =>
    have hh := ih (offset+g+C.length) (realizes_cons_tail p x g C xs hR) hB.2.2
    simp only [Nat.cast_add] at hh
    constructor
    · have := hh.1; omega
    · intro hc; have := hh.2 hc; omega

end BBSRows1708

namespace BBSRows1708
open BBSCanonicalScan1642
open BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

theorem at_label_mem (x : ℤ) (xs : List (Chunk (Fin n))) (a : ℤ) (A : List (Fin n))
    (hAt : At x xs a A) : A ∈ xs.map Prod.snd := by
  induction hAt with
  | here x g A xs => simp
  | there x g B xs a A hAt ih => exact List.mem_cons_of_mem B ih

theorem label_mem_at (x : ℤ) (xs : List (Chunk (Fin n))) (A : List (Fin n))
    (hA : A ∈ xs.map Prod.snd) : ∃ a, At x xs a A := by
  induction xs generalizing x with
  | nil => simp at hA
  | cons c xs ih =>
    rcases c with ⟨g,B⟩
    rcases List.mem_cons.mp hA with rfl | hA
    · exact ⟨x+(g : ℤ),At.here x g A xs⟩
    · obtain ⟨a,hAt⟩ := ih (x+(g : ℤ)+(B.length : ℤ)) hA
      exact ⟨a,At.there x g B xs a A hAt⟩

def InRow (A : List (Fin n)) (a b : Fin n) : Prop :=
  ∃ i : ℕ, ∃ hi : i+1 < A.length,
    A.get ⟨i,by omega⟩ = a ∧ A.get ⟨i+1,hi⟩ = b

def LabelLinks (xs : List (Chunk (Fin n))) (a b : Fin n) : Prop :=
  ∃ A ∈ xs.map Prod.snd, InRow A a b

def Link (p : Fin n → ℤ) (a b : Fin n) : Prop := a < b ∧ p b = p a+1

theorem link_iff_labels (p : Fin n → ℤ) (hp : Function.Injective p)
    (xs : List (Chunk (Fin n))) (hR : Regular xs) (h : Realizes p 0 (word xs))
    (hNonneg : ∀ b, 0 ≤ p b) (a b : Fin n) : Link p a b ↔ LabelLinks xs a b := by
  constructor
  · intro hLink
    obtain ⟨x,A,hAt,i,hi⟩ := locate p hp 0 xs h a (hNonneg a)
    have hPos := at_positions p hp 0 xs x A h hAt
    have hiNext : i.val+1 < A.length := by
      by_contra hn
      have hiLast : i.val+1 = A.length := by omega
      have hOut := at_no_out p hp 0 xs x A hR h hAt i hiLast b
      apply hOut
      refine ⟨by simpa only [hi] using hLink.1,?_⟩
      have hpi := hPos i
      rw [hi] at hpi
      have hpb := hLink.2
      omega
    have hb : A.get ⟨i.val+1,hiNext⟩ = b := hp (by
      have hpi := hPos i
      have hpn := hPos ⟨i.val+1,hiNext⟩
      rw [hi] at hpi
      simp only [Fin.val_mk,Nat.cast_add,Nat.cast_one] at hpn
      have hpb := hLink.2
      omega)
    exact ⟨A,at_label_mem 0 xs x A hAt,i.val,hiNext,hi,hb⟩
  · rintro ⟨A,hAmem,i,hi,hia,hib⟩
    obtain ⟨x,hAt⟩ := label_mem_at 0 xs A hAmem
    have hSort := (at_regular 0 xs x A hR hAt).2
    have hPos := at_positions p hp 0 xs x A h hAt
    have hlt := strict_get A hSort (show (⟨i,by omega⟩ : Fin A.length) < ⟨i+1,hi⟩ from by change i < i+1; omega)
    rw [hia,hib] at hlt
    refine ⟨hlt,?_⟩
    have hpa := hPos ⟨i,by omega⟩
    have hpb := hPos ⟨i+1,hi⟩
    rw [hia] at hpa
    rw [hib] at hpb
    simp only [Fin.val_mk,Nat.cast_add,Nat.cast_one] at hpa hpb
    omega

end BBSRows1708

namespace BBSStable1721
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581 BBSCanonicalScan1642 BBSWhole1705 BBSRows1708
open BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659 BBSGeneric1640.FullPass1702
variable {n : ℕ} [NeZero n]

theorem shiftTail_labels (k : ℕ) (xs : List (Chunk (Fin n))) :
    (shiftTail k xs).map Prod.snd = xs.map Prod.snd := by
  induction xs generalizing k with
  | nil => rfl
  | cons c xs ih =>
    rcases c with ⟨g,A⟩
    simp only [shiftTail,List.map_cons,Prod.snd,ih]

theorem shifted_labels (xs : List (Chunk (Fin n))) :
    (shifted xs).map Prod.snd = xs.map Prod.snd := by
  cases xs with
  | nil => rfl
  | cons c xs =>
    rcases c with ⟨g,A⟩
    simp only [shifted,List.map_cons,Prod.snd,shiftTail_labels]

theorem iterated_compatible (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNonneg : ∀ b, 0 ≤ p b) (xs : List (Chunk (Fin n)))
    (hR : Regular xs) (hC : Compatible xs) (h : Realizes p 0 (word xs)) (s : ℕ) :
    ∃ ys : List (Chunk (Fin n)), Regular ys ∧ Compatible ys ∧
      ys.map Prod.snd = xs.map Prod.snd ∧ Realizes (move^[s] p) 0 (word ys) := by
  induction s with
  | zero => exact ⟨xs,hR,hC,rfl,by simpa only [Function.iterate_zero_apply] using h⟩
  | succ s ih =>
    obtain ⟨ys,hRy,hCy,hLabels,hRep⟩ := ih
    let q := move^[s] p
    have hq : Function.Injective q := iterate_injective p hp s
    have hNq : ∀ b, 0 ≤ q b := iterate_nonnegative p hp hNonneg s
    have hStep := complete_realizes q (move q) hq (move_greedy q hq) 0 (word ys) hRep
    rw [held_zero q (move q) hNq,complete_empty_word ys hRy hCy] at hStep
    have hInv := shifted_invariants ys hRy hCy
    refine ⟨shifted ys,hInv.1,hInv.2,(shifted_labels ys).trans hLabels,?_⟩
    rw [Function.iterate_succ_apply']
    exact hStep

theorem compatible_steady (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNonneg : ∀ b, 0 ≤ p b) (xs : List (Chunk (Fin n)))
    (hR : Regular xs) (hC : Compatible xs) (h : Realizes p 0 (word xs)) :
    ∀ (s : ℕ) (a b : Fin n), Link (move^[s] p) a b ↔ Link p a b := by
  intro s a b
  obtain ⟨ys,hRy,hCy,hLabels,hRep⟩ := iterated_compatible p hp hNonneg xs hR hC h s
  rw [link_iff_labels (move^[s] p) (iterate_injective p hp s) ys hRy hRep
      (iterate_nonnegative p hp hNonneg s),link_iff_labels p hp xs hR h hNonneg]
  unfold LabelLinks
  rw [hLabels]

end BBSStable1721

namespace BBSFront1695
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581 BBSCanonicalScan1642
open BBSGeneric1640.BBSPhysical1621 BBSGeneric1640.CanonicalBlocks1652
variable {n : ℕ} [NeZero n]

def Front (p : Fin n → ℤ) (a : ℤ) (R : List (Fin n)) : Prop :=
  R ≠ [] ∧ R.Pairwise (· < ·) ∧ (0 : Fin n) ∈ R ∧ Realizes p a (R.map some)

theorem row_positions (p : Fin n → ℤ) (hp : Function.Injective p)
    (a : ℤ) (R : List (Fin n)) (h : Realizes p a (R.map some)) (i : Fin R.length) :
    p (R.get i) = a+(i.val : ℤ) := by
  have hh := h i.val
  rw [List.getElem?_eq_getElem (by simpa using i.isLt), List.getElem_map] at hh
  exact (occupant_spec p hp _ _).mp hh

theorem row_strictMono (R : List (Fin n)) (hR : R.Pairwise (· < ·)) : StrictMono R.get :=
  fun i j hij => List.pairwise_iff_get.mp hR i j hij

theorem front_of_all_before (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (x : ℤ) (hBefore : ∀ j, p j < x) (hZero : (0 : Fin n) ∈ held p q x) :
    Front q x (flushRow (held p q x)) := by
  let C := held p q x
  have hVac : Realizes p x [] := by
    intro k
    have hh : ∀ j, p j < x+(k : ℤ) := by intro j; have := hBefore j; omega
    simpa using occupant_vacuum_lt p hp (x+(k : ℤ)) hh
  have hNew := complete_realizes p q hp hq x [] hVac
  have hRep : Realizes q x ((flushRow C).map some) := by
    have he : complete C [] = (flushRow C).map some := by
      change ([] : List (Option (Fin n))) ++ (flushRow C).map some = _
      exact List.nil_append _
    change Realizes q x (complete C []) at hNew
    rwa [he] at hNew
  have hZ : (0 : Fin n) ∈ flushRow C := List.mem_toFinset.mp (by rw [flush_values]; exact hZero)
  have hne : flushRow C ≠ [] := by intro he; simp [he] at hZ
  exact ⟨hne, (row_shape C [] (by simp) C.card).2, hZ, hRep⟩

theorem front_held_subset (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (a : ℤ) (R : List (Fin n)) (hR : Front p a R) :
    R.toFinset ⊆ held p q (a+(R.length : ℤ)) := by
  classical
  have hPos := row_positions p hp a R hR.2.2.2
  have hMono := row_strictMono R hR.2.1
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hb)
  have hiOld : p (R.get i) < a+(R.length : ℤ) := by rw [hPos]; have := i.isLt; omega
  have hiNew : a+(R.length : ℤ) ≤ q (R.get i) := by
    by_contra hn
    have hAdv := (hq.2.1 (R.get i)).1
    rw [hPos] at hAdv
    let j : Fin R.length := ⟨(q (R.get i)-a).toNat,by omega⟩
    have hij : i < j := by change i.val < (q (R.get i)-a).toNat; omega
    have hLab : R.get i < R.get j := hMono hij
    have hBlock := (hq.2.1 (R.get i)).2 (R.get j) hLab.le
    have he : p (R.get j) = q (R.get i) := by
      rw [hPos]
      change a+((q (R.get i)-a).toNat : ℤ) = q (R.get i)
      omega
    exact hBlock he
  exact (mem_held p q _ _).mpr ⟨hiOld,hiNew⟩

theorem front_step (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q)
    (a : ℤ) (R : List (Fin n)) (hR : Front p a R) :
    Front q (a+(R.length : ℤ)) (flushRow (held p q (a+(R.length : ℤ)))) ∧
      R.length ≤ (flushRow (held p q (a+(R.length : ℤ)))).length := by
  let x := a+(R.length : ℤ)
  let C := held p q x
  have hSub : R.toFinset ⊆ C := front_held_subset p q hp hq a R hR
  have hZ : (0 : Fin n) ∈ C := hSub (List.mem_toFinset.mpr hR.2.2.1)
  have hBefore : ∀ j, p j < x := by
    have hh := before_end_of_realizes p hp a (R.map some) hR.2.2.2
    simpa [x] using hh
  have hnd : R.Nodup := hR.2.1.imp (fun {_ _} h => ne_of_lt h)
  have hCard : R.length ≤ C.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hSub
  refine ⟨front_of_all_before p q hp hq x hBefore hZ, ?_⟩
  rwa [flush_length]

theorem no_pairs_translate (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNo : ∀ i j, i < j → p j ≠ p i+1) (s : ℕ) (i : Fin n) :
    (move^[s] p) i = p i+(s : ℤ) := by
  apply prefix_free_forever p (p i+1) hp _ i (by omega) s
  intro a b hab hpair
  exact False.elim (hNo a b hab hpair)

theorem no_pairs_stable (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNo : ∀ i j, i < j → p j ≠ p i+1) :
    ∀ s : ℕ, ∀ a b : Fin n,
      (a < b ∧ (move^[s] p) b = (move^[s] p) a+1) ↔ (a < b ∧ p b = p a+1) := by
  intro s a b
  rw [no_pairs_translate p hp hNo s a, no_pairs_translate p hp hNo s b]
  constructor <;> rintro ⟨hab,he⟩ <;> exact ⟨hab,by omega⟩

theorem held_card_step (p q : Fin n → ℤ) (hq : Greedy p q)
    (x : ℤ) (b : Fin n) (hb : p b = x) :
    (held p q x).card ≤ (held p q (x+1)).card := by
  classical
  let f (i : Fin n) := if q i = x then b else i
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hh := (mem_held p q x i).mp hi
    by_cases hqi : q i = x
    · simp only [f,if_pos hqi]
      apply (mem_held _ _ _ _).mpr
      have hAdv := (hq.2.1 b).1
      exact ⟨by omega,by omega⟩
    · simp only [f,if_neg hqi]
      exact (mem_held _ _ _ _).mpr ⟨by omega,by omega⟩
  · intro i hi j hj he
    have hmi := (mem_held p q x i).mp hi
    have hmj := (mem_held p q x j).mp hj
    by_cases hqi : q i = x <;> by_cases hqj : q j = x
    · exact hq.1 (hqi.trans hqj.symm)
    · simp only [f,if_pos hqi,if_neg hqj] at he
      subst j
      omega
    · simp only [f,if_neg hqi,if_pos hqj] at he
      subst i
      omega
    · simpa only [f,if_neg hqi,if_neg hqj] using he

theorem held_card_filled (p q : Fin n → ℤ) (hq : Greedy p q) (N : ℕ)
    (hFill : ∀ z : ℕ, z < N → ∃ b, p b = (z : ℤ)) (i j : ℕ) (hij : i ≤ j) (hjN : j ≤ N) :
    (held p q (i : ℤ)).card ≤ (held p q (j : ℤ)).card := by
  have h : ∀ d : ℕ, i+d ≤ N →
      (held p q (i : ℤ)).card ≤ (held p q ((i+d : ℕ) : ℤ)).card := by
    intro d
    induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd
      obtain ⟨b,hb⟩ := hFill (i+d) (by omega)
      have hs := held_card_step p q hq ((i+d : ℕ) : ℤ) b hb
      have hi := ih (by omega)
      exact hi.trans (by simpa [Nat.cast_add,Nat.cast_one,add_assoc] using hs)
  have he : i+(j-i) = j := by omega
  simpa only [he] using h (j-i) (by omega)

theorem initial_front (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q) (N : ℕ)
    (hBefore : ∀ j, 0 ≤ p j ∧ p j < (N : ℤ))
    (hFill : ∀ z : ℕ, z < N → ∃ b, p b = (z : ℤ)) :
    Front q (N : ℤ) (flushRow (held p q (N : ℤ))) := by
  have hMin : (N : ℤ) ≤ q 0 := by
    by_contra hn
    have hAdv := (hq.2.1 0).1
    have hB := hBefore 0
    let k := (q 0).toNat
    have hk : k < N := by dsimp [k]; omega
    obtain ⟨b,hb⟩ := hFill k hk
    have he : p b = q 0 := by rw [hb]; dsimp [k]; omega
    have hBlock := (hq.2.1 0).2 b (by change 0 ≤ b.val; omega)
    exact hBlock he
  apply front_of_all_before p q hp hq (N : ℤ) (fun j => (hBefore j).2)
  exact (mem_held _ _ _ _).mpr ⟨(hBefore 0).2,hMin⟩

theorem initial_front_large (p q : Fin n → ℤ) (hp : Function.Injective p) (hq : Greedy p q) (N : ℕ)
    (hBefore : ∀ j, 0 ≤ p j ∧ p j < (N : ℤ))
    (hFill : ∀ z : ℕ, z < N → ∃ b, p b = (z : ℤ))
    (u v : Fin n) (huv : u < v) (hPair : p v = p u+1) :
    2 ≤ (flushRow (held p q (N : ℤ))).length := by
  have huAdv := (hq.2.1 u).1
  have hvAdv := (hq.2.1 v).1
  have hBlock := (hq.2.1 u).2 v huv.le
  have huMem : u ∈ held p q (p v+1) := (mem_held _ _ _ _).mpr ⟨by omega,by omega⟩
  have hvMem : v ∈ held p q (p v+1) := (mem_held _ _ _ _).mpr ⟨by omega,by omega⟩
  have hpair : ({u,v} : Finset (Fin n)) ⊆ held p q (p v+1) := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huMem
    · have he : b = v := by simpa using hb
      subst b
      exact hvMem
  have hc : 2 ≤ (held p q (p v+1)).card := by
    have hh := Finset.card_le_card hpair
    simpa [ne_of_lt huv] using hh
  let a := (p v+1).toNat
  have ha : (a : ℤ) = p v+1 := by have := hBefore v; dsimp [a]; omega
  have haN : a ≤ N := by have := hBefore v; dsimp [a]; omega
  have hm := held_card_filled p q hq N hFill a N haN le_rfl
  rw [ha] at hm
  rw [flush_length]
  exact hc.trans hm

end BBSFront1695

namespace BBSFront1695
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581
open BBSGeneric1640.CanonicalBlocks1652
variable {n : ℕ} [NeZero n]

theorem iterated_front_large (p : Fin n → ℤ) (hp : Function.Injective p) (N : ℕ)
    (hBefore : ∀ j, 0 ≤ p j ∧ p j < (N : ℤ))
    (hFill : ∀ z : ℕ, z < N → ∃ b, p b = (z : ℤ))
    (u v : Fin n) (huv : u < v) (hPair : p v = p u+1) (s : ℕ) :
    ∃ a : ℤ, ∃ R : List (Fin n), Front (move^[s+1] p) a R ∧ 2 ≤ R.length := by
  induction s with
  | zero =>
    refine ⟨(N : ℤ),flushRow (held p (move p) (N : ℤ)), ?_, ?_⟩
    · exact initial_front p (move p) hp (move_greedy p hp) N hBefore hFill
    · exact initial_front_large p (move p) hp (move_greedy p hp) N hBefore hFill u v huv hPair
  | succ s ih =>
    obtain ⟨a,R,hF,hSize⟩ := ih
    let p' := move^[s+1] p
    let q := move p'
    have hp' : Function.Injective p' := iterate_injective p hp (s+1)
    have hh := front_step p' q hp' (move_greedy p' hp') a R hF
    refine ⟨a+(R.length : ℤ),flushRow (held p' q (a+(R.length : ℤ))), ?_, hSize.trans hh.2⟩
    rw [Function.iterate_succ_apply']
    exact hh.1

end BBSFront1695

namespace BBSWeighted1551

noncomputable def holes {n : ℕ} (p : Fin n → ℤ) (a b : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ioo a b).filter (fun z => ∀ j, p j ≠ z)

@[simp] theorem mem_holes {n : ℕ} (p : Fin n → ℤ) (a b z : ℤ) :
    z ∈ holes p a b ↔ a < z ∧ z < b ∧ ∀ j, p j ≠ z := by
  classical
  simp [holes, and_assoc]

theorem holes_same {n : ℕ} (p : Fin n → ℤ) (a : ℤ) : holes p a a = ∅ := by
  ext z
  simp [mem_holes]
  omega

theorem occupied_not_hole {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (a b : ℤ) :
    p i ∉ holes p a b := by
  intro h
  exact (mem_holes p a b _).mp h |>.2.2 i rfl

theorem free_after_update {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d z : ℤ)
    (hz : ∀ j, p j ≠ z) (hd : d ≠ z) :
    ∀ j, Function.update p i d j ≠ z := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using hd
  · simpa [Function.update_of_ne hj] using hz j

theorem source_free_after {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d : ℤ)
    (hp : Function.Injective p) (hd : p i < d) :
    ∀ j, Function.update p i d j ≠ p i := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using ne_of_gt hd
  · simp only [Function.update_of_ne hj]
    intro he
    exact hj (hp he)

theorem holes_outside_le {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d a b : ℤ)
    (hd : d ∉ Finset.Ioo a b) :
    (holes p a b).card ≤ (holes (Function.update p i d) a b).card := by
  apply Finset.card_le_card
  intro z hz
  obtain ⟨haz, hzb, hf⟩ := (mem_holes p a b z).mp hz
  apply (mem_holes _ _ _ _).mpr
  refine ⟨haz, hzb, free_after_update p i d z hf ?_⟩
  intro he
  subst d
  exact hd (Finset.mem_Ioo.mpr ⟨haz, hzb⟩)

theorem holes_swap_le {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d a b : ℤ)
    (hp : Function.Injective p) (hx : a < p i) (hxd : p i < d) (hdb : d < b) :
    (holes p a b).card ≤ (holes (Function.update p i d) a b).card := by
  classical
  let f : ℤ → ℤ := fun z => if z = d then p i else z
  apply Finset.card_le_card_of_injOn f
  · intro z hz
    obtain ⟨haz, hzb, hf⟩ := (mem_holes p a b z).mp hz
    by_cases hzd : z = d
    · subst z
      simp only [f, if_pos rfl]
      exact (mem_holes _ _ _ _).mpr
        ⟨hx, lt_trans hxd hdb, source_free_after p i d hp hxd⟩
    · simp only [f, if_neg hzd]
      exact (mem_holes _ _ _ _).mpr
        ⟨haz, hzb, free_after_update p i d z hf (Ne.symm hzd)⟩
  · intro z hz w hw hzw
    have hzx : z ≠ p i := by
      intro he
      subst z
      exact occupied_not_hole p i a b hz
    have hwx : w ≠ p i := by
      intro he
      subst w
      exact occupied_not_hole p i a b hw
    dsimp only [f] at hzw
    split_ifs at hzw <;> omega

theorem holes_prepend_le {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d a b : ℤ)
    (hxa : p i < a) (had : a < d) (hdb : d < b)
    (hfull : ∀ z : ℤ, p i < z → z < d → ∃ j, p j = z) :
    (holes p (p i) b).card ≤ (holes (Function.update p i d) a b).card + 1 := by
  classical
  have hs : holes p (p i) b ⊆ insert d (holes (Function.update p i d) a b) := by
    intro z hz
    obtain ⟨hxz, hzb, hf⟩ := (mem_holes _ _ _ _).mp hz
    by_cases hzd : z = d
    · simp [hzd]
    · apply Finset.mem_insert_of_mem
      have hdz : d < z := by
        by_contra hh
        obtain ⟨j, hj⟩ := hfull z hxz (by omega)
        exact hf j hj
      exact (mem_holes _ _ _ _).mpr
        ⟨lt_trans had hdz, hzb,
          free_after_update p i d z hf (Ne.symm hzd)⟩
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

theorem holes_extra {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d a e : ℤ)
    (hp : Function.Injective p) (hax : a < p i) (hxd : p i < d) (hed : e < d) :
    (holes p a e).card + 1 ≤ (holes (Function.update p i d) a d).card := by
  classical
  have hs : insert (p i) (holes p a e) ⊆ holes (Function.update p i d) a d := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx | hz
    · subst z
      exact (mem_holes _ _ _ _).mpr
        ⟨hax, hxd, source_free_after p i d hp hxd⟩
    · obtain ⟨haz, hze, hf⟩ := (mem_holes _ _ _ _).mp hz
      exact (mem_holes _ _ _ _).mpr
        ⟨haz, lt_trans hze hed, free_after_update p i d z hf (by omega)⟩
  have h := Finset.card_le_card hs
  rwa [Finset.card_insert_of_notMem (occupied_not_hole p i a e)] at h

theorem holes_full_prefix {n : ℕ} (p : Fin n → ℤ) (i : Fin n) (d e : ℤ)
    (hed : e < d)
    (hfull : ∀ z : ℤ, p i < z → z < d → ∃ j, p j = z) :
    holes p (p i) e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hxz, hze, hf⟩ := (mem_holes _ _ _ _).mp hz
  obtain ⟨j, hj⟩ := hfull z hxz (lt_trans hze hed)
  exact hf j hj

theorem destination_fills {n : ℕ} (p : Fin n → ℤ) (i : Fin n) :
    ∀ z : ℤ, p i < z → z < BBSPrefix1533.destination p i → ∃ j, p j = z := by
  intro z hxz hzd
  by_contra hn
  have hf : ∀ j, p j ≠ z := by simpa only [not_exists] using hn
  have hb : BddBelow {y : ℤ | p i < y ∧ ∀ j, p j ≠ y} :=
    ⟨p i, fun _ hy => hy.1.le⟩
  have hle : BBSPrefix1533.destination p i ≤ z :=
    csInf_le hb ⟨hxz, hf⟩
  omega

end BBSWeighted1551


open scoped BigOperators

namespace BBSWeighted1551

def Chain {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, r a < r b ↔ p a < p b

def Safe {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ) (w : Fin n → ℤ) (c : ℤ) : Prop :=
  ∀ (S : Finset (Fin n)) (f l : Fin n), Chain p r S → f ∈ S → l ∈ S →
    (∀ j ∈ S, p f ≤ p j ∧ p j ≤ p l) →
    ∑ j ∈ S, w j ≤ p f + c * ((holes p (p f) (p l)).card : ℤ)

theorem chain_transfer {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ)
    (i : Fin n) (d : ℤ) (u : ℕ) (S : Finset (Fin n)) (hi : i ∉ S)
    (h : Chain (Function.update p i d) (Function.update r i u) S) : Chain p r S := by
  intro a ha b hb
  have hai : a ≠ i := by intro he; subst a; exact hi ha
  have hbi : b ≠ i := by intro he; subst b; exact hi hb
  simpa only [Function.update_of_ne hai, Function.update_of_ne hbi] using h a ha b hb

theorem chain_insert_min {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ)
    (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) (h : Chain p r S)
    (hr : ∀ j ∈ S, r i < r j) (hp : ∀ j ∈ S, p i < p j) :
    Chain p r (insert i S) := by
  intro a ha b hb
  by_cases hai : a = i
  · subst a
    by_cases hbi : b = i
    · subst b; simp
    · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbi
      exact iff_of_true (hr b hbS) (hp b hbS)
  · have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hai
    by_cases hbi : b = i
    · subst b
      exact iff_of_false (not_lt_of_ge (hr a haS).le) (not_lt_of_ge (hp a haS).le)
    · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbi
      exact h a haS b hbS

theorem safe_singleton {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ)
    (w : Fin n → ℤ) (c : ℤ) (hs : Safe p r w c) (i : Fin n) : w i ≤ p i := by
  classical
  have hch : Chain p r {i} := by
    intro a ha b hb
    have ha' : a = i := Finset.mem_singleton.mp ha
    have hb' : b = i := Finset.mem_singleton.mp hb
    subst a; subst b
    simp
  have h := hs {i} i i hch (by simp) (by simp) (by
    intro j hj
    have : j = i := Finset.mem_singleton.mp hj
    subst j
    exact ⟨le_rfl, le_rfl⟩)
  simpa [holes_same] using h

theorem safe_excluding {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ)
    (w : Fin n → ℤ) (c : ℤ) (i : Fin n) (d : ℤ) (u : ℕ)
    (hp : Function.Injective p) (hc : 0 ≤ c) (hwi : w i = c - 1)
    (hdi : p i < d) (hr : ∀ j, j ≠ i → r i < r j)
    (hfull : ∀ z : ℤ, p i < z → z < d → ∃ j, p j = z)
    (hs : Safe p r w c)
    (S : Finset (Fin n)) (f l : Fin n) (hi : i ∉ S)
    (hch : Chain (Function.update p i d) (Function.update r i u) S)
    (hf : f ∈ S) (hl : l ∈ S)
    (hb : ∀ j ∈ S, Function.update p i d f ≤ Function.update p i d j ∧
      Function.update p i d j ≤ Function.update p i d l) :
    ∑ j ∈ S, Function.update w i c j ≤ Function.update p i d f +
      c * ((holes (Function.update p i d) (Function.update p i d f)
        (Function.update p i d l)).card : ℤ) := by
  classical
  have hne (j : Fin n) (hj : j ∈ S) : j ≠ i := by
    intro he; subst j; exact hi hj
  have hpf : Function.update p i d f = p f := Function.update_of_ne (hne f hf) d p
  have hpl : Function.update p i d l = p l := Function.update_of_ne (hne l hl) d p
  have hsum : (∑ j ∈ S, Function.update w i c j) = ∑ j ∈ S, w j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (hne j hj) c w
  rw [hsum, hpf, hpl]
  have holdch : Chain p r S := chain_transfer p r i d u S hi hch
  have holdb : ∀ j ∈ S, p f ≤ p j ∧ p j ≤ p l := by
    intro j hj
    simpa only [hpf, hpl, Function.update_of_ne (hne j hj)] using hb j hj
  have hold := hs S f l holdch hf hl holdb
  by_cases hd : d ∈ Finset.Ioo (p f) (p l)
  · obtain ⟨hfd, hdl⟩ := Finset.mem_Ioo.mp hd
    by_cases hxf : p i < p f
    · have hchi : Chain p r (insert i S) := chain_insert_min p r i S hi holdch
        (fun j hj => hr j (hne j hj))
        (fun j hj => lt_of_lt_of_le hxf (holdb j hj).1)
      have hbi : ∀ j ∈ insert i S, p i ≤ p j ∧ p j ≤ p l := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨le_rfl, (lt_of_lt_of_le hxf (holdb l hl).1).le⟩
        · exact ⟨(lt_of_lt_of_le hxf (holdb j hj).1).le, (holdb j hj).2⟩
      have h := hs (insert i S) i l hchi (by simp) (by simp [hl]) hbi
      rw [Finset.sum_insert hi, hwi] at h
      have hh := holes_prepend_le p i d (p f) (p l) hxf hfd hdl hfull
      have hhc : ((holes p (p i) (p l)).card : ℤ) ≤
          ((holes (Function.update p i d) (p f) (p l)).card : ℤ) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Int.ofNat_le.mpr hh)
      have hm := mul_le_mul_of_nonneg_left hhc hc
      nlinarith
    · have hxf' : p f < p i := by
        have hneq : p f ≠ p i := fun he => (hne f hf) (hp he)
        omega
      have hh := holes_swap_le p i d (p f) (p l) hp hxf' hdi hdl
      have hhc := Int.ofNat_le.mpr hh
      have hm := mul_le_mul_of_nonneg_left hhc hc
      nlinarith
  · have hh := holes_outside_le p i d (p f) (p l) hd
    have hhc := Int.ofNat_le.mpr hh
    have hm := mul_le_mul_of_nonneg_left hhc hc
    nlinarith

end BBSWeighted1551


namespace BBSWeighted1551

theorem safe_rotated_jump {n : ℕ} (p : Fin n → ℤ) (r : Fin n → ℕ)
    (w : Fin n → ℤ) (c : ℤ) (i : Fin n) (u : ℕ)
    (hp : Function.Injective p) (hc : 0 ≤ c) (hwi : w i = c - 1)
    (hrmin : ∀ j, j ≠ i → r i < r j) (hrmax : ∀ j, j ≠ i → r j < u)
    (hs : Safe p r w c) :
    Safe (BBSPrefix1533.jump p i) (Function.update r i u) (Function.update w i c) c := by
  classical
  let d := BBSPrefix1533.destination p i
  have hdi : p i < d := (BBSPrefix1533.destination_spec p i).1
  have hfull : ∀ z : ℤ, p i < z → z < d → ∃ j, p j = z := destination_fills p i
  have hqinj : Function.Injective (Function.update p i d) := BBSPrefix1533.jump_injective p i hp
  intro S f l hch hf hl hb
  change Chain (Function.update p i d) (Function.update r i u) S at hch
  change (∀ j ∈ S, Function.update p i d f ≤ Function.update p i d j ∧
    Function.update p i d j ≤ Function.update p i d l) at hb
  change ∑ j ∈ S, Function.update w i c j ≤ Function.update p i d f +
    c * ((holes (Function.update p i d) (Function.update p i d f)
      (Function.update p i d l)).card : ℤ)
  by_cases hi : i ∈ S
  · have hli : l = i := by
      by_contra hne
      have hrl : Function.update r i u l < Function.update r i u i := by
        simpa only [Function.update_of_ne hne, Function.update_self] using hrmax l hne
      have hql := (hch l hl i hi).mp hrl
      have hqil := (hb i hi).2
      omega
    subst l
    by_cases hfi : f = i
    · subst f
      have hS : S = {i} := by
        ext j
        constructor
        · intro hj
          have he : Function.update p i d j = Function.update p i d i :=
            le_antisymm (hb j hj).2 (hb j hj).1
          exact Finset.mem_singleton.mpr (hqinj he)
        · intro hj
          have he : j = i := Finset.mem_singleton.mp hj
          simpa [he] using hi
      rw [hS]
      simp only [Finset.sum_singleton, Function.update_self, holes_same,
        Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      have h := safe_singleton p r w c hs i
      omega
    · let T := S.erase i
      have hfT : f ∈ T := Finset.mem_erase.mpr ⟨hfi, hf⟩
      have hnot : i ∉ T := Finset.notMem_erase _ _
      have hne (j : Fin n) (hj : j ∈ T) : j ≠ i := (Finset.mem_erase.mp hj).1
      obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image T p ⟨f, hfT⟩
      have hsub (j : Fin n) (hj : j ∈ T) : j ∈ S := Finset.mem_of_mem_erase hj
      have hqf : Function.update p i d f = p f := Function.update_of_ne hfi d p
      have hqg : Function.update p i d g = p g := Function.update_of_ne (hne g hg) d p
      have hgd : p g < d := by
        have hrr : Function.update r i u g < Function.update r i u i := by
          simpa only [Function.update_of_ne (hne g hg), Function.update_self] using
            hrmax g (hne g hg)
        have h := (hch g (hsub g hg) i hi).mp hrr
        simpa only [hqg, Function.update_self] using h
      have hnewT : Chain (Function.update p i d) (Function.update r i u) T := by
        intro a ha b hb'
        exact hch a (hsub a ha) b (hsub b hb')
      have hT : Chain p r T := chain_transfer p r i d u T hnot hnewT
      have hbounds : ∀ j ∈ T, p f ≤ p j ∧ p j ≤ p g := by
        intro j hj
        refine ⟨?_, hmax j hj⟩
        have h := (hb j (hsub j hj)).1
        simpa only [hqf, Function.update_of_ne (hne j hj)] using h
      have hsum : (∑ j ∈ S, Function.update w i c j) = c + ∑ j ∈ T, w j := by
        calc
          _ = ∑ j ∈ insert i T, Function.update w i c j := by
            dsimp only [T]
            rw [Finset.insert_erase hi]
          _ = c + ∑ j ∈ T, Function.update w i c j := by
            rw [Finset.sum_insert hnot, Function.update_self]
          _ = c + ∑ j ∈ T, w j := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            exact Function.update_of_ne (hne j hj) c w
      rw [hsum, hqf, Function.update_self]
      by_cases hxf : p i < p f
      · have hchI : Chain p r (insert i T) := chain_insert_min p r i T hnot hT
          (fun j hj => hrmin j (hne j hj))
          (fun j hj => lt_of_lt_of_le hxf (hbounds j hj).1)
        have hIbounds : ∀ j ∈ insert i T, p i ≤ p j ∧ p j ≤ p g := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact ⟨le_rfl, (lt_of_lt_of_le hxf (hbounds g hg).1).le⟩
          · exact ⟨(lt_of_lt_of_le hxf (hbounds j hj).1).le, (hbounds j hj).2⟩
        have h := hs (insert i T) i g hchI (by simp) (by simp [hg]) hIbounds
        rw [Finset.sum_insert hnot, hwi, holes_full_prefix p i d (p g) hgd hfull,
          Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at h
        have hnH : 0 ≤ c * ((holes (Function.update p i d) (p f) d).card : ℤ) :=
          mul_nonneg hc (Int.natCast_nonneg _)
        omega
      · have hxf' : p f < p i := by
          have hneq : p f ≠ p i := fun he => hfi (hp he)
          omega
        have h := hs T f g hT hfT hg hbounds
        have hh := holes_extra p i d (p f) (p g) hp hxf' hdi hgd
        have hhc : ((holes p (p f) (p g)).card : ℤ) + 1 ≤
            ((holes (Function.update p i d) (p f) d).card : ℤ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using (Int.ofNat_le.mpr hh)
        have hm := mul_le_mul_of_nonneg_left hhc hc
        nlinarith
  · exact safe_excluding p r w c i d u hp hc hwi hdi hrmin hfull hs S f l hi hch hf hl hb

end BBSWeighted1551


namespace BBSWeighted1551

def rankAt {n : ℕ} (k : ℕ) (j : Fin n) : ℕ :=
  if j.val < k then n + j.val else j.val

def weightAt {n : ℕ} (t : ℤ) (k : ℕ) (j : Fin n) : ℤ :=
  if j.val < k then t + 1 else t

theorem rankAt_update {n : ℕ} (k : ℕ) (hk : k < n) :
    (rankAt (k + 1) : Fin n → ℕ) = Function.update (rankAt k) ⟨k, hk⟩ (n + k) := by
  funext j
  by_cases hji : j = ⟨k, hk⟩
  · subst j
    simp [rankAt]
  · have hjk : j.val ≠ k := fun he => hji (Fin.ext he)
    by_cases hj : j.val < k
    · have hj' : j.val < k + 1 := by omega
      simp [rankAt, hj, hj', Function.update_of_ne hji]
    · have hj' : ¬j.val < k + 1 := by omega
      simp [rankAt, hj, hj', Function.update_of_ne hji]

theorem weightAt_update {n : ℕ} (t : ℤ) (k : ℕ) (hk : k < n) :
    (weightAt t (k + 1) : Fin n → ℤ) =
      Function.update (weightAt t k) ⟨k, hk⟩ (t + 1) := by
  funext j
  by_cases hji : j = ⟨k, hk⟩
  · subst j
    simp [weightAt]
  · have hjk : j.val ≠ k := fun he => hji (Fin.ext he)
    by_cases hj : j.val < k
    · have hj' : j.val < k + 1 := by omega
      simp [weightAt, hj, hj', Function.update_of_ne hji]
    · have hj' : ¬j.val < k + 1 := by omega
      simp [weightAt, hj, hj', Function.update_of_ne hji]

theorem rankAt_min {n : ℕ} (k : ℕ) (hk : k < n) (j : Fin n) (hj : j ≠ ⟨k, hk⟩) :
    rankAt k ⟨k, hk⟩ < rankAt k j := by
  have hjk : j.val ≠ k := fun he => hj (Fin.ext he)
  simp only [rankAt, Nat.lt_irrefl, if_false]
  split_ifs <;> omega

theorem rankAt_max {n : ℕ} (k : ℕ) (hk : k < n) (j : Fin n) (hj : j ≠ ⟨k, hk⟩) :
    rankAt k j < n + k := by
  have hjn := j.isLt
  unfold rankAt
  split_ifs <;> omega

theorem upTo_injective {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p) :
    ∀ k (hk : k ≤ n), Function.Injective (BBSPrefix1533.upTo p k hk) := by
  intro k
  induction k with
  | zero => intro hk; simpa [BBSPrefix1533.upTo_zero] using hp
  | succ k ih =>
    intro hk
    rw [BBSPrefix1533.upTo_succ]
    exact BBSPrefix1533.jump_injective _ _ (ih (by omega))

theorem upTo_safe {n : ℕ} (p : Fin n → ℤ) (t : ℤ)
    (hp : Function.Injective p) (ht : 0 ≤ t)
    (hs : Safe p (rankAt 0) (weightAt t 0) (t + 1)) :
    ∀ k (hk : k ≤ n),
      Safe (BBSPrefix1533.upTo p k hk) (rankAt k) (weightAt t k) (t + 1) := by
  intro k
  induction k with
  | zero => intro hk; simpa [BBSPrefix1533.upTo_zero] using hs
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    have hwi : weightAt t k (⟨k, hkn⟩ : Fin n) = (t + 1) - 1 := by
      simp [weightAt]
    have h := safe_rotated_jump (BBSPrefix1533.upTo p k (by omega))
      (rankAt k) (weightAt t k) (t + 1) ⟨k, hkn⟩ (n + k)
      (upTo_injective p hp k (by omega)) (by omega) hwi
      (rankAt_min k hkn) (rankAt_max k hkn) (ih (by omega))
    rw [← BBSPrefix1533.upTo_succ p k hk, ← rankAt_update k hkn,
      ← weightAt_update t k hkn] at h
    exact h

theorem safe_move_step {n : ℕ} (p : Fin n → ℤ) (t : ℤ)
    (hp : Function.Injective p) (ht : 0 ≤ t)
    (hs : Safe p (fun j => j.val) (fun _ => t) t) :
    Safe (BBSPrefix1533.move p) (fun j => j.val) (fun _ => t + 1) (t + 1) := by
  have hr0 : (rankAt 0 : Fin n → ℕ) = fun j => j.val := by
    funext j; simp [rankAt]
  have hw0 : (weightAt t 0 : Fin n → ℤ) = fun _ => t := by
    funext j; simp [weightAt]
  have hstart : Safe p (rankAt 0) (weightAt t 0) (t + 1) := by
    rw [hr0, hw0]
    intro S f l hch hf hl hb
    have h := hs S f l hch hf hl hb
    have hnonneg : 0 ≤ ((holes p (p f) (p l)).card : ℤ) := Int.natCast_nonneg _
    nlinarith
  have h := upTo_safe p t hp ht hstart n le_rfl
  rw [BBSPrefix1533.upTo_full] at h
  have hwn : (weightAt t n : Fin n → ℤ) = fun _ => t + 1 := by
    funext j; simp [weightAt, j.isLt]
  rw [hwn] at h
  intro S f l hch hf hl hb
  have hch' : Chain (BBSPrefix1533.move p) (rankAt n) S := by
    intro a ha b hb'
    simpa only [rankAt, if_pos a.isLt, if_pos b.isLt, Nat.add_lt_add_iff_left] using
      hch a ha b hb'
  exact h S f l hch' hf hl hb

theorem iterate_safe {n : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (hn : ∀ j, 0 ≤ p j) (t : ℕ) :
    Function.Injective (BBSPrefix1533.move^[t] p) ∧
      Safe (BBSPrefix1533.move^[t] p) (fun j => j.val) (fun _ => (t : ℤ)) (t : ℤ) := by
  induction t with
  | zero =>
    refine ⟨hp, ?_⟩
    intro S f l hch hf hl hb
    simpa using hn f
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨BBSPrefix1533.move_injective _ ih.1, ?_⟩
    have h := safe_move_step _ (t : ℤ) ih.1 (Int.natCast_nonneg _) ih.2
    simpa only [Nat.cast_add, Nat.cast_one] using h

theorem penalized_chain_lower_bound {n : ℕ} (p : Fin n → ℤ)
    (hp : Function.Injective p) (hn : ∀ j, 0 ≤ p j) (t : ℕ)
    (S : Finset (Fin n)) (f l : Fin n)
    (hch : Chain (BBSPrefix1533.move^[t] p) (fun j => j.val) S)
    (hf : f ∈ S) (hl : l ∈ S)
    (hb : ∀ j ∈ S, BBSPrefix1533.move^[t] p f ≤ BBSPrefix1533.move^[t] p j ∧
      BBSPrefix1533.move^[t] p j ≤ BBSPrefix1533.move^[t] p l) :
    (t : ℤ) * ((S.card : ℤ) -
      ((holes (BBSPrefix1533.move^[t] p) (BBSPrefix1533.move^[t] p f)
        (BBSPrefix1533.move^[t] p l)).card : ℤ)) ≤ BBSPrefix1533.move^[t] p f := by
  have h := (iterate_safe p hp hn t).2 S f l hch hf hl hb
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  nlinarith

end BBSWeighted1551


namespace BBSLowerRows1686
open BBSPrefix1533 BBSWeighted1551

theorem lower_of_finite_chain {n k : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (hn : ∀ i, 0 ≤ p i) (t : ℕ) (hk : 0 < k) (f : Fin k → Fin n)
    (hf : StrictMono f) (hq : StrictMono (fun i => (move^[t] p) (f i))) (g : ℕ)
    (hH : (holes (move^[t] p) ((move^[t] p) (f ⟨0,hk⟩))
      ((move^[t] p) (f ⟨k-1,by omega⟩))).card ≤ g) :
    (t : ℤ)*((k : ℤ)-(g : ℤ)) ≤ (move^[t] p) (f ⟨0,hk⟩) := by
  classical
  let S := Finset.univ.image f
  let z : Fin k := ⟨0,hk⟩
  let l : Fin k := ⟨k-1,by omega⟩
  have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hf.injective]; simp
  have hz : f z ∈ S := Finset.mem_image.mpr ⟨z,by simp,rfl⟩
  have hl : f l ∈ S := Finset.mem_image.mpr ⟨l,by simp,rfl⟩
  have hc : Chain (move^[t] p) (fun i => i.val) S := by
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    change f i < f j ↔ (move^[t] p) (f i) < (move^[t] p) (f j)
    exact hf.lt_iff_lt.trans hq.lt_iff_lt.symm
  have hb : ∀ a ∈ S, (move^[t] p) (f z) ≤ (move^[t] p) a ∧
      (move^[t] p) a ≤ (move^[t] p) (f l) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hzi : z ≤ i := by change 0 ≤ i.val; omega
    have hil : i ≤ l := by change i.val ≤ k-1; have := i.isLt; omega
    exact ⟨hq.monotone hzi, hq.monotone hil⟩
  have hh := penalized_chain_lower_bound p hp hn t S (f z) (f l) hc hz hl hb
  rw [hcard] at hh
  have hHi : ((holes (move^[t] p) ((move^[t] p) (f z))
      ((move^[t] p) (f l))).card : ℤ) ≤ (g : ℤ) := Int.ofNat_le.mpr hH
  have hd : (k : ℤ)-(g : ℤ) ≤ (k : ℤ)-
      ((holes (move^[t] p) ((move^[t] p) (f z)) ((move^[t] p) (f l))).card : ℤ) := by omega
  exact (mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg t)).trans hh

theorem holes_between_rows {n k l : ℕ} (q : Fin n → ℤ) (A : Fin k → Fin n) (B : Fin l → Fin n)
    (a b : ℤ) (g : ℕ) (hA : ∀ i, q (A i) = a+(i.val : ℤ))
    (hB : ∀ i, q (B i) = b+(i.val : ℤ)) (hgap : b = a+(k : ℤ)+(g : ℤ))
    (u v : ℤ) (hu : a ≤ u) (hv : v ≤ b+(l : ℤ)-1) : (holes q u v).card ≤ g := by
  classical
  have hsub : holes q u v ⊆ Finset.Ico (a+(k : ℤ)) b := by
    intro z hz
    have hh := Finset.mem_filter.mp hz
    have hbnd := Finset.mem_Ioo.mp hh.1
    have hlo : a+(k : ℤ) ≤ z := by
      by_contra hn
      let i : Fin k := ⟨(z-a).toNat, by omega⟩
      have he : q (A i) = z := by rw [hA]; dsimp [i]; omega
      exact hh.2 (A i) he
    have hhi : z < b := by
      by_contra hn
      let i : Fin l := ⟨(z-b).toNat, by omega⟩
      have he : q (B i) = z := by rw [hB]; dsimp [i]; omega
      exact hh.2 (B i) he
    exact Finset.mem_Ico.mpr ⟨hlo,hhi⟩
  have hc : (Finset.Ico (a+(k : ℤ)) b).card = g := by rw [Int.card_Ico, hgap]; simp
  exact (Finset.card_le_card hsub).trans_eq hc

theorem run_lower {n k : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (hn : ∀ i, 0 ≤ p i) (t : ℕ) (hk : 0 < k) (A : Fin k → Fin n)
    (hA : StrictMono A) (a : ℤ) (hPos : ∀ i, (move^[t] p) (A i) = a+(i.val : ℤ)) :
    (k : ℤ)*(t : ℤ) ≤ a := by
  have hq : StrictMono (fun i => (move^[t] p) (A i)) := by
    intro i j hij
    change (move^[t] p) (A i) < (move^[t] p) (A j)
    rw [hPos, hPos]
    change i.val < j.val at hij
    omega
  have hh : (holes (move^[t] p) ((move^[t] p) (A ⟨0,hk⟩))
      ((move^[t] p) (A ⟨k-1,by omega⟩))).card ≤ 0 := by
    apply holes_between_rows (move^[t] p) A (fun i : Fin 0 => Fin.elim0 i)
      a (a+(k : ℤ)) 0 hPos (fun i => Fin.elim0 i) (by simp)
    · rw [hPos]; simp
    · rw [hPos]
      simp only [Fin.val_mk, Nat.cast_zero]
      omega
  have h := lower_of_finite_chain p hp hn t hk A hA hq 0 hh
  rw [hPos] at h
  simp only [Fin.val_mk, Nat.cast_zero, sub_zero, add_zero] at h
  nlinarith

end BBSLowerRows1686

namespace BBSLowerRows1686
open BBSPrefix1533 BBSWeighted1551

def join {α : Type*} {m q : ℕ} (f : Fin m → α) (g : Fin q → α) (i : Fin (m+q)) : α :=
  if hi : i.val < m then f ⟨i.val,hi⟩ else g ⟨i.val-m,by have := i.isLt; omega⟩

theorem join_left {α : Type*} {m q : ℕ} (f : Fin m → α) (g : Fin q → α)
    (i : Fin (m+q)) (hi : i.val < m) : join f g i = f ⟨i.val,hi⟩ := by simp [join,hi]

theorem join_map {α β : Type*} {m q : ℕ} (f : Fin m → α) (g : Fin q → α) (h : α → β) :
    (fun i => h (join f g i)) = join (fun i => h (f i)) (fun i => h (g i)) := by
  funext i
  unfold join
  split_ifs <;> rfl

theorem join_strictMono {α : Type*} [LinearOrder α] {m q : ℕ} (f : Fin m → α) (g : Fin q → α)
    (hf : StrictMono f) (hg : StrictMono g) (hfg : ∀ i j, f i < g j) : StrictMono (join f g) := by
  intro i j hij
  change i.val < j.val at hij
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [join_left f g i hi, join_left f g j hj]
      exact hf (by change i.val < j.val; exact hij)
    · simp only [join, dif_pos hi, dif_neg hj]
      exact hfg _ _
  · by_cases hj : j.val < m
    · omega
    · simp only [join, dif_neg hi, dif_neg hj]
      exact hg (by change i.val-m < j.val-m; omega)

theorem prefix_suffix_lower {n k l : ℕ} (p : Fin n → ℤ) (hp : Function.Injective p)
    (hn : ∀ i, 0 ≤ p i) (t : ℕ) (A : Fin k → Fin n) (B : Fin l → Fin n)
    (hA : StrictMono A) (hB : StrictMono B) (a b : ℤ) (g j : ℕ)
    (hPosA : ∀ i, (move^[t] p) (A i) = a+(i.val : ℤ))
    (hPosB : ∀ i, (move^[t] p) (B i) = b+(i.val : ℤ))
    (hgap : b = a+(k : ℤ)+(g : ℤ)) (hj : j < l) (hgj : g+j < k)
    (hCross : A ⟨g+j,hgj⟩ < B ⟨j,hj⟩) :
    ((l : ℤ)+1)*(t : ℤ) ≤ a := by
  let m := g+j+1
  let q := l-j
  let L : Fin m → Fin n := fun i => A ⟨i.val,by have := i.isLt; dsimp [m] at *; omega⟩
  let R : Fin q → Fin n := fun i => B ⟨j+i.val,by have := i.isLt; dsimp [q] at *; omega⟩
  let F := join L R
  have hm : 0 < m := by dsimp [m]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hK : 0 < m+q := by omega
  have hL : StrictMono L := by
    intro i u hiu
    apply hA
    exact hiu
  have hR : StrictMono R := by
    intro i u hiu
    apply hB
    change j+i.val < j+u.val
    change i.val < u.val at hiu
    omega
  have hLR : ∀ i u, L i < R u := by
    intro i u
    have hi : (⟨i.val,by have := i.isLt; dsimp [m] at *; omega⟩ : Fin k) ≤ ⟨g+j,hgj⟩ := by
      change i.val ≤ g+j
      have := i.isLt
      dsimp [m] at *
      omega
    have hu : (⟨j,hj⟩ : Fin l) ≤ ⟨j+u.val,by have := u.isLt; dsimp [q] at *; omega⟩ := by
      change j ≤ j+u.val
      omega
    exact lt_of_le_of_lt (hA.monotone hi) (lt_of_lt_of_le hCross (hB.monotone hu))
  have hF : StrictMono F := join_strictMono L R hL hR hLR
  have hLp : StrictMono (fun i => (move^[t] p) (L i)) := by
    intro i u hiu
    dsimp [L]
    rw [hPosA,hPosA]
    simp only [Fin.val_mk]
    change i.val < u.val at hiu
    omega
  have hRp : StrictMono (fun i => (move^[t] p) (R i)) := by
    intro i u hiu
    dsimp [R]
    rw [hPosB,hPosB]
    simp only [Fin.val_mk]
    change i.val < u.val at hiu
    omega
  have hLRp : ∀ i u, (move^[t] p) (L i) < (move^[t] p) (R u) := by
    intro i u
    dsimp [L,R]
    rw [hPosA,hPosB]
    have hi := i.isLt
    dsimp [m] at hi
    omega
  have hFp : StrictMono (fun i => (move^[t] p) (F i)) := by
    change StrictMono (fun i => (move^[t] p) (join L R i))
    rw [join_map]
    exact join_strictMono _ _ hLp hRp hLRp
  have hfirst : (move^[t] p) (F ⟨0,hK⟩) = a := by
    change (move^[t] p) (join L R ⟨0,hK⟩) = a
    rw [join_left L R ⟨0,hK⟩ hm]
    change (move^[t] p) (A ⟨0,by omega⟩) = a
    rw [hPosA]
    simp
  have hlast : (move^[t] p) (F ⟨m+q-1,by omega⟩) ≤ b+(l : ℤ)-1 := by
    have hge : ¬m+q-1 < m := by omega
    simp only [F, join, dif_neg hge]
    dsimp [R]
    rw [hPosB]
    dsimp [q] at *
    omega
  have hh : (holes (move^[t] p) ((move^[t] p) (F ⟨0,hK⟩))
      ((move^[t] p) (F ⟨m+q-1,by omega⟩))).card ≤ g := by
    apply holes_between_rows (move^[t] p) A B a b g hPosA hPosB hgap
    · rw [hfirst]
    · exact hlast
  have h := lower_of_finite_chain p hp hn t hK F hF hFp g hh
  rw [hfirst] at h
  have hlen : ((m+q : ℕ) : ℤ)-(g : ℤ) = (l : ℤ)+1 := by dsimp [m,q]; omega
  rw [hlen] at h
  nlinarith

end BBSLowerRows1686

namespace BBSGeneric1640.Columns1679
open BBSExtract1585 RunEnergy1646
variable {κ : Type*} [LinearOrder κ] [Inhabited κ]

/- The elementary matching certificate used for the root geometry. -/
theorem full_energy_of_columns (A B : List κ) (hnd : A.Nodup)
    (hAB : A.length ≤ B.length) (g : ℕ) (hg : g ≤ A.length)
    (hcol : ∀ j : ℕ, ∀ hj : j < A.length-g,
      B[j]'(by omega) < A[g+j]'(by omega)) : energy A B g = A.length := by
  classical
  let ins := List.replicate g (none : Option κ) ++ B.map some
  let outs := A.map (fun a : κ => (a : WithTop κ)) ++
    List.replicate (g+B.length-A.length) (⊤ : WithTop κ)
  have hLI : ins.length = g+B.length := by simp [ins]
  have hLO : outs.length = g+B.length := by
    simp only [outs, List.length_append, List.length_map, List.length_replicate]
    omega
  have hMap : (A.map (fun a : κ => (a : WithTop κ))).filter (fun a => a ≠ ⊤) =
      A.map (fun a : κ => (a : WithTop κ)) := by
    apply List.filter_eq_self.mpr
    intro o ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ho
    simp
  have hFilter : outs.filter (fun a => a ≠ ⊤) = A.map (fun a : κ => (a : WithTop κ)) := by
    dsimp only [outs]
    rw [List.filter_append, hMap]
    simp
  have hNodup : (outs.filter (fun a => a ≠ ⊤)).Nodup := by
    rw [hFilter]
    exact hnd.map WithTop.coe_injective
  have hRespect : List.Forall₂ (Respect A.toFinset) ins outs := by
    apply List.forall₂_of_length_eq_of_get (hLI.trans hLO.symm)
    intro k hkI hkO
    change Respect A.toFinset (ins[k]'hkI) (outs[k]'hkO)
    by_cases hkA : k < A.length
    · have ho : outs[k]'hkO = (A[k]'hkA : WithTop κ) := by
        dsimp only [outs]
        rw [List.getElem_append_left (by simpa using hkA), List.getElem_map]
      rw [ho]
      intro a ha
      have he : A[k]'hkA = a := WithTop.coe_injective ha
      subst a
      refine ⟨List.mem_toFinset.mpr (List.mem_iff_get.mpr ⟨⟨k,hkA⟩,rfl⟩), ?_⟩
      by_cases hkg : k < g
      · have hi : ins[k]'hkI = none := by
          dsimp only [ins]
          rw [List.getElem_append_left (by simpa using hkg), List.getElem_replicate]
        rw [hi]
        rfl
      · have hgk : g ≤ k := by omega
        have hjB : k-g < B.length := by omega
        have hi : ins[k]'hkI = some (B[k-g]'hjB) := by
          dsimp only [ins]
          rw [List.getElem_append_right (by simpa using hgk), List.getElem_map]
          simp only [List.length_replicate]
        rw [hi]
        simp only [accepts, decide_eq_true_eq]
        have hj : k-g < A.length-g := by omega
        have hc := hcol (k-g) hj
        have he : g+(k-g) = k := by omega
        simpa only [he] using hc
    · have hAk : A.length ≤ k := by omega
      have ho : outs[k]'hkO = ⊤ := by
        dsimp only [outs]
        rw [List.getElem_append_right (by simpa using hAk), List.getElem_replicate]
      rw [ho]
      intro a ha
      exact False.elim (WithTop.top_ne_coe ha)
  have hScore : score outs = A.length := by rw [score, hFilter, List.length_map]
  have hMax := greedy_maximum A.toFinset ins outs ⟨hRespect,hNodup⟩
  rw [hScore] at hMax
  exact Nat.le_antisymm (energy_le_length A B g) hMax

theorem deficient_column (A B : List κ) (hnd : A.Nodup) (hAB : A.length ≤ B.length)
    (hDis : Disjoint A.toFinset B.toFinset) (g : ℕ) (hDef : energy A B g < A.length) :
    ∃ j : ℕ, ∃ hj : j < A.length-g,
      A[g+j]'(by omega) < B[j]'(by omega) := by
  classical
  have hg : g < A.length := by
    by_contra hn
    have hge : A.toFinset.card ≤ g := by rw [List.toFinset_card_of_nodup hnd]; omega
    have he := energy_large_gap A B g hge
    rw [List.toFinset_card_of_nodup hnd] at he
    omega
  by_contra hNo
  have hc : ∀ j : ℕ, ∀ hj : j < A.length-g,
      B[j]'(by omega) < A[g+j]'(by omega) := by
    intro j hj
    have hnot : ¬ A[g+j]'(by omega) < B[j]'(by omega) := by
      intro hh
      exact hNo ⟨j,hj,hh⟩
    have hne : B[j]'(by omega) ≠ A[g+j]'(by omega) := by
      intro he
      have hA : A[g+j]'(by omega) ∈ A.toFinset :=
        List.mem_toFinset.mpr (List.mem_iff_get.mpr ⟨⟨g+j,by omega⟩,rfl⟩)
      have hB : B[j]'(by omega) ∈ B.toFinset :=
        List.mem_toFinset.mpr (List.mem_iff_get.mpr ⟨⟨j,by omega⟩,rfl⟩)
      exact Finset.disjoint_left.mp hDis hA (he ▸ hB)
    exact lt_of_le_of_ne (le_of_not_gt hnot) hne
  have he := full_energy_of_columns A B hnd hAB g hg.le hc
  omega

end BBSGeneric1640.Columns1679

namespace BBSGeometry1682

theorem inversion_exception (n k l g : ℕ) (a : ℤ) (hn : 5 ≤ n) (hkl : l < k)
    (hl : 0 < l) (hLower : (k : ℤ)*((n-3 : ℕ) : ℤ) ≤ a)
    (hUpper : a+k+g ≤ (n : ℤ)-l+(l : ℤ)*((n-3 : ℕ) : ℤ)) :
    k = 2 ∧ l = 1 ∧ g = 0 ∧ a = 2*((n-3 : ℕ) : ℤ) := by
  have hnI : (n : ℤ) = ((n-3 : ℕ) : ℤ)+3 := by omega
  have hT : 0 ≤ ((n-3 : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDiff : (1 : ℤ) ≤ (k : ℤ)-(l : ℤ) := by omega
  have hProd := mul_le_mul_of_nonneg_right hDiff hT
  have hSum : (k : ℤ)+(l : ℤ)+(g : ℤ) ≤ 3 := by nlinarith
  have he : k = 2 ∧ l = 1 ∧ g = 0 := by omega
  refine ⟨he.1, he.2.1, he.2.2, ?_⟩
  simp only [he.1, he.2.1, he.2.2] at hLower hUpper
  norm_num at hLower hUpper
  nlinarith

theorem strict_inversion_impossible (n k l g : ℕ) (a : ℤ) (hn : 5 ≤ n) (hkl : l < k)
    (hl : 0 < l) (hLower : (k : ℤ)*((n-3 : ℕ) : ℤ) ≤ a)
    (hUpper : a+k+g+1 ≤ (n : ℤ)-l+(l : ℤ)*((n-3 : ℕ) : ℤ)) : False := by
  have hOrd : a+k+g ≤ (n : ℤ)-l+(l : ℤ)*((n-3 : ℕ) : ℤ) := by omega
  obtain ⟨hk,hl',hg,ha⟩ := inversion_exception n k l g a hn hkl hl hLower hOrd
  have hnI : (n : ℤ) = ((n-3 : ℕ) : ℤ)+3 := by omega
  simp only [hk, hl', hg] at hUpper
  norm_num at hUpper
  nlinarith

theorem column_defect_impossible (n k l g : ℕ) (a : ℤ) (hn : 5 ≤ n)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hLower : ((l : ℤ)+1)*((n-3 : ℕ) : ℤ) ≤ a)
    (hUpper : a+k+g ≤ (n : ℤ)-l+(l : ℤ)*((n-3 : ℕ) : ℤ)) : False := by
  have hnI : (n : ℤ) = ((n-3 : ℕ) : ℤ)+3 := by omega
  have hSum : (4 : ℤ) ≤ (k : ℤ)+(l : ℤ) := by omega
  have hg : (0 : ℤ) ≤ (g : ℤ) := Int.natCast_nonneg _
  nlinarith

end BBSGeometry1682

namespace BBSRows1708
open BBSCanonicalScan1642
open BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

theorem whole_row_tail_upper (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNonneg : ∀ b, 0 ≤ p b) (xs ys : List (Chunk (Fin n)))
    (hRx : Regular xs) (hRy : Regular ys) (hWhole : Realizes p 0 (word xs))
    (cut : ℤ) (r : ℕ) (hTail : Realizes p cut (word ys)) (hBound : Bound r 0 ys)
    (a : ℤ) (A : List (Fin n)) (hAt : At 0 xs a A) (hCut : cut ≤ a) :
    a ≤ cut-(A.length : ℤ)+(r : ℤ)*(A.length : ℤ) ∧
    ((∃ c, a+(A.length : ℤ) ≤ p c) →
      a+1 ≤ cut-(A.length : ℤ)+(r : ℤ)*(A.length : ℤ)) := by
  have hA := at_regular 0 xs a A hRx hAt
  have ha : 0 < A.length := List.length_pos_iff.mpr hA.1
  have hPosA := at_positions p hp 0 xs a A hWhole hAt
  have hpA0 := hPosA ⟨0,ha⟩
  simp only [Fin.val_mk,Nat.cast_zero,add_zero] at hpA0
  obtain ⟨b,B,hBt,j,hj⟩ := locate p hp cut ys hTail (A.get ⟨0,ha⟩) (by rw [hpA0]; exact hCut)
  have hB := at_regular cut ys b B hRy hBt
  have hPosB := at_positions p hp cut ys b B hTail hBt
  have hMatch := match_row p hp a b A B hA.2 hB.2 ha hPosA hPosB
    (at_no_in p hp xs a A hRx hWhole hNonneg hAt)
    (at_no_out p hp 0 xs a A hRx hWhole hAt)
    (at_no_out p hp cut ys b B hRy hTail hBt) j hj
  rcases hMatch with ⟨rfl,rfl⟩
  have hU := at_upper p hp cut ys a A r 0 hTail hBound hBt
  constructor
  · have := hU.1; omega
  · intro hc; have := hU.2 hc; omega

end BBSRows1708

namespace BBSSingleton1725
open BBSCanonicalScan1642 BBSRows1708 BBSFront1695
open BBSGeneric1640.CanonicalBlocks1652 BBSGeneric1640.Streams1659
variable {n : ℕ} [NeZero n]

theorem singleton_has_right (p : Fin n → ℤ) (hp : Function.Injective p)
    (hNonneg : ∀ b, 0 ≤ p b) (xs : List (Chunk (Fin n)))
    (hRx : Regular xs) (hWhole : Realizes p 0 (word xs))
    (f : ℤ) (R : List (Fin n)) (hFront : Front p f R) (hSize : 2 ≤ R.length)
    (a : ℤ) (A : List (Fin n)) (hAt : At 0 xs a A) (hLen : A.length = 1) :
    ∃ c, a+(A.length : ℤ) ≤ p c := by
  have hPosR := row_positions p hp f R hFront.2.2.2
  by_cases haf : a < f
  · refine ⟨R.get ⟨0,by omega⟩,?_⟩
    rw [hPosR,hLen]
    simp only [Fin.val_mk,Nat.cast_zero,Nat.cast_one,add_zero]
    omega
  · have hReg : Regular [(0,R)] :=
      ⟨hFront.1,hFront.2.1,by change 0 < R.length; omega,trivial⟩
    have hBound : Bound 1 0 [(0,R)] := by
      refine ⟨?_,?_,trivial⟩
      · simp [boundary]
      · intro h; exact False.elim (h rfl)
    have hRep : Realizes p f (word [(0,R)]) := by
      simpa only [word,block,List.replicate_zero,List.nil_append,List.append_nil] using hFront.2.2.2
    have hUpper := whole_row_tail_upper p hp hNonneg xs [(0,R)] hRx hReg hWhole
      f 1 hRep hBound a A hAt (by omega)
    have hau : a ≤ f := by simpa only [Nat.cast_one,one_mul,sub_add_cancel] using hUpper.1
    have he : a = f := le_antisymm hau (by omega)
    refine ⟨R.get ⟨1,by omega⟩,?_⟩
    rw [hPosR,hLen,he]

end BBSSingleton1725

namespace BBSPairTiming1726
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581 BBSCanonicalScan1642 BBSRows1708 BBSLowerRows1686
open BBSGeneric1640.RunEnergy1646 BBSGeneric1640.Streams1659 BBSGeneric1640.Columns1679
variable {n : ℕ} [NeZero n]

theorem pair_good (p : Fin n → ℤ) (hp : Function.Injective p) (hInitial : ∀ b, 0 ≤ p b)
    (hn : 5 ≤ n) (xs ys : List (Chunk (Fin n)))
    (hRx : Regular xs) (hRy : Regular ys)
    (hWhole : Realizes (move^[n-3] p) 0 (word xs))
    (hTail : Realizes (move^[n-3] p) (n : ℤ) (word ys)) (hBound : Bound (n-3) 0 ys)
    (hSingleton : ∀ a A, At 0 xs a A → A.length = 1 →
      ∃ c, a+(A.length : ℤ) ≤ (move^[n-3] p) c)
    (a b : ℤ) (A B : List (Fin n)) (g : ℕ) (hAtA : At 0 xs a A) (hAtB : At 0 xs b B)
    (hGap : b = a+(A.length : ℤ)+(g : ℤ)) (hE : 0 < energy A B g) :
    A.length ≤ B.length ∧ energy A B g = A.length := by
  classical
  let q := move^[n-3] p
  have hq : Function.Injective q := iterate_injective p hp (n-3)
  have hNonneg : ∀ c, 0 ≤ q c := BBSWhole1705.iterate_nonnegative p hp hInitial (n-3)
  have hA := at_regular 0 xs a A hRx hAtA
  have hB := at_regular 0 xs b B hRx hAtB
  have ha : 0 < A.length := List.length_pos_iff.mpr hA.1
  have hb : 0 < B.length := List.length_pos_iff.mpr hB.1
  have hPosA : Positions q a A := at_positions q hq 0 xs a A hWhole hAtA
  have hPosB : Positions q b B := at_positions q hq 0 xs b B hWhole hAtB
  have hLe : energy A B g ≤ A.length := energy_le_length A B g
  by_cases hk1 : A.length = 1
  · exact ⟨by omega,by omega⟩
  have hk2 : 2 ≤ A.length := by omega
  have hLower := run_lower p hp hInitial (n-3) ha A.get (strict_get A hA.2) a hPosA
  have hNI : (n : ℤ) = ((n-3 : ℕ) : ℤ)+3 := by omega
  have hProd : 2*((n-3 : ℕ) : ℤ) ≤ (A.length : ℤ)*((n-3 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk2) (Int.natCast_nonneg _)
  have hCut : (n : ℤ) ≤ b := by
    have hkI : (2 : ℤ) ≤ A.length := by exact_mod_cast hk2
    have hg : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    omega
  have hU := whole_row_tail_upper q hq hNonneg xs ys hRx hRy hWhole (n : ℤ) (n-3)
    hTail hBound b B hAtB hCut
  have hUpper : a+(A.length : ℤ)+(g : ℤ) ≤
      (n : ℤ)-(B.length : ℤ)+(B.length : ℤ)*((n-3 : ℕ) : ℤ) := by
    rw [← hGap]
    simpa only [mul_comm] using hU.1
  have hAB : A.length ≤ B.length := by
    by_contra hnAB
    have hlt : B.length < A.length := by omega
    obtain ⟨_,hl,_,_⟩ := BBSGeometry1682.inversion_exception n A.length B.length g a hn hlt hb hLower hUpper
    obtain ⟨c,hc⟩ := hSingleton b B hAtB hl
    have hStrict := hU.2 ⟨c,hc⟩
    have hSU : a+(A.length : ℤ)+(g : ℤ)+1 ≤
        (n : ℤ)-(B.length : ℤ)+(B.length : ℤ)*((n-3 : ℕ) : ℤ) := by
      rw [← hGap]
      simpa only [mul_comm] using hStrict
    exact BBSGeometry1682.strict_inversion_impossible n A.length B.length g a hn hlt hb hLower hSU
  refine ⟨hAB,?_⟩
  by_contra hNotFull
  have hDef : energy A B g < A.length := lt_of_le_of_ne hLe hNotFull
  have hDis : Disjoint A.toFinset B.toFinset := by
    apply Finset.disjoint_left.mpr
    intro c hcA hcB
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hcA)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hcB)
    have hpi := hPosA i
    have hpj := hPosB j
    rw [hi] at hpi
    rw [hj] at hpj
    have hiBound := i.isLt
    omega
  have hAnd : A.Nodup := hA.2.imp (fun {_ _} h => ne_of_lt h)
  obtain ⟨j,hj,hCross⟩ := deficient_column A B hAnd hAB hDis g hDef
  have hjB : j < B.length := by omega
  have hgj : g+j < A.length := by omega
  have hCross' : A.get ⟨g+j,hgj⟩ < B.get ⟨j,hjB⟩ := hCross
  have hLong := prefix_suffix_lower p hp hInitial (n-3) A.get B.get
    (strict_get A hA.2) (strict_get B hB.2) a b g j hPosA hPosB hGap hjB hgj hCross'
  exact BBSGeometry1682.column_defect_impossible n A.length B.length g a hn hk2 (by omega) hLong hUpper

end BBSPairTiming1726

namespace BBSCompatible1727
open BBSRows1708
open BBSGeneric1640.RunEnergy1646 BBSGeneric1640.Streams1659 BBSGeneric1640.FullPass1702
variable {n : ℕ} [NeZero n]

def AllGood (x : ℤ) (xs : List (Chunk (Fin n))) : Prop :=
  ∀ (a b : ℤ) (A B : List (Fin n)) (g : ℕ), At x xs a A → At x xs b B → b = a+(A.length : ℤ)+(g : ℤ) →
    0 < energy A B g → A.length ≤ B.length ∧ energy A B g = A.length

theorem compatible_of_good (x : ℤ) (xs : List (Chunk (Fin n))) (hR : Regular xs)
    (hGood : AllGood x xs) : Compatible xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons c xs ih =>
    rcases c with ⟨g,A⟩
    have hTailGood : AllGood (x+(g : ℤ)+(A.length : ℤ)) xs := by
      intro a b C D v hC hD hGap hE
      exact hGood a b C D v (At.there x g A xs a C hC) (At.there x g A xs b D hD) hGap hE
    have hTail := ih (x+(g : ℤ)+(A.length : ℤ)) hR.2.2.2 hTailGood
    cases xs with
    | nil => trivial
    | cons d xs =>
      rcases d with ⟨v,B⟩
      have hPair := hGood (x+(g : ℤ)) (x+(g : ℤ)+(A.length : ℤ)+(v : ℤ)) A B v
        (At.here x g A ((v,B)::xs))
        (At.there x g A ((v,B)::xs) _ B (At.here _ v B xs)) rfl hR.2.2.1
      exact ⟨hPair.1,hPair.2,hTail⟩

end BBSCompatible1727

namespace BBSRoot1728
open BBSPrefix1533 BBSGreedy1578 BBSCarrier1581 BBSCanonicalScan1642 BBSRows1708 BBSWhole1705 BBSFront1695
open BBSGeneric1640.Streams1659 BBSGeneric1640.FullPass1702

theorem whole_root (n : ℕ) (hn : 5 ≤ n) (w : Equiv.Perm (Fin n)) :
    ∀ (s : ℕ) (a b : Fin n),
      Link (move^[s] (move^[n-3] (initial w))) a b ↔ Link (move^[n-3] (initial w)) a b := by
  classical
  letI : NeZero n := ⟨by omega⟩
  let p := initial w
  let q := move^[n-3] p
  have hp : Function.Injective p := initial_injective w
  have hq : Function.Injective q := iterate_injective p hp (n-3)
  have hNonneg : ∀ b, 0 ≤ p b := initial_nonnegative w
  have hNq : ∀ b, 0 ≤ q b := iterate_nonnegative p hp hNonneg (n-3)
  by_cases hNo : ∀ u v : Fin n, u < v → p v ≠ p u+1
  · have hNoq : ∀ u v : Fin n, u < v → q v ≠ q u+1 := by
      intro u v huv he
      have hu := no_pairs_translate p hp hNo (n-3) u
      have hv := no_pairs_translate p hp hNo (n-3) v
      exact hNo u v huv (by
        change q v = q u+1 at he
        change q v = p v+((n-3 : ℕ) : ℤ) at hv
        change q u = p u+((n-3 : ℕ) : ℤ) at hu
        omega)
    exact no_pairs_stable q hq hNoq
  · push_neg at hNo
    obtain ⟨u,v,huv,hPair⟩ := hNo
    have hBefore : ∀ b, 0 ≤ p b ∧ p b < (n : ℤ) := by
      intro b
      refine ⟨hNonneg b,?_⟩
      change ((w.symm b).val : ℤ) < (n : ℤ)
      exact_mod_cast (w.symm b).isLt
    have hFill : ∀ z : ℕ, z < n → ∃ b, p b = (z : ℤ) := by
      intro z hz
      refine ⟨w ⟨z,hz⟩,?_⟩
      simp [p,initial]
    obtain ⟨f,R,hFront,hSize⟩ := iterated_front_large p hp n hBefore hFill u v huv hPair (n-4)
    have hTime : n-4+1 = n-3 := by omega
    rw [hTime] at hFront
    obtain ⟨xs,hRx,hWhole⟩ := iterate_regular w (n-3)
    obtain ⟨ys,hRy,hBound,hTail⟩ := iterate_envelope p hp (n : ℤ) (fun b => (hBefore b).2) (n-3)
    have hSingleton : ∀ a A, At 0 xs a A → A.length = 1 → ∃ c, a+(A.length : ℤ) ≤ q c := by
      intro a A hAt hLen
      exact BBSSingleton1725.singleton_has_right q hq hNq xs hRx hWhole f R hFront hSize a A hAt hLen
    have hGood : BBSCompatible1727.AllGood 0 xs := by
      intro a b A B g hAtA hAtB hGap hE
      exact BBSPairTiming1726.pair_good p hp hNonneg hn xs ys hRx hRy hWhole hTail hBound
        hSingleton a b A B g hAtA hAtB hGap hE
    have hComp := BBSCompatible1727.compatible_of_good 0 xs hRx hGood
    exact BBSStable1721.compatible_steady q hq hNq xs hRx hComp hWhole

end BBSRoot1728

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_09277.main := by
  intro n hn w
  change ∀ (s : ℕ) (a b : Fin n),
    BBSRows1708.Link
      (BBSPrefix1533.move^[s] (BBSPrefix1533.move^[n-3] (BBSWhole1705.initial w))) a b ↔
    BBSRows1708.Link (BBSPrefix1533.move^[n-3] (BBSWhole1705.initial w)) a b
  exact BBSRoot1728.whole_root n hn w

