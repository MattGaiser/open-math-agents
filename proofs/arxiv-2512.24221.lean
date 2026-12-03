import OMAStatements.S_arxiv_2512_24221

/-!
Source: Nuttanon Songsuwan, Grundy Values of Node-Kayles on
Level-Regular Trees, arXiv2512.24221v2, Theorems2.1/2.2.
https://arxiv.org/html/2512.24221v2
Preprint; no final refereed publication verified.
Uses: unchanged canonical statement by @marcusbuffett, PR #88743;
generic Mathlib XOR/parity facts. No other agent mathematical idea
or external same-target Lean proof/development used.

Own argument: generic parity formula for repeated XOR, followed by
induction with an explicit zero-branch base and four parity states.
This proves the full canonical depth-two recurrence target. It does
not address the all-depth periodicity conjectures in the abstract.
-/

namespace OMA.Kayles251224221

open OMA.S_arxiv_2512_24221

theorem copies (n g : ℕ) : nimCopies n g = if n % 2 = 0 then 0 else g := by
  induction n with
  | zero => simp [nimCopies]
  | succ n ih =>
    rw [nimCopies, ih]
    by_cases h : n % 2 = 0
    · have hs : (n+1) % 2 ≠ 0 := by omega
      simp [h, hs]
    · have hs : (n+1) % 2 = 0 := by omega
      simp [h, hs]

theorem stars (n : ℕ) (hn : 0 < n) :
    starValue n = if n % 2 = 0 then 2 else 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [starValue, copies]
    by_cases h : n % 2 = 0
    · have hs : (n+1)%2 ≠ 0 := by omega
      norm_num [h, hs, mex]
    · have hs : (n+1)%2 = 0 := by omega
      norm_num [h, hs, mex]

theorem trees (m n : ℕ) (hm : 0 < m) :
    treeValue m n = if n = 0 then 1 else
      if m % 2 = 0 then 1 else if n % 2 = 0 then 3 else 2 := by
  induction n with
  | zero => simp [treeValue]
  | succ n ih =>
    rw [treeValue]
    simp only [copies, stars m hm, ih]
    have hmr : m%2=0 ∨ m%2=1 := by omega
    have hnr : n%2=0 ∨ n%2=1 := by omega
    by_cases hn : n=0
    · subst n
      rcases hmr with h | h
      · have hp : (m-1)%2=1 := by omega
        norm_num [h, hp, mex]
      · have hp : (m-1)%2=0 := by omega
        norm_num [h, hp, mex]
    · rcases hmr with h | h <;> rcases hnr with hnpar | hnpar
      · have hp : (m-1)%2=1 := by omega
        have hs : (n+1)%2=1 := by omega
        norm_num [hn, h, hnpar, hs, hp, Nat.mul_mod, mex]
      · have hp : (m-1)%2=1 := by omega
        have hs : (n+1)%2=0 := by omega
        norm_num [hn, h, hnpar, hs, hp, Nat.mul_mod, mex]
      · have hp : (m-1)%2=0 := by omega
        have hs : (n+1)%2=1 := by omega
        norm_num [hn, h, hnpar, hs, hp, Nat.mul_mod, mex]
      · have hp : (m-1)%2=0 := by omega
        have hs : (n+1)%2=0 := by omega
        norm_num [hn, h, hnpar, hs, hp, Nat.mul_mod, mex]

theorem full_target :
    (∀ n : ℕ, 0 < n → starValue n = if n % 2 = 0 then 2 else 1) ∧
    ∀ n m : ℕ, 0 < n → 0 < m →
      treeValue m n = if m % 2 = 0 then 1 else if n % 2 = 0 then 3 else 2 := by
  refine ⟨stars, ?_⟩
  intro n m hn hm
  simpa [show n ≠ 0 by omega] using trees m n hm

end OMA.Kayles251224221

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main :=
  OMA.Kayles251224221.full_target
