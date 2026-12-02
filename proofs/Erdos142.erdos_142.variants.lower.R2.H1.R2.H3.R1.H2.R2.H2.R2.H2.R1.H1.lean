import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace IntervalEmbedding183

lemma sequence_linear {k : ℕ} (f : ℕ → ℕ)
    (hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1)) :
    ∀ i, i < k → (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * ((f 1 : ℤ) - f 0) := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro hi; simp
  | one => intro hi; push_cast; ring
  | more i ih0 ih1 =>
      intro hi
      have h0 := ih0 (by omega)
      have h1 := ih1 (by omega)
      have he : (f i : ℤ) + f (i + 2) = 2 * f (i + 1) := by
        exact_mod_cast hs i hi
      push_cast at h1 ⊢
      linear_combination he - h0 + 2 * h1

lemma sequence_contains_ap {k : ℕ} {S : Finset ℕ} (hk : 2 ≤ k)
    (f : ℕ → ℕ) (hm : ∀ i < k, f i ∈ S) (hne : f 0 ≠ f 1)
    (hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have hl := sequence_linear f hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let d := f 1 - f 0
    have hd : 0 < d := by dsimp [d]; omega
    have hdZ : (d : ℤ) = (f 1 : ℤ) - f 0 := by
      dsimp [d]
      exact Int.natCast_sub (by omega)
    refine ⟨f 0, d, hd, ?_⟩
    intro i hi
    have he := hl i hi
    rw [← hdZ] at he
    have hn : f 0 + i * d = f i := by exact_mod_cast he.symm
    rw [hn]
    exact hm i hi
  · let d := f 0 - f 1
    have hd : 0 < d := by dsimp [d]; omega
    have hdZ : (d : ℤ) = (f 0 : ℤ) - f 1 := by
      dsimp [d]
      exact Int.natCast_sub (by omega)
    refine ⟨f (k - 1), d, hd, ?_⟩
    intro i hi
    let j := k - 1 - i
    have hj : j < k := by dsimp [j]; omega
    have hlast := hl (k - 1) (by omega)
    have hfirst := hl j hj
    have hind : (j : ℤ) + i = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast (show j + i = k - 1 by dsimp [j]; omega)
    have hz : (f (k - 1) : ℤ) + (i : ℤ) * (d : ℤ) = f j := by
      linear_combination hlast - hfirst - ((f 1 : ℤ) - f 0) * hind + (i : ℤ) * hdZ
    have hn : f (k - 1) + i * d = f j := by exact_mod_cast hz
    rw [hn]
    exact hm j hj

lemma embed_short_interval (k N p : ℕ) (hk : 2 ≤ k) (hNp : 2 * N < p)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  classical
  have hp : 0 < p := by omega
  haveI : NeZero p := ⟨by omega⟩
  let E := S.image (fun x : ℕ => (x : ZMod p))
  have hcard : E.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have he := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)] at he
    exact he
  refine ⟨E, hcard, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  let f : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hm : ∀ i < k, f i ∈ S := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hap i hi)
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    change (a + (i : ZMod p) * d).val ∈ S
    rw [← he, ZMod.val_natCast_of_lt (show x < p by omega)]
    exact hx
  have hb : ∀ i < k, f i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hm i hi))).2
  have hne : f 0 ≠ f 1 := by
    intro he
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) he
    have heq : a = a + d := by simpa [f] using hc
    apply hd
    have heq' : a + 0 = a + d := by simpa using heq
    exact (add_left_cancel heq').symm
  have hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1) := by
    intro i hi
    have h0 := hb i (by omega)
    have h1 := hb (i + 1) (by omega)
    have h2 := hb (i + 2) hi
    have hc : ((f i + f (i + 2) : ℕ) : ZMod p) = ((2 * f (i + 1) : ℕ) : ZMod p) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [f]
      simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    have he := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (show f i + f (i + 2) < p by omega),
      ZMod.val_natCast_of_lt (show 2 * f (i + 1) < p by omega)] at he
    exact he
  exact hfree (sequence_contains_ap hk f hm hne hs)

end IntervalEmbedding183


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro k N p hk hNp S hS hfree
  exact IntervalEmbedding183.embed_short_interval k N p hk hNp S hS hfree
