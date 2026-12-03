import OMAStatements.S_arxiv_2409_03613

/-!
Whole-root proof of the periodic T/L inverse theorem and coordinate-sum identities.
Source: Ivan Corwin, Yu Gu, Evan Sorensen, Periodic Pitman transforms and jointly
invariant measures, arXiv2409.03613v2, Section5.1, Lemma5.7 and equation5.18,
https://arxiv.org/abs/2409.03613. Refereed Communications in Mathematical
Physics407(2026),Article49, DOI10.1007/s00220-025-05541-w; arXiv journal reference
and coauthor publication list verify publication. Uses: @ignaciobernardo#134556
for the unchanged canonical statement; generic Mathlib finite-product, ZMod,
exponential/logarithm and ordered-field lemmas. All new proof code authored here.
The converse uses uniqueness of a cyclic affine renewal equation, rather than
copying the source's direct interval-telescoping computation. No claim about the
KPZ cumulant-fluctuation conjecture is made.
-/

noncomputable section
namespace OwnPeriodic
open OMA.S_arxiv_2409_03613
open scoped BigOperators
variable {N : ℕ} [NeZero N]

def cprod (f : ZMod N → ℝ) (i : ZMod N) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, f (i + (r : ZMod N))
def hsum (f : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ m ∈ Finset.range N, cprod f i (m+1)
def mass (Y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ j : ZMod N, Real.exp (cycSum Y i j)

lemma finEquiv_apply (r : Fin N) : ZMod.finEquiv N r = (r.val : ZMod N) := by
  cases N with
  | zero => exact Fin.elim0 r
  | succ n =>
    apply ZMod.val_injective
    change r.val = ((r.val : ℕ) : ZMod (n+1)).val
    exact (ZMod.val_natCast_of_lt r.isLt).symm

lemma prod_range_cycle (f : ZMod N → ℝ) (i : ZMod N) :
    (∏ r ∈ Finset.range N, f (i + (r : ZMod N))) = ∏ j : ZMod N, f j := by
  rw [← Fin.prod_univ_eq_prod_range]
  let e : Fin N ≃ ZMod N := (ZMod.finEquiv N).toEquiv.trans (Equiv.addLeft i)
  simpa [e, finEquiv_apply] using Equiv.prod_comp e f

lemma sum_range_cycle (f : ZMod N → ℝ) (i : ZMod N) :
    (∑ r ∈ Finset.range N, f (i + (r : ZMod N))) = ∑ j : ZMod N, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin N ≃ ZMod N := (ZMod.finEquiv N).toEquiv.trans (Equiv.addLeft i)
  simpa [e, finEquiv_apply] using Equiv.sum_comp e f

@[simp] lemma cprod_zero (f : ZMod N → ℝ) (i : ZMod N) : cprod f i 0 = 1 := by
  simp [cprod]
lemma cprod_succ (f : ZMod N → ℝ) (i : ZMod N) (m : ℕ) :
    cprod f i (m+1) = cprod f i m * f (i + (m : ZMod N)) := by
  simp [cprod, Finset.prod_range_succ]
lemma cprod_head (f : ZMod N → ℝ) (i : ZMod N) (m : ℕ) :
    cprod f i (m+1) = f i * cprod f (i+1) m := by
  rw [cprod, Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  congr 1
  abel
lemma cprod_full (f : ZMod N → ℝ) (i : ZMod N) :
    cprod f i N = ∏ j : ZMod N, f j := prod_range_cycle f i

lemma hsum_pos (f : ZMod N → ℝ) (hf : ∀ i, 0 < f i) (i : ZMod N) : 0 < hsum f i := by
  apply Finset.sum_pos
  · intro m hm
    exact Finset.prod_pos (fun r hr => hf _)
  · exact ⟨0, Finset.mem_range.mpr (NeZero.pos N)⟩

lemma hsum_renewal (f : ZMod N → ℝ) (i : ZMod N) :
    hsum f i = f i * (1 + hsum f (i+1) - ∏ j : ZMod N, f j) := by
  have ht := (Finset.sum_range_succ (fun m => cprod f (i+1) m) N).symm.trans
    (Finset.sum_range_succ' (fun m => cprod f (i+1) m) N)
  simp only [cprod_full, cprod_zero] at ht
  have hs : (∑ m ∈ Finset.range N, cprod f (i+1) m) =
      1 + hsum f (i+1) - ∏ j : ZMod N, f j := by
    change (∑ m ∈ Finset.range N, cprod f (i+1) m) + (∏ j : ZMod N, f j) =
      hsum f (i+1) + 1 at ht
    linarith
  calc
    hsum f i = f i * (∑ m ∈ Finset.range N, cprod f (i+1) m) := by
      simp only [hsum, cprod_head, Finset.mul_sum]
    _ = _ := by rw [hs]

lemma cyclic_unique (f D : ZMod N → ℝ) (hp : (∏ j : ZMod N, f j) ≠ 1)
    (hd : ∀ i, D i = f i * D (i+1)) : ∀ i, D i = 0 := by
  intro i
  have hit : ∀ m : ℕ, D i = cprod f i m * D (i + (m : ZMod N)) := by
    intro m
    induction m with
    | zero => simp
    | succ m hm =>
      rw [hm, cprod_succ, hd (i + (m : ZMod N))]
      simp only [Nat.cast_add, Nat.cast_one, add_assoc, mul_assoc]
  have hn := hit N
  rw [cprod_full, ZMod.natCast_self, add_zero] at hn
  have hz : (1 - ∏ j : ZMod N, f j) * D i = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp.symm)

lemma mass_eq_hsum (Y : ZMod N → ℝ) (i : ZMod N) :
    mass Y i = hsum (fun j => Real.exp (Y j)) i := by
  rw [mass, ← sum_range_cycle (fun j => Real.exp (cycSum Y i j)) i]
  apply Finset.sum_congr rfl
  intro m hm
  have hval : (i + (m : ZMod N) - i).val = m := by
    simpa using ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)
  simp only [cycSum, hval]
  exact Real.exp_sum _ _


lemma mass_pos (Y : ZMod N → ℝ) (i : ZMod N) : 0 < mass Y i := by
  rw [mass_eq_hsum]
  exact hsum_pos _ (fun j => Real.exp_pos _) _

lemma mass_renewal (Y : ZMod N → ℝ) (i : ZMod N) :
    mass Y i = Real.exp (Y i) * (1 + mass Y (i+1) - Real.exp (∑ j, Y j)) := by
  simpa only [mass_eq_hsum, Real.exp_sum] using hsum_renewal (fun j => Real.exp (Y j)) i

lemma sum_next (f : ZMod N → ℝ) : (∑ i : ZMod N, f (i+1)) = ∑ i : ZMod N, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) f
lemma sum_prev (f : ZMod N → ℝ) : (∑ i : ZMod N, f (i-1)) = ∑ i : ZMod N, f i := by
  simpa only [sub_eq_add_neg, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-1 : ZMod N)) f

def diff (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) := X₂ i - X₁ i

lemma T_log (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    T X₁ X₂ i = X₁ i + Real.log (mass (diff X₁ X₂) i) -
      Real.log (mass (diff X₁ X₂) (i+1)) := by
  change X₁ i + Real.log (mass (diff X₁ X₂) i / mass (diff X₁ X₂) (i+1)) = _
  rw [Real.log_div (mass_pos _ _).ne' (mass_pos _ _).ne']
  ring

lemma sum_T (X₁ X₂ : ZMod N → ℝ) : ∑ i, T X₁ X₂ i = ∑ i, X₁ i := by
  simp_rw [T_log]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_next (fun i => Real.log (mass (diff X₁ X₂) i))]
  ring

lemma exp_T_diff (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    Real.exp (T X₁ X₂ i - X₂ i) =
      1 + (1 - Real.exp (∑ j, diff X₁ X₂ j)) / mass (diff X₁ X₂) (i+1) := by
  have hp : 0 < mass (diff X₁ X₂) i / mass (diff X₁ X₂) (i+1) :=
    div_pos (mass_pos _ _) (mass_pos _ _)
  have ht : T X₁ X₂ i - X₂ i =
      Real.log (mass (diff X₁ X₂) i / mass (diff X₁ X₂) (i+1)) - diff X₁ X₂ i := by
    change X₁ i + Real.log (mass (diff X₁ X₂) i / mass (diff X₁ X₂) (i+1)) - X₂ i =
      Real.log (mass (diff X₁ X₂) i / mass (diff X₁ X₂) (i+1)) - (X₂ i - X₁ i)
    ring
  rw [ht, Real.exp_sub, Real.exp_log hp, mass_renewal]
  field_simp [Real.exp_ne_zero, (mass_pos (diff X₁ X₂) (i+1)).ne'] <;> ring

lemma defect_T (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    1 - Real.exp (T X₁ X₂ i - X₂ i) =
      (Real.exp (∑ j, diff X₁ X₂ j) - 1) / mass (diff X₁ X₂) (i+1) := by
  rw [exp_T_diff]
  ring

lemma sum_diff_ne (X₁ X₂ : ZMod N → ℝ) (hn : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    (∑ j, diff X₁ X₂ j) ≠ 0 := by
  simp only [diff, Finset.sum_sub_distrib]
  exact sub_ne_zero.mpr hn.symm

lemma T_order (X₁ X₂ : ZMod N → ℝ) (hn : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    InR (T X₁ X₂) X₂ := by
  have hs := sum_diff_ne X₁ X₂ hn
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · right
    intro i
    have he := Real.exp_lt_one_iff.mpr hneg
    have hv : (Real.exp (∑ j, diff X₁ X₂ j) - 1) / mass (diff X₁ X₂) (i+1) < 0 :=
      div_neg_of_neg_of_pos (sub_neg.mpr he) (mass_pos _ _)
    have ht := defect_T X₁ X₂ i
    have hdi : 0 < T X₁ X₂ i - X₂ i := Real.one_lt_exp_iff.mp (by linarith)
    linarith
  · left
    intro i
    have he := Real.one_lt_exp_iff.mpr hpos
    have hv : 0 < (Real.exp (∑ j, diff X₁ X₂ j) - 1) / mass (diff X₁ X₂) (i+1) :=
      div_pos (sub_pos.mpr he) (mass_pos _ _)
    have ht := defect_T X₁ X₂ i
    have hdi : T X₁ X₂ i - X₂ i < 0 := Real.exp_lt_one_iff.mp (by linarith)
    linarith

lemma inverse_LT (X₁ X₂ : ZMod N → ℝ) (hn : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    L (T X₁ X₂) X₂ = X₁ := by
  have hs := sum_diff_ne X₁ X₂ hn
  have hc : Real.exp (∑ j, diff X₁ X₂ j) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hs ((Real.exp_eq_one_iff _).mp h))
  ext i
  change T X₁ X₂ i + Real.log ((1 - Real.exp (T X₁ X₂ (i-1) - X₂ (i-1))) /
    (1 - Real.exp (T X₁ X₂ i - X₂ i))) = X₁ i
  rw [defect_T X₁ X₂ (i-1), defect_T X₁ X₂ i]
  simp only [sub_add_cancel]
  have hr : ((Real.exp (∑ j, diff X₁ X₂ j) - 1) / mass (diff X₁ X₂) i) /
      ((Real.exp (∑ j, diff X₁ X₂ j) - 1) / mass (diff X₁ X₂) (i+1)) =
        mass (diff X₁ X₂) (i+1) / mass (diff X₁ X₂) i := by
    field_simp [hc, (mass_pos (diff X₁ X₂) i).ne', (mass_pos (diff X₁ X₂) (i+1)).ne']
  rw [hr, T_log, Real.log_div (mass_pos _ _).ne' (mass_pos _ _).ne']
  ring


def defect (U₁ U₂ : ZMod N → ℝ) (i : ZMod N) := 1 - Real.exp (U₁ i - U₂ i)

lemma defect_ne (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    defect U₁ U₂ i ≠ 0 := by
  have hu : U₁ i ≠ U₂ i := by
    rcases hR with hl | hg
    · exact ne_of_lt (hl i)
    · exact ne_of_gt (hg i)
  intro ha
  have he : Real.exp (U₁ i - U₂ i) = 1 := by unfold defect at ha; linarith
  exact hu (sub_eq_zero.mp ((Real.exp_eq_one_iff _).mp he))

lemma defect_ratio_pos (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    0 < defect U₁ U₂ (i-1) / defect U₁ U₂ i := by
  rcases hR with hl | hg
  · apply div_pos
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr (hl (i-1))))
    · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr (hl i)))
  · apply div_pos_of_neg_of_neg
    · exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr (hg (i-1))))
    · exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr (hg i)))

lemma L_log (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    L U₁ U₂ i = U₁ i + Real.log (defect U₁ U₂ (i-1)) - Real.log (defect U₁ U₂ i) := by
  change U₁ i + Real.log (defect U₁ U₂ (i-1) / defect U₁ U₂ i) = _
  rw [Real.log_div (defect_ne _ _ hR _) (defect_ne _ _ hR _)]
  ring

lemma sum_L (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) : ∑ i, L U₁ U₂ i = ∑ i, U₁ i := by
  simp_rw [L_log U₁ U₂ hR]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_prev (fun i => Real.log (defect U₁ U₂ i))]
  ring

lemma sum_ne_InR (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) : ∑ i, U₁ i ≠ ∑ i, U₂ i := by
  rcases hR with hl | hg
  · exact ne_of_lt (Finset.sum_lt_sum (fun i _ => (hl i).le) ⟨0, Finset.mem_univ _, hl 0⟩)
  · exact ne_of_gt (Finset.sum_lt_sum (fun i _ => (hg i).le) ⟨0, Finset.mem_univ _, hg 0⟩)

lemma sum_L_ne (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) :
    ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i := by
  rw [sum_L U₁ U₂ hR]
  exact sum_ne_InR U₁ U₂ hR

lemma exp_diff_L (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    Real.exp (diff (L U₁ U₂) U₂ i) = defect U₁ U₂ i /
      (Real.exp (U₁ i - U₂ i) * defect U₁ U₂ (i-1)) := by
  have ht : diff (L U₁ U₂) U₂ i = -(U₁ i - U₂ i) -
      Real.log (defect U₁ U₂ (i-1) / defect U₁ U₂ i) := by
    change U₂ i - (U₁ i + Real.log (defect U₁ U₂ (i-1) / defect U₁ U₂ i)) =
      -(U₁ i - U₂ i) - Real.log (defect U₁ U₂ (i-1) / defect U₁ U₂ i)
    ring
  rw [ht, Real.exp_sub, Real.exp_neg, Real.exp_log (defect_ratio_pos _ _ hR i)]
  field_simp [defect_ne _ _ hR i, defect_ne _ _ hR (i-1), Real.exp_ne_zero] <;> ring

noncomputable def candidate (U₁ U₂ : ZMod N → ℝ) (i : ZMod N) :=
  (Real.exp (∑ j, diff (L U₁ U₂) U₂ j) - 1) / defect U₁ U₂ (i-1)

lemma candidate_renewal (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    candidate U₁ U₂ i = Real.exp (diff (L U₁ U₂) U₂ i) *
      (1 + candidate U₁ U₂ (i+1) - Real.exp (∑ j, diff (L U₁ U₂) U₂ j)) := by
  rw [exp_diff_L U₁ U₂ hR i]
  simp only [candidate, add_sub_cancel_right]
  field_simp [defect_ne _ _ hR i, defect_ne _ _ hR (i-1), Real.exp_ne_zero]
  unfold defect
  ring

lemma mass_eq_candidate (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) (i : ZMod N) :
    mass (diff (L U₁ U₂) U₂) i = candidate U₁ U₂ i := by
  let Y := diff (L U₁ U₂) U₂
  have hs : (∑ j, Y j) ≠ 0 := sum_diff_ne (L U₁ U₂) U₂ (sum_L_ne _ _ hR)
  have hp : (∏ j : ZMod N, Real.exp (Y j)) ≠ 1 := by
    rw [← Real.exp_sum]
    exact fun h => hs ((Real.exp_eq_one_iff _).mp h)
  let D := fun j => mass Y j - candidate U₁ U₂ j
  have hd : ∀ j, D j = Real.exp (Y j) * D (j+1) := by
    intro j
    change mass Y j - candidate U₁ U₂ j =
      Real.exp (Y j) * (mass Y (j+1) - candidate U₁ U₂ (j+1))
    rw [mass_renewal Y j, candidate_renewal U₁ U₂ hR j]
    change Real.exp (Y j) * (1 + mass Y (j+1) - Real.exp (∑ r, Y r)) -
      Real.exp (Y j) * (1 + candidate U₁ U₂ (j+1) - Real.exp (∑ r, Y r)) = _
    ring
  have hz := cyclic_unique (fun j => Real.exp (Y j)) D hp hd i
  exact sub_eq_zero.mp hz

lemma inverse_TL (U₁ U₂ : ZMod N → ℝ) (hR : InR U₁ U₂) :
    T (L U₁ U₂) U₂ = U₁ := by
  have hs := sum_diff_ne (L U₁ U₂) U₂ (sum_L_ne _ _ hR)
  have hc : Real.exp (∑ j, diff (L U₁ U₂) U₂ j) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hs ((Real.exp_eq_one_iff _).mp h))
  ext i
  change L U₁ U₂ i + Real.log (mass (diff (L U₁ U₂) U₂) i /
    mass (diff (L U₁ U₂) U₂) (i+1)) = U₁ i
  rw [mass_eq_candidate U₁ U₂ hR i, mass_eq_candidate U₁ U₂ hR (i+1)]
  simp only [candidate, add_sub_cancel_right]
  have hr : ((Real.exp (∑ j, diff (L U₁ U₂) U₂ j) - 1) / defect U₁ U₂ (i-1)) /
      ((Real.exp (∑ j, diff (L U₁ U₂) U₂ j) - 1) / defect U₁ U₂ i) =
        defect U₁ U₂ i / defect U₁ U₂ (i-1) := by
    field_simp [hc, defect_ne _ _ hR i, defect_ne _ _ hR (i-1)]
  rw [hr, L_log U₁ U₂ hR i,
    Real.log_div (defect_ne _ _ hR i) (defect_ne _ _ hR (i-1))]
  ring

theorem full_target : ∀ (N : ℕ) [NeZero N],
    (∀ X₁ X₂ : ZMod N → ℝ, ∑ i, X₁ i ≠ ∑ i, X₂ i →
      InR (T X₁ X₂) X₂ ∧ ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁) ∧
    (∀ U₁ U₂ : ZMod N → ℝ, InR U₁ U₂ →
      ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧ ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁) := by
  intro N hN
  constructor
  · intro X₁ X₂ hn
    exact ⟨T_order X₁ X₂ hn, sum_T X₁ X₂, inverse_LT X₁ X₂ hn⟩
  · intro U₁ U₂ hR
    exact ⟨sum_L U₁ U₂ hR, sum_L_ne U₁ U₂ hR, inverse_TL U₁ U₂ hR⟩

end OwnPeriodic

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613.main := OwnPeriodic.full_target
