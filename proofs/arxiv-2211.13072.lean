import OMAStatements.S_arxiv_2211_13072

/-!
A coefficient criterion for purely imaginary permanental roots.
Canonical statement: @marcusbuffett, PR #127740.
Source: Ranveer Singh and Hitesh Wankhede, A note on graphs with purely imaginary
per-spectrum, Applied Mathematics and Computation 475 (2024), 128754,
DOI 10.1016/j.amc.2024.128754 (refereed); arXiv:2211.13072.
Classical background: Melvyn B. Nathanson, The Hermite-Sylvester criterion for
real-rooted polynomials, Mathematical Gazette 105 (562) (2021),
DOI 10.1017/mag.2021.19 (refereed); arXiv:1911.01745.
The proof below is new code. Its general complex-polynomial argument interpolates
on the roots and their conjugates, then uses the permanent rotation identity.
This proves the exact coefficient criterion, not a structural graph classification.
-/
namespace HankelOwn
open Polynomial Finset
open scoped BigOperators ComplexConjugate
open OMA.S_arxiv_2211_13072

noncomputable def powerSum (s : Multiset ℂ) (k : ℕ) : ℂ :=
  (s.map fun z => z ^ k).sum

lemma aeval_psum {σ : Type*} [Fintype σ] (f : σ → ℂ) (k : ℕ) :
    MvPolynomial.aeval f (MvPolynomial.psum σ ℂ k) = powerSum (univ.val.map f) k := by
  simp [MvPolynomial.psum, powerSum, Multiset.map_map, Function.comp_def,
    Finset.sum_map_val]

lemma anti_range (k : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ j ∈ range k, f (j + 1) (k - j)) =
      ∑ a ∈ antidiagonal (k + 1) with a.1 ∈ Set.Ioo 0 (k + 1), f a.1 a.2 := by
  classical
  apply Finset.sum_bij (fun j _ => (j + 1, k - j))
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
    omega
  · intro i hi j hj hij
    have := congrArg Prod.fst hij
    simpa using this
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at hab
    refine ⟨a - 1, by simp only [mem_range]; omega, ?_⟩
    apply Prod.ext <;> simp only <;> omega
  · intro j hj
    rfl

lemma multiset_newton (s : Multiset ℂ) (k : ℕ) :
    powerSum s (k + 1) = - (k + 1 : ℂ) * ((-1 : ℂ) ^ (k + 1) * s.esymm (k + 1)) -
      ∑ j ∈ range k, ((-1 : ℂ) ^ (j + 1) * s.esymm (j + 1)) * powerSum s (k - j) := by
  classical
  let f : Fin s.toList.length → ℂ := s.toList.get
  have hf : (univ.val.map f) = s := by
    change (univ.val.map s.toList.get) = s
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have h := congrArg (MvPolynomial.aeval f)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin s.toList.length) ℂ (k + 1) (by omega))
  simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum, hf] at h
  rw [← anti_range k (fun a b => (-1 : ℂ) ^ a * s.esymm a * powerSum s b)] at h
  rw [h, pow_succ]
  push_cast
  ring

noncomputable def revCoeff (p : ℂ[X]) (j : ℕ) : ℂ :=
  if j ≤ p.natDegree then p.coeff (p.natDegree - j) else 0

lemma esymm_above (s : Multiset ℂ) (j : ℕ) (h : s.card < j) : s.esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty j h]
  simp

lemma revCoeff_roots (p : ℂ[X]) (hp : p.Monic) (j : ℕ) :
    revCoeff p j = (-1 : ℂ) ^ j * p.roots.esymm j := by
  classical
  have hc := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  by_cases hj : j ≤ p.natDegree
  · rw [revCoeff, if_pos hj]
    have he := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p)
      (Nat.sub_le p.natDegree j)
    rw [hp.leadingCoeff, one_mul, Nat.sub_sub_self hj] at he
    exact he
  · rw [revCoeff, if_neg hj, esymm_above _ _ (by omega), mul_zero]

lemma moment_succ (p : ℂ[X]) (k : ℕ) :
    moment p (k + 1) = -(k + 1 : ℂ) * revCoeff p (k + 1) -
      ∑ j ∈ range k, revCoeff p (j + 1) * moment p (k - j) := by
  rw [moment]
  congr 1
  · unfold revCoeff
    split_ifs <;> simp

lemma moment_powerSum (p : ℂ[X]) (hp : p.Monic) (k : ℕ) :
    moment p k = powerSum p.roots k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [moment, powerSum, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)]
    | succ k =>
      rw [moment_succ, multiset_newton, revCoeff_roots p hp]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [revCoeff_roots p hp, ih (k - j) (by omega)]

end HankelOwn
namespace HankelOwn
open Polynomial Finset
open scoped BigOperators ComplexConjugate
open OMA.S_arxiv_2211_13072

noncomputable def evalVec {m : ℕ} (v : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∑ i, v i * z ^ i.val

noncomputable def rootForm {m : ℕ} (s : Multiset ℂ) (v : Fin m → ℂ) : ℂ :=
  (s.map fun z => conj (evalVec v (conj z)) * evalVec v z).sum

lemma point_form {m : ℕ} (v : Fin m → ℂ) (z : ℂ) :
    (∑ i, ∑ j, conj (v i) * v j * z ^ (i.val + j.val)) =
      conj (evalVec v (conj z)) * evalVec v z := by
  simp only [evalVec, map_sum, map_mul, map_pow, starRingEnd_self_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

lemma sum_form {m : ℕ} (s : Multiset ℂ) (v : Fin m → ℂ) :
    (∑ i, ∑ j, conj (v i) * v j * powerSum s (i.val + j.val)) = rootForm s v := by
  induction s using Multiset.induction_on with
  | empty => simp [powerSum, rootForm]
  | @cons z s ih =>
    simp only [powerSum, Multiset.map_cons, Multiset.sum_cons, mul_add,
      Finset.sum_add_distrib, rootForm] at ih ⊢
    rw [ih, point_form]

lemma hankel_rootForm (p : ℂ[X]) (hp : p.Monic) {m : ℕ} (v : Fin m → ℂ) :
    hankelForm p v = rootForm p.roots v := by
  simp only [hankelForm, moment_powerSum p hp]
  exact sum_form _ _

lemma evalVec_coeff (p : ℂ[X]) {m : ℕ} (hd : p.degree < m) (z : ℂ) :
    evalVec (fun i : Fin m => p.coeff i.val) z = p.eval z := by
  rw [evalVec, Polynomial.sum_fin (fun i c => c * z ^ i) (by simp) hd,
    Polynomial.eval_eq_sum]

lemma rootForm_nonnegative {m : ℕ} (s : Multiset ℂ) (v : Fin m → ℂ)
    (hs : ∀ z ∈ s, z.im = 0) : NonnegativeReal (rootForm s v) := by
  induction s using Multiset.induction_on with
  | empty => simp [rootForm, NonnegativeReal]
  | @cons z s ih =>
    have hz : conj z = z := Complex.conj_eq_iff_im.mpr (hs z (by simp))
    have hrest := ih (fun a ha => hs a (by simp [ha]))
    have ht : conj (evalVec v (conj z)) * evalVec v z =
        (Complex.normSq (evalVec v z) : ℂ) := by
      rw [hz, Complex.normSq_eq_conj_mul_self]
    simp only [rootForm, Multiset.map_cons, Multiset.sum_cons] at hrest ⊢
    rw [ht]
    exact ⟨by simpa [NonnegativeReal] using hrest.1,
      by simpa only [Complex.add_re, Complex.ofReal_re] using
        add_nonneg (Complex.normSq_nonneg _) hrest.2⟩

lemma re_sum_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ((s.map f).sum).re = (s.map fun z => (f z).re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih => simp [ih]

lemma negative_rootForm (s : Multiset ℂ) (m : ℕ) (hd : 2 * s.card ≤ m)
    (w : ℂ) (hw : w ∈ s) (hn : w.im ≠ 0) :
    ∃ v : Fin m → ℂ, (rootForm s v).re < 0 := by
  classical
  let nodes := s.toFinset ∪ s.toFinset.image (fun z : ℂ => conj z)
  let f : ℂ → ℂ := fun z => if z = w then 1 else if z = conj w then -1 else 0
  let P : ℂ[X] := Lagrange.interpolate nodes id f
  have hdP : P.degree < m := by
    have h1 := Lagrange.degree_interpolate_lt f (Set.injOn_id (s := (nodes : Set ℂ)))
    have h2 : nodes.card ≤ m := by
      have := Finset.card_union_le s.toFinset (s.toFinset.image (fun z : ℂ => conj z))
      have := Finset.card_image_le (s := s.toFinset) (f := fun z : ℂ => conj z)
      have := Multiset.toFinset_card_le s
      change (s.toFinset ∪ s.toFinset.image (fun z : ℂ => conj z)).card ≤ m
      omega
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  have hP (z : ℂ) (hz : z ∈ nodes) : P.eval z = f z :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
  have hwN : w ∈ nodes := by simp [nodes, hw]
  have hcwN : conj w ∈ nodes := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨w, by simpa using hw, rfl⟩
  have hcw : conj w ≠ w := fun h => hn (Complex.conj_eq_iff_im.mp h)
  have hwc : w ≠ conj w := Ne.symm hcw
  let v : Fin m → ℂ := fun i => P.coeff i.val
  have hv (z : ℂ) : evalVec v z = P.eval z := evalVec_coeff P hdP z
  have hterm (z : ℂ) (hz : z ∈ s) :
      (conj (evalVec v (conj z)) * evalVec v z).re ≤ 0 := by
    rw [hv, hv]
    by_cases hzw : z = w
    · subst z
      simp [hP _ hwN, hP _ hcwN, f, hcw, hwc]
    · by_cases hzc : z = conj w
      · subst z
        simp [hP _ hwN, hP _ hcwN, f, hcw, hwc]
      · rw [hP z (by simp [nodes, hz])]
        simp [f, hzw, hzc]
  have hstrict : (conj (evalVec v (conj w)) * evalVec v w).re < 0 := by
    rw [hv, hv]
    simp [hP _ hwN, hP _ hcwN, f, hcw, hwc]
  refine ⟨v, ?_⟩
  rw [rootForm, re_sum_map]
  have h := Multiset.sum_lt_sum hterm ⟨w, hw, hstrict⟩
  simpa using h

lemma hermite_criterion (p : ℂ[X]) (hp : p.Monic) (m : ℕ)
    (hd : 2 * p.natDegree ≤ m) :
    (∀ z : ℂ, p.IsRoot z → z.im = 0) ↔
      ∀ v : Fin m → ℂ, NonnegativeReal (hankelForm p v) := by
  constructor
  · intro h v
    rw [hankel_rootForm p hp]
    exact rootForm_nonnegative _ _ (fun z hz => h z ((Polynomial.mem_roots hp.ne_zero).mp hz))
  · intro h z hz
    by_contra hn
    have hc := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
    obtain ⟨v, hv⟩ := negative_rootForm p.roots m (by omega) z
      ((Polynomial.mem_roots hp.ne_zero).mpr hz) hn
    have hh := (h v).2
    rw [hankel_rootForm p hp] at hh
    exact (not_lt_of_ge hh) hv

end HankelOwn
namespace HankelOwn
open Polynomial Finset
open scoped BigOperators ComplexConjugate
open OMA.S_arxiv_2211_13072

noncomputable def term {n : ℕ} (c : Fin n → Fin n → ℂ) (s : Equiv.Perm (Fin n)) : ℂ[X] :=
  ∏ i, if s i = i then X else C (c (s i) i)

noncomputable def perPoly {n : ℕ} (c : Fin n → Fin n → ℂ) : ℂ[X] :=
  ∑ s : Equiv.Perm (Fin n), term c s

lemma term_nd_le {n : ℕ} (c : Fin n → Fin n → ℂ) (s : Equiv.Perm (Fin n)) :
    (term c s).natDegree ≤ ∑ i, if s i = i then 1 else 0 := by
  unfold term
  refine le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum (fun i hi => ?_))
  split_ifs <;> simp

lemma term_degree_lt {n : ℕ} (c : Fin n → Fin n → ℂ) (s : Equiv.Perm (Fin n))
    (hs : s ≠ 1) : (term c s).degree < n := by
  have hm : ∃ i, s i ≠ i := by
    by_contra h
    push_neg at h
    apply hs
    apply Equiv.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hm
  have hb : (∑ j : Fin n, if s j = j then 1 else 0) < n := by
    have h := Finset.sum_lt_sum (s := univ) (f := fun j : Fin n => if s j = j then 1 else 0)
      (g := fun _ => 1) (by intro j hj; split_ifs <;> omega)
      ⟨i, mem_univ _, by simp [hi]⟩
    simpa using h
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree
    (by exact_mod_cast lt_of_le_of_lt (term_nd_le c s) hb)

lemma perPoly_monic_degree {n : ℕ} (c : Fin n → Fin n → ℂ) :
    (perPoly c).Monic ∧ (perPoly c).natDegree = n := by
  classical
  have hid : term c (1 : Equiv.Perm (Fin n)) = X ^ n := by
    simp [term]
  have he : perPoly c = X ^ n +
      ∑ s ∈ univ.erase (1 : Equiv.Perm (Fin n)), term c s := by
    rw [perPoly, ← Finset.add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin n))), hid]
  have hd : (∑ s ∈ univ.erase (1 : Equiv.Perm (Fin n)), term c s).degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      (fun s hs => term_degree_lt c s (Finset.mem_erase.mp hs).1)
  rw [he]
  exact ⟨Polynomial.monic_X_pow_add hd,
    by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hd)]; simp⟩

noncomputable def graphOff {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → Fin n → ℂ := by
  classical
  exact fun i j => if G.Adj i j then Complex.I else 0

lemma rotated_perPoly {n : ℕ} (G : SimpleGraph (Fin n)) :
    rotated G = perPoly (graphOff G) := by
  classical
  unfold rotated perPoly term graphOff
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp_all

lemma rotated_monic_degree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (rotated G).Monic ∧ (rotated G).natDegree = n := by
  rw [rotated_perPoly]
  exact perPoly_monic_degree _

lemma entry_eval (P Q : Prop) [Decidable P] [Decidable Q] (a z : ℂ) :
    ((if P then X else if Q then C a else 0) : ℂ[X]).eval z =
      if P then z else if Q then a else 0 := by
  split_ifs <;> simp

lemma rotate_eval {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℂ) :
    (permanental G).eval (Complex.I * z) = Complex.I ^ n * (rotated G).eval z := by
  classical
  unfold permanental rotated
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_prod, entry_eval]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    _ = ∏ i : Fin n, Complex.I * (if s i = i then z else
        if G.Adj (s i) i then Complex.I else 0) := by
      apply Finset.prod_congr rfl
      intro i hi
      split_ifs <;> simp_all
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma root_rotation {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ z : ℂ, (permanental G).IsRoot z → z.re = 0) ↔
      (∀ z : ℂ, (rotated G).IsRoot z → z.im = 0) := by
  constructor
  · intro h z hz
    have hroot : (permanental G).IsRoot (Complex.I * z) := by
      change (permanental G).eval (Complex.I * z) = 0
      rw [rotate_eval]
      change (rotated G).eval z = 0 at hz
      rw [hz, mul_zero]
    have hh := h (Complex.I * z) hroot
    simpa [Complex.mul_re] using hh
  · intro h z hz
    let w : ℂ := -Complex.I * z
    have hw : Complex.I * w = z := by
      dsimp [w]
      rw [← mul_assoc]
      simp
    have he := rotate_eval G w
    change (permanental G).eval z = 0 at hz
    rw [hw, hz] at he
    have hr : (rotated G).IsRoot w :=
      (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
    have hh := h w hr
    simpa [w, Complex.mul_im] using hh

end HankelOwn

namespace HankelOwn
lemma full_target : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ z : ℂ, (OMA.S_arxiv_2211_13072.permanental G).IsRoot z → z.re = 0) ↔
    ∀ v : Fin (2 * n) → ℂ, OMA.S_arxiv_2211_13072.NonnegativeReal
      (OMA.S_arxiv_2211_13072.hankelForm (OMA.S_arxiv_2211_13072.rotated G) v) := by
  intro n G
  have hd := rotated_monic_degree G
  exact (root_rotation G).trans (hermite_criterion _ hd.1 (2 * n) (by rw [hd.2]))
end HankelOwn

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_13072.main := HankelOwn.full_target
