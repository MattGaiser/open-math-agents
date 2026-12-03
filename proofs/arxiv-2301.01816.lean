import OMAStatements.S_arxiv_2301_01816

/-!
Whole-root disproof for the canonical pure-crossing positivity instance.
Source: Malte Gerhold and Philipp Varso, Towards a classification of multi-faced
independences: a combinatorial approach, arXiv2301.01816v3, Definitions6.1/6.9,
Eq7, Theorem7.8, Section8. Refereed Algebraic Combinatorics7(3)(2024)679–711,
DOI10.5802/alco.356, https://alco.centre-mersenne.org/articles/10.5802/alco.356/.
Uses: @marcusbuffett#102264, unchanged canonical statement; generic Mathlib
complex norm-square and ring-homomorphism lemmas. All new proof code authored
here, no external same-target Lean proof copied. Both marginals are the same
centered involution on both faces. An exact three-word Gram certificate gives
quadratic value -2. No assertion about the other three products is made.
-/

namespace OwnIndependences
open OMA.S_arxiv_2301_01816
open scoped BigOperators

def intMoment {A : Type} (w : List A) : ℤ := if w.length % 2 = 0 then 1 else 0

def marginal {A : Type} (w : List A) : ℂ := (intMoment w : ℂ)

lemma marginal_formula {A : Type} (w : List A) :
    marginal w = (1 + (-1 : ℂ) ^ w.length) / 2 := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even w.length
  · simp [marginal, intMoment, h, (Nat.even_iff).mp h]
  · simp [marginal, intMoment, h, show w.length % 2 ≠ 0 from fun hh => h ((Nat.even_iff).mpr hh)]

lemma quadratic_marginal {A : Type} {n : ℕ} (w : Fin n → List A) (c : Fin n → ℂ) :
    quadratic marginal w c =
      (star (∑ i, c i) * (∑ i, c i) +
       star (∑ i, c i * (-1 : ℂ) ^ (w i).length) *
        (∑ i, c i * (-1 : ℂ) ^ (w i).length)) / 2 := by
  calc
    quadratic marginal w c =
        ∑ i, ∑ j, (star (c i) * c j +
          star (c i * (-1 : ℂ) ^ (w i).length) *
            (c j * (-1 : ℂ) ^ (w j).length)) / 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [marginal_formula]
      simp only [List.length_append, List.length_reverse, pow_add, star_mul, star_pow,
        star_neg, star_one]
      ring
    _ = _ := by
      simp only [star_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
      simp only [← Finset.sum_div, Finset.sum_add_distrib]

lemma marginal_positive {A : Type} : Positive (marginal (A := A)) := by
  refine ⟨by norm_num [marginal, intMoment], ?_⟩
  intro n w c
  rw [quadratic_marginal]
  simp only [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
  constructor
  · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
    exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)
  · simp

lemma map_cumulant {R S : Type} [CommRing R] [CommRing S] {k : ℕ}
    (f : R →+* S) (kind : Kind) (moment : List (Letter k) → R)
    (n : ℕ) (w : List (Letter k)) :
    f (cumulant kind moment n w) = cumulant kind (fun s => f (moment s)) n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [cumulant, map_sub, map_list_sum, map_list_prod, List.map_map,
      Function.comp_def, ih]

lemma map_mixed {R S : Type} [CommRing R] [CommRing S] {k : ℕ}
    (f : R →+* S) (kind : Kind) (moment : Bool → List (Letter k) → R)
    (w : List (ProductLetter k)) :
    f (mixedMoment kind moment w) =
      mixedMoment kind (fun b s => f (moment b s)) w := by
  simp only [mixedMoment, map_list_sum, map_list_prod, List.map_map,
    Function.comp_def, map_cumulant]

def a : ProductLetter 1 := (false, false, 0)
def aa : ProductLetter 1 := (false, true, 0)
def b : ProductLetter 1 := (true, false, 0)
def bb : ProductLetter 1 := (true, true, 0)
def words : Fin 3 → List (ProductLetter 1) := ![[a,b,a], [aa,bb,a], [b]]
def gram (i j : Fin 3) : ℤ := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
def gram_certificate : ∀ i j : Fin 3,
    mixedMoment .pureCrossing (fun _ => intMoment) ((words i).reverse ++ words j) = gram i j := by
  decide +kernel

def coefficients : Fin 3 → ℂ := ![1,1,-2]

lemma mixed_gram (i j : Fin 3) :
    mixedMoment .pureCrossing (fun _ => marginal) ((words i).reverse ++ words j) =
      (gram i j : ℂ) := by
  calc
    _ = (Int.castRingHom ℂ) (mixedMoment .pureCrossing (fun _ => intMoment)
        ((words i).reverse ++ words j)) :=
      (map_mixed (Int.castRingHom ℂ) .pureCrossing (fun _ => intMoment) _).symm
    _ = _ := congrArg (Int.castRingHom ℂ) (gram_certificate i j)

lemma gram_table : ∀ i j : Fin 3, gram i j =
    (![![1,0,1], ![0,1,1], ![1,1,1]] : Fin 3 → Fin 3 → ℤ) i j := by
  decide +kernel

set_option maxRecDepth 4000 in
lemma quadratic_negative :
    quadratic (mixedMoment .pureCrossing (fun _ => marginal)) words coefficients = -2 := by
  simp only [quadratic, mixed_gram, gram_table]
  norm_num [Fin.sum_univ_succ, coefficients, Complex.star_def, Complex.conj_ofNat]


theorem full_disproof : ¬ (∀ (kind : Kind) (k : ℕ) (moment : Bool → List (Letter k) → ℂ),
    (∀ b, Positive (moment b)) → Positive (mixedMoment kind moment)) := by
  intro h
  have hn := (h .pureCrossing 1 (fun _ => marginal) (fun _ => marginal_positive)).2 3 words coefficients
  rw [quadratic_negative] at hn
  norm_num at hn

end OwnIndependences

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_01816.main) := OwnIndependences.full_disproof
