import OMAStatements.S_mo_92082
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.WellFounded
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

open scoped BigOperators

namespace D8Faces

noncomputable def active {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (p : Fin m → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => dotProduct (a i) p = b i)

def P {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, dotProduct (a i) x ≤ b i}

lemma mem_active {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (p : Fin m → ℝ) (i : Fin n) :
    i ∈ active a b p ↔ dotProduct (a i) p = b i := by
  classical
  simp [active]

lemma P_convex {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ) : Convex ℝ (P a b) := by
  intro x hx y hy u v hu hv huv i
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx i) hu
  have h2 := mul_le_mul_of_nonneg_left (hy i) hv
  have hb : u * b i + v * b i = b i := by rw [← add_mul, huv, one_mul]
  linarith

lemma minimal_point {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    {F : Set (Fin m → ℝ)} (hF : F.Nonempty) (hconv : Convex ℝ F) (hsub : F ⊆ P a b) :
    ∃ p ∈ F, ∀ y ∈ F, ∀ i ∈ active a b p, dotProduct (a i) y = b i := by
  classical
  obtain ⟨p, hp, hmin⟩ := (measure (fun p => (active a b p).card)).wf.has_min F hF
  refine ⟨p, hp, ?_⟩
  intro y hy i hip
  let z : Fin m → ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • y
  have hzF : z ∈ F := hconv hp hy (by norm_num) (by norm_num) (by norm_num)
  have hmid (j : Fin n) : dotProduct (a j) z = (dotProduct (a j) p + dotProduct (a j) y) / 2 := by
    dsimp [z]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have haz : active a b z ⊆ active a b p := by
    intro j hj
    rw [mem_active] at hj ⊢
    have hpp := hsub hp j
    have hyy := hsub hy j
    rw [hmid] at hj
    linarith
  have hcard : (active a b p).card ≤ (active a b z).card := Nat.le_of_not_gt (hmin z hzF)
  have heq : active a b z = active a b p := Finset.eq_of_subset_of_card_le haz hcard
  have hzi : i ∈ active a b z := by rw [heq]; exact hip
  rw [mem_active, hmid] at hzi
  have hpi := (mem_active a b p i).mp hip
  linarith

lemma extend_point {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (p x : Fin m → ℝ) (hp : p ∈ P a b) (hx : x ∈ P a b)
    (heq : ∀ i ∈ active a b p, dotProduct (a i) x = b i) :
    ∃ z ∈ P a b, p ∈ openSegment ℝ x z := by
  classical
  let v : Fin m → ℝ := p - x
  let delta : Option (Fin n) → ℝ := fun j => match j with
    | none => 1
    | some i => if dotProduct (a i) p = b i then 1
      else (b i - dotProduct (a i) p) / (|dotProduct (a i) v| + 1)
  have hd : ∀ j, 0 < delta j := by
    intro j
    cases j with
    | none => norm_num [delta]
    | some i =>
      dsimp [delta]
      split_ifs with h
      · norm_num
      · apply div_pos
        · have := hp i; exact sub_pos.mpr (lt_of_le_of_ne this h)
        · positivity
  let t := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Option (Fin n))).Nonempty) delta
  have ht : 0 < t := (Finset.lt_inf'_iff _).mpr (fun j _ => hd j)
  have ht_le (i : Fin n) : t ≤ delta (some i) := Finset.inf'_le _ (Finset.mem_univ (some i))
  let z : Fin m → ℝ := p + t • v
  have hz : z ∈ P a b := by
    intro i
    have hlin : dotProduct (a i) z = dotProduct (a i) p + t * dotProduct (a i) v := by
      simp [z, dotProduct_add, dotProduct_smul]
    rw [hlin]
    by_cases hi : dotProduct (a i) p = b i
    · have hxi := heq i ((mem_active a b p i).mpr hi)
      have hv : dotProduct (a i) v = 0 := by simp [v, dotProduct_sub, hi, hxi]
      rw [hv, mul_zero, add_zero, hi]
    · have htl := ht_le i
      simp only [delta, if_neg hi] at htl
      have habs : 0 < |dotProduct (a i) v| + 1 := by positivity
      have hmul := (le_div_iff₀ habs).mp htl
      have hq := le_abs_self (dotProduct (a i) v)
      have hmulq := mul_le_mul_of_nonneg_left hq ht.le
      nlinarith
  refine ⟨z, hz, ?_⟩
  apply mem_openSegment_iff_div.mpr
  refine ⟨t, 1, ht, by norm_num, ?_⟩
  ext j
  dsimp [z, v]
  field_simp
  <;> ring




lemma section_face {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (I : Finset (Fin n)) :
    Convex ℝ {x ∈ P a b | ∀ i ∈ I, dotProduct (a i) x = b i} ∧
      IsExtreme ℝ (P a b) {x ∈ P a b | ∀ i ∈ I, dotProduct (a i) x = b i} := by
  constructor
  · intro x hx y hy u v hu hv huv
    refine ⟨P_convex a b hx.1 hy.1 hu hv huv, ?_⟩
    intro i hi
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hx.2 i hi, hy.2 i hi]
    rw [← add_mul, huv, one_mul]
  · refine ⟨fun x hx => hx.1, ?_⟩
    intro x hx y hy z hz hseg
    rcases hseg with ⟨u, v, hu, hv, huv, hzeq⟩
    refine ⟨hx, ?_⟩
    intro i hi
    have hzi := hz.2 i hi
    rw [← hzeq] at hzi
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hzi
    have hxx := hx i
    have hyy := hy i
    have hb : u * b i + v * b i = b i := by rw [← add_mul, huv, one_mul]
    have hn := mul_nonneg hv.le (sub_nonneg.mpr hyy)
    nlinarith

lemma whole_general {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ) (F : Set (Fin m → ℝ)) :
    (Convex ℝ F ∧ IsExtreme ℝ (P a b) F) ↔
      F = ∅ ∨ ∃ I : Finset (Fin n), F = {x ∈ P a b | ∀ i ∈ I, dotProduct (a i) x = b i} := by
  constructor
  · rintro ⟨hconv, hext⟩
    by_cases hF : F.Nonempty
    · obtain ⟨p, hp, hprop⟩ := minimal_point a b hF hconv hext.subset
      right
      refine ⟨active a b p, Set.Subset.antisymm ?_ ?_⟩
      · intro x hx
        exact ⟨hext.subset hx, hprop x hx⟩
      · rintro x ⟨hxP, hx⟩
        obtain ⟨z, hzP, hseg⟩ := extend_point a b p x (hext.subset hp) hxP hx
        exact hext.left_mem_of_mem_openSegment hxP hzP hp hseg
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hF)
  · rintro (rfl | ⟨I, rfl⟩)
    · refine ⟨convex_empty, ?_⟩
      exact ⟨Set.empty_subset _, fun x hx y hy z hz => False.elim hz⟩
    · exact section_face a b I

end D8Faces


theorem OMA.solution : type_of% @OMA.S_mo_92082.main := by
  intro m n k a _ _ _ _ F
  exact D8Faces.whole_general a (OMA.S_mo_92082.bound k) F
