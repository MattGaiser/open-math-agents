import OMAStatements.S_mo_30976
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

open scoped Matrix BigOperators Pointwise

namespace D8Ellipsoid

variable {N : Type*} [Fintype N] [DecidableEq N]

noncomputable def form (S : Matrix N N ℝ) (x : N → ℝ) : ℝ := x ⬝ᵥ (S *ᵥ x)

lemma symmetry {S : Matrix N N ℝ} (hS : S.IsHermitian) (x y : N → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have ht : S.transpose = S := by simpa using hS.eq
  simpa only [ht] using Matrix.dotProduct_transpose_mulVec S x y

lemma self_pos {x : N → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (Matrix.dotProduct_star_self_pos_iff (v := x)).2 hx

lemma form_pos {S : Matrix N N ℝ} (hS : S.PosDef) {x : N → ℝ} (hx : x ≠ 0) :
    0 < form S x := by simpa [form] using hS.dotProduct_mulVec_pos hx

lemma weighted_CS {S : Matrix N N ℝ} (hS : S.PosDef) {a : N → ℝ} (ha : a ≠ 0)
    (x : N → ℝ) : (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ form S a * form S x := by
  let q := form S a
  let b := a ⬝ᵥ (S *ᵥ x)
  have hq : 0 < q := form_pos hS ha
  have hsym := symmetry hS.isHermitian x a
  have hnonneg := hS.posSemidef.dotProduct_mulVec_nonneg (q • x - b • a)
  have hexp : (q • x - b • a) ⬝ᵥ (S *ᵥ (q • x - b • a)) =
      q * (q * form S x - b ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    dsimp [q, b, form]
    ring
  have hn : 0 ≤ q * (q * form S x - b ^ 2) := by simpa only [star_trivial, hexp] using hnonneg
  have hb : 0 ≤ q * form S x - b ^ 2 := nonneg_of_mul_nonneg_right hn hq
  exact sub_nonneg.mp hb

lemma rank_quad {S : Matrix N N ℝ} (hS : S.IsHermitian) (a x : N → ℝ) :
    form (S * Matrix.vecMulVec a a * S) x = (a ⬝ᵥ (S *ᵥ x)) ^ 2 := by
  simp only [form, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec]
  rw [Matrix.mulVec_smul, dotProduct_smul]
  have hs := symmetry hS x a
  simp only [smul_eq_mul, op_smul_eq_smul]
  rw [hs]
  ring

lemma orthodiag {S : Matrix N N ℝ} (hS : S.IsHermitian) :
    ∃ U : Matrix N N ℝ, U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      S = U * Matrix.diagonal hS.eigenvalues * U.transpose := by
  let Q := hS.eigenvectorUnitary
  refine ⟨Q, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self Q
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self Q
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def, Q] using hS.spectral_theorem

lemma orth_norm (U : Matrix N N ℝ) (hU : U * U.transpose = 1) (x : N → ℝ) :
    (U.transpose *ᵥ x) ⬝ᵥ (U.transpose *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma spectral_bounds {S : Matrix N N ℝ} (hS : S.IsHermitian) (m M : ℝ)
    (hm : ∀ i, m ≤ hS.eigenvalues i) (hM : ∀ i, hS.eigenvalues i ≤ M) (x : N → ℝ) :
    m * (x ⬝ᵥ x) ≤ form S x ∧ form S x ≤ M * (x ⬝ᵥ x) := by
  obtain ⟨U, hUU, _, hdiag⟩ := orthodiag hS
  let w := U.transpose *ᵥ x
  have hn : w ⬝ᵥ w = x ⬝ᵥ x := orth_norm U hUU x
  have hform : form S x = ∑ i, hS.eigenvalues i * (w i) ^ 2 := by
    unfold form
    conv_lhs => rw [hdiag]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [w, Matrix.mulVec_diagonal, dotProduct, pow_two, mul_assoc, mul_left_comm, mul_comm]
  rw [hform, ← hn]
  simp only [dotProduct, ← Finset.mul_sum]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i), mul_nonneg (sub_nonneg.mpr (hm i)) (sq_nonneg (w i))]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i), mul_nonneg (sub_nonneg.mpr (hM i)) (sq_nonneg (w i))]

lemma eigen_bounds {S : Matrix N N ℝ} (hS : S.IsHermitian) (m M : ℝ)
    (hb : ∀ x : N → ℝ, m * (x ⬝ᵥ x) ≤ form S x ∧ form S x ≤ M * (x ⬝ᵥ x)) :
    ∀ i, m ≤ hS.eigenvalues i ∧ hS.eigenvalues i ≤ M := by
  obtain ⟨U, hUU, hUtU, hdiag⟩ := orthodiag hS
  intro i
  let e : N → ℝ := Pi.single i 1
  let x := U *ᵥ e
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hn : x ⬝ᵥ x = 1 := by
    have h := orth_norm U.transpose (by simpa using hUtU) e
    simpa [x, he] using h
  have hd : Matrix.diagonal hS.eigenvalues *ᵥ e = hS.eigenvalues i • e := by
    ext j
    by_cases hj : j = i
    · subst j; simp [e]
    · simp [e, Pi.single_apply, hj]
  have heig : S *ᵥ x = hS.eigenvalues i • x := by
    conv_lhs => rw [hdiag]
    dsimp [x]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec e U.transpose U,
      hUtU, Matrix.one_mulVec, hd, Matrix.mulVec_smul]
  have hh := hb x
  simpa [form, heig, dotProduct_smul, hn] using hh




noncomputable def cut (S : Matrix N N ℝ) (a : N → ℝ) (c α : ℝ) : Matrix N N ℝ :=
  c • (S - (α / form S a) • (S * Matrix.vecMulVec a a * S))

lemma cut_form {S : Matrix N N ℝ} (hS : S.IsHermitian) (a x : N → ℝ) (c α : ℝ) :
    form (cut S a c α) x = c * (form S x - α / form S a * (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
  simp only [cut, form, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
    dotProduct_sub, smul_eq_mul]
  change c * (form S x - α / form S a * form (S * Matrix.vecMulVec a a * S) x) = _
  rw [rank_quad hS]
  rfl

lemma cut_bounds {S : Matrix N N ℝ} (hS : S.PosDef) {a : N → ℝ} (ha : a ≠ 0)
    (c α : ℝ) (hc : 0 < c) (hα : 0 ≤ α) (hα1 : α < 1) :
    (cut S a c α).PosDef ∧ ∀ x : N → ℝ,
      (c * (1 - α)) * form S x ≤ form (cut S a c α) x ∧
      form (cut S a c α) x ≤ c * form S x := by
  have hq := form_pos hS ha
  have hbound (x : N → ℝ) :
      (c * (1 - α)) * form S x ≤ form (cut S a c α) x ∧
      form (cut S a c α) x ≤ c * form S x := by
    have hCS := weighted_CS hS ha x
    have hdiv : α / form S a * (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ α * form S x := by
      calc
        _ ≤ α / form S a * (form S a * form S x) :=
          mul_le_mul_of_nonneg_left hCS (div_nonneg hα hq.le)
        _ = α * form S x := by field_simp <;> ring
    have hn : 0 ≤ α / form S a * (a ⬝ᵥ (S *ᵥ x)) ^ 2 := by positivity
    rw [cut_form hS.isHermitian]
    constructor <;> nlinarith
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_, hbound⟩
  · have hST : S.transpose = S := by simpa using hS.isHermitian.eq
    have hRT : (S * Matrix.vecMulVec a a * S).transpose = S * Matrix.vecMulVec a a * S := by
      simp only [Matrix.transpose_mul, Matrix.transpose_vecMulVec, hST, Matrix.mul_assoc]
    change (cut S a c α).conjTranspose = cut S a c α
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [cut, Matrix.transpose_smul, Matrix.transpose_sub, hST, hRT]
  · intro x hx
    have hp := form_pos hS hx
    have hl := (hbound x).1
    have hg : 0 < c * (1 - α) := mul_pos hc (sub_pos.mpr hα1)
    change 0 < form (cut S a c α) x
    exact lt_of_lt_of_le (mul_pos hg hp) hl




noncomputable def lo (S : Matrix N N ℝ) := sInf (spectrum ℝ S)
noncomputable def hi (S : Matrix N N ℝ) := sSup (spectrum ℝ S)
noncomputable def cond (S : Matrix N N ℝ) := hi S / lo S

lemma extrema [Nonempty N] {S : Matrix N N ℝ} (hS : S.PosDef) :
    0 < lo S ∧ 0 ≤ hi S ∧ ∀ x, lo S * (x ⬝ᵥ x) ≤ form S x ∧ form S x ≤ hi S * (x ⬝ᵥ x) := by
  have hspec := hS.isHermitian.spectrum_real_eq_range_eigenvalues
  have hfin : (spectrum ℝ S).Finite := by rw [hspec]; exact Set.finite_range _
  have hne : (spectrum ℝ S).Nonempty := by rw [hspec]; exact Set.range_nonempty _
  have hlo : lo S ∈ spectrum ℝ S := hne.csInf_mem hfin
  have hhi : hi S ∈ spectrum ℝ S := hne.csSup_mem hfin
  rw [hspec] at hlo hhi
  obtain ⟨i, hi⟩ := hlo
  obtain ⟨j, hj⟩ := hhi
  refine ⟨by rw [← hi]; exact hS.eigenvalues_pos i, ?_, ?_⟩
  · rw [← hj]
    exact (hS.eigenvalues_pos j).le
  · exact spectral_bounds hS.isHermitian _ _
      (fun i => csInf_le hfin.bddBelow (hS.isHermitian.eigenvalues_mem_spectrum_real i))
      (fun i => le_csSup hfin.bddAbove (hS.isHermitian.eigenvalues_mem_spectrum_real i))

lemma extrema_of_forms [Nonempty N] {S : Matrix N N ℝ} (hS : S.IsHermitian) (m M : ℝ)
    (hb : ∀ x : N → ℝ, m * (x ⬝ᵥ x) ≤ form S x ∧ form S x ≤ M * (x ⬝ᵥ x)) :
    m ≤ lo S ∧ hi S ≤ M := by
  have heig := eigen_bounds hS m M hb
  have hspec := hS.spectrum_real_eq_range_eigenvalues
  have hne : (spectrum ℝ S).Nonempty := by rw [hspec]; exact Set.range_nonempty _
  constructor
  · apply le_csInf hne
    intro r hr
    obtain ⟨i, rfl⟩ := hspec ▸ hr
    exact (heig i).1
  · apply csSup_le hne
    intro r hr
    obtain ⟨i, rfl⟩ := hspec ▸ hr
    exact (heig i).2

lemma cut_cond [Nonempty N] {S : Matrix N N ℝ} (hS : S.PosDef) {a : N → ℝ} (ha : a ≠ 0)
    (c α : ℝ) (hc : 0 < c) (hα : 0 ≤ α) (hα1 : α < 1) :
    cond (cut S a c α) ≤ (1 / (1 - α)) * cond S := by
  obtain ⟨hT, hcut⟩ := cut_bounds hS ha c α hc hα hα1
  obtain ⟨hm, hM, hSform⟩ := extrema hS
  have hg : 0 < c * (1 - α) := mul_pos hc (sub_pos.mpr hα1)
  have hb : ∀ x : N → ℝ,
      (c * (1 - α) * lo S) * (x ⬝ᵥ x) ≤ form (cut S a c α) x ∧
      form (cut S a c α) x ≤ (c * hi S) * (x ⬝ᵥ x) := by
    intro x
    constructor
    · calc
        _ = (c * (1 - α)) * (lo S * (x ⬝ᵥ x)) := by ring
        _ ≤ (c * (1 - α)) * form S x := mul_le_mul_of_nonneg_left (hSform x).1 hg.le
        _ ≤ _ := (hcut x).1
    · calc
        _ ≤ c * form S x := (hcut x).2
        _ ≤ c * (hi S * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hSform x).2 hc.le
        _ = _ := by ring
  obtain ⟨hlo, hhi⟩ := extrema_of_forms hT.isHermitian _ _ hb
  have hmT : 0 < lo (cut S a c α) := (extrema hT).1
  unfold cond
  calc
    _ ≤ (c * hi S) / lo (cut S a c α) := div_le_div_of_nonneg_right hhi hmT.le
    _ ≤ (c * hi S) / (c * (1 - α) * lo S) :=
      div_le_div_of_nonneg_left (mul_nonneg hc.le hM) (mul_pos hg hm) hlo
    _ = (1 / (1 - α)) * (hi S / lo S) := by field_simp <;> ring




noncomputable def projection (a : N → ℝ) : Matrix N N ℝ :=
  (a ⬝ᵥ a)⁻¹ • Matrix.vecMulVec a a

lemma projection_idem {a : N → ℝ} (ha : a ≠ 0) : IsIdempotentElem (projection a) := by
  have hq := (self_pos ha).ne'
  change projection a * projection a = projection a
  simp only [projection, smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul]
  congr 1
  field_simp

lemma projection_trace {a : N → ℝ} (ha : a ≠ 0) : Matrix.trace (projection a) = 1 := by
  simp [projection, Matrix.trace_smul, Matrix.trace_vecMulVec, (self_pos ha).ne']

lemma idempotent_spectrum (P : Matrix N N ℝ) (hp : IsIdempotentElem P) (hp0 : P ≠ 0) (hp1 : P ≠ 1) :
    spectrum ℝ P = {0, 1} := by
  apply Set.Subset.antisymm (hp.spectrum_subset ℝ)
  intro r hr
  rcases Set.mem_insert_iff.mp hr with hr | hr
  · subst r
    apply (spectrum.zero_mem_iff ℝ).mpr
    intro hu
    exact hp1 ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hp)
  · have hr1 : r = 1 := Set.mem_singleton_iff.mp hr
    subst r
    rw [spectrum.mem_iff]
    simp only [map_one]
    intro hu
    have hpcomp : IsIdempotentElem (1 - P) := by
      change (1 - P) * (1 - P) = 1 - P
      calc
        _ = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hp.eq]; abel
    have heq := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hpcomp
    exact hp0 (sub_eq_self.mp heq)

lemma projection_spectrum {a : N → ℝ} (ha : a ≠ 0) (hN : 2 ≤ Fintype.card N) :
    spectrum ℝ (projection a) = {0, 1} := by
  apply idempotent_spectrum _ (projection_idem ha)
  · intro h
    have ht := projection_trace ha
    rw [h, Matrix.trace_zero] at ht
    norm_num at ht
  · intro h
    have ht := projection_trace ha
    rw [h, Matrix.trace_one] at ht
    have hn : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith

lemma affine_spectrum [Nonempty N] {P : Matrix N N ℝ} (hP : spectrum ℝ P = {0, 1}) (u w : ℝ) :
    spectrum ℝ (u • (1 : Matrix N N ℝ) + (w - u) • P) = {u, w} := by
  have hne : (spectrum ℝ P).Nonempty := by rw [hP]; exact Set.insert_nonempty _ _
  rw [← Algebra.algebraMap_eq_smul_one]
  rw [← spectrum.singleton_add_eq, spectrum.smul_eq_smul _ _ hne, hP]
  simp [Set.smul_set_insert, Set.smul_set_singleton, Set.singleton_add]
  ext r
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · left; ring
    · right; ring




noncomputable def c (n : ℕ) : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
noncomputable def alpha (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)
noncomputable def rate (n : ℕ) : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - 1)
noncomputable def gamma (n : ℕ) : ℝ := c n * (1 - alpha n)

lemma parameters {n : ℕ} (hn : 2 ≤ n) :
    0 < c n ∧ 0 ≤ alpha n ∧ alpha n < 1 ∧ 0 < rate n ∧
      0 < gamma n ∧ gamma n ≤ c n ∧ 1 / (1 - alpha n) = rate n ∧ c n / gamma n = rate n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c n := div_pos (by positivity) (by nlinarith)
  have ha : 0 ≤ alpha n := by unfold alpha; positivity
  have ha1 : alpha n < 1 := by unfold alpha; apply (div_lt_one (by positivity)).2; linarith
  have hb : 0 < 1 - alpha n := sub_pos.mpr ha1
  have hr : 0 < rate n := by unfold rate; apply div_pos (by positivity) (by linarith)
  have hg : 0 < gamma n := mul_pos hc hb
  have hrate : 1 / (1 - alpha n) = rate n := by
    unfold alpha rate
    field_simp
    <;> ring
  refine ⟨hc, ha, ha1, hr, hg, ?_, hrate, ?_⟩
  · unfold gamma
    nlinarith [mul_nonneg hc.le ha]
  · rw [← hrate]
    unfold gamma
    field_simp

noncomputable def update {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :=
  cut S a (c n) (alpha n)

noncomputable def shape {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : ℕ → Fin n → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => S
  | k + 1 => update (shape S a k) (a k)

lemma shape_upper {n : ℕ} (hn : 2 ≤ n) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) : ∀ k,
    (shape S a k).PosDef ∧ cond (shape S a k) ≤ rate n ^ k * cond S := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨hc, hα, hα1, hr, _, _, hrate, _⟩ := parameters hn
  intro k
  induction k with
  | zero => simpa [shape] using And.intro hS (le_refl (cond S))
  | succ k ih =>
      have hstep := cut_bounds ih.1 (ha k) _ _ hc hα hα1
      refine ⟨hstep.1, ?_⟩
      calc
        _ ≤ rate n * cond (shape S a k) := by
          simpa only [shape, update, hrate] using cut_cond ih.1 (ha k) _ _ hc hα hα1
        _ ≤ rate n * (rate n ^ k * cond S) := mul_le_mul_of_nonneg_left ih.2 hr.le
        _ = rate n ^ (k + 1) * cond S := by rw [pow_succ]; ring

lemma projection_mulVec {a : N → ℝ} (ha : a ≠ 0) : projection a *ᵥ a = a := by
  have hq := (self_pos ha).ne'
  simp only [projection, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [inv_mul_cancel₀ hq, one_smul]

lemma cut_affine {a : N → ℝ} (ha : a ≠ 0) (u w c α : ℝ) (hw : 0 < w) :
    cut (u • (1 : Matrix N N ℝ) + (w - u) • projection a) a c α =
      (c * u) • (1 : Matrix N N ℝ) + (c * (1 - α) * w - c * u) • projection a := by
  let S := u • (1 : Matrix N N ℝ) + (w - u) • projection a
  have hq := (self_pos ha).ne'
  have hST : S.transpose = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      projection, Matrix.transpose_vecMulVec]
  have hSa : S *ᵥ a = w • a := by
    simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, projection_mulVec ha]
    module
  have haS : a ᵥ* S = w • a := by rw [← Matrix.mulVec_transpose, hST, hSa]
  have hform : form S a = w * (a ⬝ᵥ a) := by simp only [form, hSa, dotProduct_smul, smul_eq_mul]
  have hR : S * Matrix.vecMulVec a a * S = w ^ 2 • Matrix.vecMulVec a a := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hSa, haS,
      Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    congr 1
    ring
  have hV : Matrix.vecMulVec a a = (a ⬝ᵥ a) • projection a := by
    simp only [projection, smul_smul, mul_inv_cancel₀ hq, one_smul]
  have hcoef : (α / (w * (a ⬝ᵥ a))) * (w ^ 2 * (a ⬝ᵥ a)) = α * w := by
    field_simp
    <;> ring
  change cut S a c α = _
  rw [cut, hform, hR, hV]
  simp only [smul_smul]
  rw [hcoef]
  dsimp [S]
  module




lemma shape_fixed {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) : ∀ k,
    shape (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => a) k =
      c n ^ k • (1 : Matrix (Fin n) (Fin n) ℝ) + (gamma n ^ k - c n ^ k) • projection a := by
  obtain ⟨hc, hα, hα1, hr, hg, hgc, hrate, hratio⟩ := parameters hn
  intro k
  induction k with
  | zero => simp [shape]
  | succ k ih =>
      change cut (shape 1 (fun _ => a) k) a (c n) (alpha n) = _
      rw [ih, cut_affine ha _ _ _ _ (pow_pos hg k), pow_succ, pow_succ]
      unfold gamma
      module

lemma fixed_cond {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) (k : ℕ) :
    cond (shape (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => a) k) = rate n ^ k := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨hc, hα, hα1, hr, hg, hgc, hrate, hratio⟩ := parameters hn
  have hpSpec : spectrum ℝ (projection a) = {0, 1} := projection_spectrum ha (by simpa using hn)
  have hpow : gamma n ^ k ≤ c n ^ k := pow_le_pow_left₀ hg.le hgc _
  unfold cond hi lo
  rw [shape_fixed hn ha k, affine_spectrum hpSpec, csSup_pair, csInf_pair,
    sup_eq_left.mpr hpow, inf_eq_right.mpr hpow, ← div_pow, hratio]

lemma whole : ∀ n : ℕ, 2 ≤ n →
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef → ∀ a : ℕ → Fin n → ℝ, (∀ k, a k ≠ 0) →
      ∀ k : ℕ, cond (shape S a k) ≤ rate n ^ k * cond S) ∧
    (∀ a : Fin n → ℝ, a ≠ 0 →
      ∀ k : ℕ, cond (shape 1 (fun _ => a) k) = rate n ^ k) := by
  intro n hn
  exact ⟨fun S hS a ha k => (shape_upper hn S hS a ha k).2,
    fun a ha k => fixed_cond hn ha k⟩

end D8Ellipsoid


namespace D8Ellipsoid

lemma source_shape {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : ℕ → Fin n → ℝ) (k : ℕ) :
    OMA.S_mo_30976.shape S a k = shape S a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [OMA.S_mo_30976.shape, shape, ih]
      rfl

lemma source_cond {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    OMA.S_mo_30976.condNum S = cond S := rfl

end D8Ellipsoid

-- Exact whole-root growth bound and fixed-normal sharpness.
theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  obtain ⟨upper, sharp⟩ := D8Ellipsoid.whole n hn
  constructor
  · intro S hS a ha k
    simpa only [D8Ellipsoid.source_shape, D8Ellipsoid.source_cond, D8Ellipsoid.rate] using
      upper S hS a ha k
  · intro a ha k
    simpa only [D8Ellipsoid.source_shape, D8Ellipsoid.source_cond, D8Ellipsoid.rate] using
      sharp a ha k
