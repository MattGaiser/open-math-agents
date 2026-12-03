import OMAStatements.S_arxiv_2605_30823

/-!
Whole-root proof of the affine-hyperplane quadratic minimization LemmaA.1.
Source: Ruosi Chen, Huaiyu Jian, Xushan Tu, Xingchen Zhou, Regularity for convex
viscosity solutions of sigma2 Equation, arXiv2605.30823v1/v2, AppendixA,
https://arxiv.org/abs/2605.30823. Preprint; no refereed final publication verified.
Uses: @ceejcake#138662 for the unchanged canonical statement; generic Mathlib
positive definite matrix, discriminant, square root and ordered-field lemmas.
All new argument/code authored here. Direct inverse representers and tangent
bilinear-form bounds replace the source proof's matrix square-root reduction.
This proves the entire optimization lemma, not the PDE regularity theorem.
-/

namespace OwnMinQuadratic
open Matrix OMA.S_arxiv_2605_30823
open scoped BigOperators
variable {n : ℕ}

def bil (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ A *ᵥ y

@[simp] lemma bil_add_left (A : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    bil A (x + y) z = bil A x z + bil A y z := by simp [bil, add_dotProduct]
@[simp] lemma bil_add_right (A : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    bil A x (y + z) = bil A x y + bil A x z := by simp [bil, Matrix.mulVec_add, dotProduct_add]
@[simp] lemma bil_sub_left (A : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    bil A (x - y) z = bil A x z - bil A y z := by simp [bil, sub_dotProduct]
@[simp] lemma bil_sub_right (A : Matrix (Fin n) (Fin n) ℝ) (x y z : Fin n → ℝ) :
    bil A x (y - z) = bil A x y - bil A x z := by simp [bil, Matrix.mulVec_sub, dotProduct_sub]
@[simp] lemma bil_smul_left (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x y : Fin n → ℝ) :
    bil A (t • x) y = t * bil A x y := by simp [bil, smul_dotProduct]
@[simp] lemma bil_smul_right (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x y : Fin n → ℝ) :
    bil A x (t • y) = t * bil A x y := by simp [bil, Matrix.mulVec_smul, dotProduct_smul]

lemma bil_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (x y : Fin n → ℝ) :
    bil A x y = bil A y x := by
  have hs : Aᵀ = A := by simpa using hA.isHermitian.eq
  simpa only [hs, bil] using Matrix.dotProduct_transpose_mulVec A x y

lemma bil_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (x : Fin n → ℝ) :
    0 ≤ bil A x x := by
  simpa only [bil, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg x

lemma bil_inv_left {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (x y : Fin n → ℝ) :
    bil A (A⁻¹ *ᵥ x) y = x ⬝ᵥ y := by
  rw [bil_symm hA, bil, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit), Matrix.one_mulVec,
    dotProduct_comm]

lemma inv_dot_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {d : Fin n → ℝ} (hd : d ≠ 0) : 0 < d ⬝ᵥ A⁻¹ *ᵥ d := by
  simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hd

lemma schwarz {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (u z : Fin n → ℝ) :
    (bil A u z) ^ 2 ≤ bil A u u * bil A z z := by
  have hh : ∀ t : ℝ, 0 ≤ bil A u u * (t * t) + (-2 * bil A u z) * t + bil A z z := by
    intro t
    have hp := bil_nonneg hA (z - t • u)
    simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right] at hp
    rw [bil_symm hA z u] at hp
    nlinarith
  have hd := discrim_le_zero hh
  simp only [discrim] at hd
  nlinarith

lemma leading_nonneg {a b c l : ℝ} (h : ∀ t : ℝ, l ≤ a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra! ha
  have hc : 0 ≤ c - l := by have h0 := h 0; norm_num at h0; linarith
  have had : 0 < -a := neg_pos.mpr ha
  let t := Real.sqrt ((c - l) / (-a) + 1)
  have ht : t ^ 2 = (c - l) / (-a) + 1 := Real.sq_sqrt (by positivity)
  have hta : a * t ^ 2 = l - c + a := by
    rw [ht]
    field_simp [ha.ne]
    ring
  have hp := h t
  have hm := h (-t)
  nlinarith

lemma linear_zero {b c l : ℝ} (h : ∀ t : ℝ, l ≤ b * t + c) : b = 0 := by
  have hd := discrim_le_zero (a := (0 : ℝ)) (b := b) (c := c - l) (fun t => by
    have ht := h t
    nlinarith)
  simp only [discrim, mul_zero, zero_mul, sub_zero] at hd
  nlinarith [sq_nonneg b]


noncomputable def alpha (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) := b ⬝ᵥ A⁻¹ *ᵥ b
noncomputable def beta (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) := b ⬝ᵥ A⁻¹ *ᵥ d
noncomputable def gamma (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) := d ⬝ᵥ A⁻¹ *ᵥ d
noncomputable def eta (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) :=
  1 - alpha A b + beta A b d ^ 2 / gamma A d
noncomputable def delta (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) := 1 - eta A b d
noncomputable def dir (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) :=
  A⁻¹ *ᵥ b - (beta A b d / gamma A d) • (A⁻¹ *ᵥ d)
noncomputable def base (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (c : ℝ) :=
  (c / gamma A d) • (A⁻¹ *ᵥ d)
noncomputable def offset (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) (c : ℝ) :=
  beta A b d * c / gamma A d

lemma gamma_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {d : Fin n → ℝ} (hd : d ≠ 0) : 0 < gamma A d := inv_dot_pos hA hd

lemma d_inv_b {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b d : Fin n → ℝ) :
    d ⬝ᵥ A⁻¹ *ᵥ b = beta A b d := by
  calc
    _ = bil A (A⁻¹ *ᵥ d) (A⁻¹ *ᵥ b) := (bil_inv_left hA d _).symm
    _ = bil A (A⁻¹ *ᵥ b) (A⁻¹ *ᵥ d) := bil_symm hA _ _
    _ = _ := bil_inv_left hA b _

lemma d_dir {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : d ≠ 0) : d ⬝ᵥ dir A b d = 0 := by
  have hg := (gamma_pos hA hd).ne'
  simp only [dir, dotProduct_sub, dotProduct_smul, smul_eq_mul, d_inv_b hA]
  change beta A b d - beta A b d / gamma A d * gamma A d = 0
  rw [div_mul_cancel₀ _ hg]
  ring

lemma b_dir (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) :
    b ⬝ᵥ dir A b d = delta A b d := by
  simp only [dir, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  unfold delta eta alpha beta
  ring

lemma bil_dir_left {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b d z : Fin n → ℝ) :
    bil A (dir A b d) z = b ⬝ᵥ z - beta A b d / gamma A d * (d ⬝ᵥ z) := by
  simp only [dir, bil_sub_left, bil_smul_left, bil_inv_left hA]

lemma bil_dir_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : d ≠ 0) :
    bil A (dir A b d) (dir A b d) = delta A b d := by
  rw [bil_dir_left hA, d_dir hA b hd, mul_zero, sub_zero, b_dir]

lemma delta_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : d ≠ 0) : 0 ≤ delta A b d := by
  rw [← bil_dir_self hA b hd]
  exact bil_nonneg hA _

lemma bil_base_left {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (d z : Fin n → ℝ) (c : ℝ) : bil A (base A d c) z = c / gamma A d * (d ⬝ᵥ z) := by
  simp only [base, bil_smul_left, bil_inv_left hA]

lemma base_feasible {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) : d ⬝ᵥ base A d c = c := by
  have hg := (gamma_pos hA hd).ne'
  simp only [base, dotProduct_smul, smul_eq_mul]
  change c / gamma A d * gamma A d = c
  exact div_mul_cancel₀ _ hg

lemma b_base (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) (c : ℝ) :
    b ⬝ᵥ base A d c = offset A b d c := by
  simp only [base, offset, dotProduct_smul, smul_eq_mul]
  change c / gamma A d * beta A b d = beta A b d * c / gamma A d
  ring

lemma q_eq (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    q A b x = bil A x x - (b ⬝ᵥ x) ^ 2 := rfl

lemma q_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b x y : Fin n → ℝ) :
    q A b (x + y) = q A b x + q A b y +
      2 * (bil A x y - (b ⬝ᵥ x) * (b ⬝ᵥ y)) := by
  simp only [q_eq, bil_add_left, bil_add_right, dotProduct_add]
  rw [bil_symm hA y x]
  ring

lemma q_smul (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) (t : ℝ) :
    q A b (t • x) = t ^ 2 * q A b x := by
  simp only [q_eq, bil_smul_left, bil_smul_right, dotProduct_smul, smul_eq_mul]
  ring

lemma q_dir {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) :
    q A b (dir A b d) = delta A b d * eta A b d := by
  rw [q_eq, bil_dir_self hA b hd, b_dir]
  unfold delta
  ring

lemma q_base {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) :
    q A b (base A d c) = c ^ 2 / gamma A d - offset A b d c ^ 2 := by
  rw [q_eq, bil_base_left hA, base_feasible hA hd, b_base]
  ring

lemma line_feasible {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c t : ℝ) :
    d ⬝ᵥ (base A d c + t • dir A b d) = c := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, base_feasible hA hd,
    d_dir hA b hd, mul_zero, add_zero]

lemma q_line {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c t : ℝ) :
    q A b (base A d c + t • dir A b d) =
      (delta A b d * eta A b d) * t ^ 2 + (-2 * offset A b d c * delta A b d) * t +
        (c ^ 2 / gamma A d - offset A b d c ^ 2) := by
  rw [q_add hA, q_base hA b hd, q_smul, q_dir hA b hd]
  simp only [bil_smul_right, bil_base_left hA, d_dir hA b hd,
    mul_zero, dotProduct_smul, smul_eq_mul, b_dir, b_base]
  ring

lemma tangent_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0)
    (z : Fin n → ℝ) (hz : d ⬝ᵥ z = 0) :
    eta A b d * bil A z z ≤ q A b z := by
  have hc := schwarz hA (dir A b d) z
  rw [bil_dir_self hA b hd, bil_dir_left hA, hz, mul_zero, sub_zero] at hc
  rw [q_eq]
  unfold delta at hc
  nlinarith


noncomputable def optim (A : Matrix (Fin n) (Fin n) ℝ) (b d : Fin n → ℝ) (c : ℝ) :=
  base A d c + (offset A b d c / eta A b d) • dir A b d

lemma optim_feasible {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) :
    d ⬝ᵥ optim A b d c = c := line_feasible hA b hd c _

lemma b_optim {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b d : Fin n → ℝ) (c : ℝ) (he : eta A b d ≠ 0) :
    b ⬝ᵥ optim A b d c = offset A b d c / eta A b d := by
  simp only [optim, dotProduct_add, dotProduct_smul, smul_eq_mul, b_base, b_dir]
  unfold delta
  field_simp
  ring

lemma q_optim_mid {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) (he : eta A b d ≠ 0) :
    q A b (optim A b d c) = c ^ 2 / gamma A d - offset A b d c ^ 2 / eta A b d := by
  have hg := (gamma_pos hA hd).ne'
  rw [optim, q_line hA b hd]
  unfold delta
  field_simp
  ring

lemma q_optim {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) (he : eta A b d ≠ 0) :
    q A b (optim A b d c) =
      c ^ 2 * (1 - alpha A b) / (gamma A d * (1 - alpha A b) + beta A b d ^ 2) := by
  have hg := (gamma_pos hA hd).ne'
  have hr : gamma A d * eta A b d = gamma A d * (1 - alpha A b) + beta A b d ^ 2 := by
    unfold eta
    field_simp
  rw [q_optim_mid hA b hd c he, ← hr]
  unfold offset
  field_simp
  nlinarith [congrArg (fun t : ℝ => c ^ 2 * t) hr]

lemma least_at {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b d : Fin n → ℝ) (c : ℝ) (p : Fin n → ℝ) (hp : d ⬝ᵥ p = c)
    (hn : ∀ z : Fin n → ℝ, d ⬝ᵥ z = 0 → 0 ≤ q A b z)
    (hc : ∀ z : Fin n → ℝ, d ⬝ᵥ z = 0 → bil A p z = (b ⬝ᵥ p) * (b ⬝ᵥ z)) :
    IsLeast (values A b d c) (q A b p) := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change d ⬝ᵥ x = c at hx
  let z := x - p
  have hz : d ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, hx, hp]
  have hs : p + z = x := by dsimp [z]; abel
  have hq := q_add hA b p z
  rw [hs, hc z hz, sub_self, mul_zero, add_zero] at hq
  have hnz := hn z hz
  linarith

lemma positive_min {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ) (he : 0 < eta A b d) :
    IsLeast (values A b d c)
      (c ^ 2 * (1 - alpha A b) / (gamma A d * (1 - alpha A b) + beta A b d ^ 2)) := by
  rw [← q_optim hA b hd c he.ne']
  apply least_at hA b d c (optim A b d c) (optim_feasible hA b hd c)
  · intro z hz
    have hb := tangent_bound hA b hd z hz
    exact le_trans (mul_nonneg he.le (bil_nonneg hA z)) hb
  · intro z hz
    rw [b_optim hA b d c he.ne']
    simp only [optim, bil_add_left, bil_smul_left, bil_base_left hA,
      bil_dir_left hA, hz, mul_zero, sub_zero, zero_add]

lemma zero_min {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ)
    (he : eta A b d = 0) (hbc : beta A b d * c = 0) :
    IsLeast (values A b d c) (c ^ 2 / gamma A d) := by
  have ht : offset A b d c = 0 := by simp [offset, hbc]
  have hq : q A b (base A d c) = c ^ 2 / gamma A d := by
    rw [q_base hA b hd, ht]
    ring
  rw [← hq]
  apply least_at hA b d c (base A d c) (base_feasible hA hd c)
  · intro z hz
    have hb := tangent_bound hA b hd z hz
    simpa only [he, zero_mul] using hb
  · intro z hz
    simp only [bil_base_left hA, b_base, ht, hz, mul_zero, zero_mul]

lemma necessary {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : Fin n → ℝ) {d : Fin n → ℝ} (hd : d ≠ 0) (c : ℝ)
    (hb : BddBelow (values A b d c)) :
    0 < eta A b d ∨ (eta A b d = 0 ∧ beta A b d * c = 0) := by
  obtain ⟨l, hl⟩ := hb
  have hh : ∀ t : ℝ, l ≤ (delta A b d * eta A b d) * t ^ 2 +
      (-2 * offset A b d c * delta A b d) * t +
        (c ^ 2 / gamma A d - offset A b d c ^ 2) := by
    intro t
    have hmem : q A b (base A d c + t • dir A b d) ∈ values A b d c :=
      ⟨_, line_feasible hA b hd c t, rfl⟩
    simpa only [q_line hA b hd] using hl hmem
  have ha := leading_nonneg hh
  have he : 0 ≤ eta A b d := by
    unfold delta at ha
    nlinarith [sq_nonneg (eta A b d)]
  by_cases he0 : eta A b d = 0
  · right
    refine ⟨he0, ?_⟩
    have hd1 : delta A b d = 1 := by simp [delta, he0]
    have hh1 : ∀ t : ℝ, l ≤ (-2 * offset A b d c) * t +
        (c ^ 2 / gamma A d - offset A b d c ^ 2) := by
      simpa only [he0, hd1, mul_zero, zero_mul, mul_one, zero_add] using hh
    have ht := linear_zero hh1
    have hoff : offset A b d c = 0 := by linarith
    have hg := (gamma_pos hA hd).ne'
    unfold offset at hoff
    exact (div_eq_zero_iff.mp hoff).resolve_right hg
  · left
    exact lt_of_le_of_ne he (Ne.symm he0)

theorem full_target : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (b d : Fin n → ℝ), d ≠ 0 → ∀ (c : ℝ),
    let α : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
    let β : ℝ := b ⬝ᵥ A⁻¹ *ᵥ d
    let γ : ℝ := d ⬝ᵥ A⁻¹ *ᵥ d
    let η : ℝ := 1 - α + β ^ 2 / γ
    0 < γ ∧
    (BddBelow (values A b d c) ↔ (0 < η ∨ (η = 0 ∧ β * c = 0))) ∧
    (0 < η → IsLeast (values A b d c) (c ^ 2 * (1 - α) / (γ * (1 - α) + β ^ 2))) ∧
    (η = 0 ∧ β * c = 0 → IsLeast (values A b d c) (c ^ 2 / γ)) := by
  intro n A hA b d hd c
  change 0 < gamma A d ∧
    (BddBelow (values A b d c) ↔ (0 < eta A b d ∨
      (eta A b d = 0 ∧ beta A b d * c = 0))) ∧
    (0 < eta A b d → IsLeast (values A b d c)
      (c ^ 2 * (1 - alpha A b) / (gamma A d * (1 - alpha A b) + beta A b d ^ 2))) ∧
    (eta A b d = 0 ∧ beta A b d * c = 0 → IsLeast (values A b d c) (c ^ 2 / gamma A d))
  refine ⟨gamma_pos hA hd, ⟨necessary hA b hd c, ?_⟩, positive_min hA b hd c, ?_⟩
  · rintro (he | ⟨he, hbc⟩)
    · exact ⟨_, (positive_min hA b hd c he).2⟩
    · exact ⟨_, (zero_min hA b hd c he hbc).2⟩
  · rintro ⟨he, hbc⟩
    exact zero_min hA b hd c he hbc

end OwnMinQuadratic

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823.main := OwnMinQuadratic.full_target
