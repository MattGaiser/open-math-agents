import OMAStatements.S_mo_376699
open scoped BigOperators Matrix
namespace D8Pinning

noncomputable def X (n : ℕ) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) = 0 then -1 else 1
noncomputable def sigma (n : ℕ) (A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) := X n * A * X n

def SO (n : ℕ) : Set (Matrix (Fin (2*n)) (Fin (2*n)) ℂ) := {A | A.transpose * A = 1 ∧ A.det = 1}

lemma XX (n : ℕ) : X n * X n = 1 := by
  rw [X, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma Xt (n : ℕ) : (X n).transpose = X n := Matrix.diagonal_transpose _

lemma sigma_mul (n : ℕ) (A B : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) :
    sigma n (A*B) = sigma n A * sigma n B := by
  unfold sigma
  calc
    X n * (A*B) * X n = X n * A * (X n * X n) * B * X n := by rw [XX]; simp [mul_assoc]
    _ = X n * A * X n * (X n * B * X n) := by noncomm_ring

lemma sigma_involutive (n : ℕ) (A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) :
    sigma n (sigma n A) = A := by
  unfold sigma
  calc
    X n * (X n * A * X n) * X n = (X n*X n)*A*(X n*X n) := by noncomm_ring
    _ = A := by rw [XX]; simp

lemma sigma_SO (n : ℕ) (A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hA : A ∈ SO n) :
    sigma n A ∈ SO n := by
  rcases hA with ⟨hT,hD⟩
  constructor
  · unfold sigma
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Xt]
    calc
      _ =
          X n * A.transpose * (X n*X n) * A * X n := by noncomm_ring
      _ = X n * (A.transpose * A) * X n := by rw [XX]; simp [mul_assoc]
      _ = 1 := by rw [hT]; simpa using XX n
  · unfold sigma
    rw [Matrix.det_mul, Matrix.det_mul, hD, mul_one]
    have h := congrArg Matrix.det (XX n)
    simpa only [Matrix.det_mul, Matrix.det_one] using h

section Split
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Idx (ι : Type*) := ι ⊕ ι
abbrev Mat (ι : Type*) := Matrix (Idx ι) (Idx ι) ℂ
abbrev DL (ι : Type*) [Fintype ι] [DecidableEq ι] := skewAdjointMatricesLieSubalgebra (LieAlgebra.Orthogonal.JD ι ℂ)

def bar : Idx ι → Idx ι := Sum.swap
@[simp] lemma bar_bar (i : Idx ι) : bar (bar i) = i := by cases i <;> rfl

lemma jd_mul (A : Mat ι) (i j : Idx ι) :
    (LieAlgebra.Orthogonal.JD ι ℂ * A) i j = A (bar i) j := by
  cases i <;> simp [LieAlgebra.Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, bar]

lemma mul_jd (A : Mat ι) (i j : Idx ι) :
    (A * LieAlgebra.Orthogonal.JD ι ℂ) i j = A i (bar j) := by
  cases j <;> simp [LieAlgebra.Orthogonal.JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, bar]

lemma mem_D (A : Mat ι) : A ∈ LieAlgebra.Orthogonal.typeD ι ℂ ↔
    ∀ i j, A (bar j) (bar i) = -A i j := by
  rw [LieAlgebra.Orthogonal.typeD, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change A.transpose * LieAlgebra.Orthogonal.JD ι ℂ =
      LieAlgebra.Orthogonal.JD ι ℂ * (-A) ↔ _
  constructor
  · intro h i j
    have e := congrFun (congrFun h (bar i)) j
    simpa only [mul_jd, jd_mul, Matrix.transpose_apply, Matrix.neg_apply, bar_bar] using e
  · intro h
    ext i j
    simpa only [mul_jd, jd_mul, Matrix.transpose_apply, Matrix.neg_apply, bar_bar] using h (bar i) j

noncomputable def HD (t : ι → ℂ) : Mat ι := Matrix.diagonal (Sum.elim t (-t))

lemma HD_mem (t : ι → ℂ) : HD t ∈ LieAlgebra.Orthogonal.typeD ι ℂ := by
  rw [mem_D]
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i=j
      · subst j; simp [HD,bar]
      · simp [HD,bar,h,Ne.symm h]
    | inr j => simp [HD,bar]
  | inr i =>
    cases j with
    | inl j => simp [HD,bar]
    | inr j =>
      by_cases h : i=j
      · subst j; simp [HD,bar]
      · simp [HD,bar,h,Ne.symm h]

noncomputable def H (t : ι → ℂ) : DL ι := ⟨HD t,HD_mem t⟩

lemma diag_lie_zero (A B : Mat ι) (ha : A.IsDiag) (hb : B.IsDiag) : ⁅A,B⁆ = 0 := by
  change A*B-B*A=0
  rw [← ha.diagonal_diag, ← hb.diagonal_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp [mul_comm]

noncomputable def cartan : LieSubalgebra ℂ (DL ι) where
  carrier := {A | (A : Mat ι).IsDiag}
  zero_mem' := Matrix.isDiag_zero
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c A ha => ha.smul c
  lie_mem' := by
    intro A B ha hb
    change (⁅(A : Mat ι),(B : Mat ι)⁆).IsDiag
    rw [diag_lie_zero _ _ ha hb]
    exact Matrix.isDiag_zero

lemma H_cartan (t : ι → ℂ) : H t ∈ cartan (ι:=ι) := Matrix.isDiag_diagonal _

instance cartan_abelian : IsLieAbelian (cartan (ι:=ι)) where
  trivial := by
    intro A B
    apply Subtype.ext
    apply Subtype.ext
    exact diag_lie_zero _ _ A.property B.property

lemma cartan_nilpotent : LieRing.IsNilpotent (cartan (ι:=ι)) := by infer_instance

lemma cartan_normalizer (A : DL ι) (hA : A ∈ (cartan (ι:=ι)).normalizer) : A ∈ cartan := by
  change (A : Mat ι).IsDiag
  intro p q hpq
  have h (t : ι → ℂ) :
      (A : Mat ι) p q * (Sum.elim t (-t)) q -
        (Sum.elim t (-t)) p * (A : Mat ι) p q = 0 := by
    have hd : (((⁅A,H t⁆ : DL ι) : Mat ι)).IsDiag :=
      (LieSubalgebra.mem_normalizer_iff _ _).mp hA (H t) (H_cartan t)
    have he := hd hpq
    change ((A : Mat ι) * HD t - HD t * (A : Mat ι)) p q = 0 at he
    simpa only [HD, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] using he
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      have hij : i ≠ j := fun e => hpq (congrArg Sum.inl e)
      simpa [Pi.single_apply,hij,Ne.symm hij] using h (Pi.single i 1)
    | inr j =>
      have he := h (Pi.single i 1)
      by_cases hij : i=j
      · subst j
        simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Pi.single_eq_same] at he
        linear_combination -(1/2:ℂ)*he
      · simpa [Pi.single_apply,hij,Ne.symm hij] using he
  | inr i =>
    cases q with
    | inl j =>
      have he := h (Pi.single i 1)
      by_cases hij : i=j
      · subst j
        simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Pi.single_eq_same] at he
        linear_combination (1/2:ℂ)*he
      · simpa [Pi.single_apply,hij,Ne.symm hij] using he
    | inr j =>
      have hij : i ≠ j := fun e => hpq (congrArg Sum.inr e)
      simpa [Pi.single_apply,hij,Ne.symm hij] using h (Pi.single i 1)

instance cartan_isCartan : (cartan (ι:=ι)).IsCartanSubalgebra where
  nilpotent := cartan_nilpotent
  self_normalizing := le_antisymm (fun _ h => cartan_normalizer _ h) (LieSubalgebra.le_normalizer _)

lemma diagonal_repr (A : DL ι) (hA : A ∈ cartan) :
    (A : Mat ι) = HD (fun i => (A : Mat ι) (Sum.inl i) (Sum.inl i)) := by
  ext p q
  by_cases hpq : p=q
  · subst q
    cases p with
    | inl i => simp [HD]
    | inr i =>
      have h := (mem_D (A : Mat ι)).mp A.property (Sum.inl i) (Sum.inl i)
      simpa [HD,bar] using h
  · exact (hA hpq).trans (Matrix.diagonal_apply_ne _ hpq).symm

noncomputable def CH (t : ι → ℂ) : cartan (ι:=ι) := ⟨H t,H_cartan t⟩

noncomputable def eps (i : ι) : cartan (ι:=ι) →ₗ[ℂ] ℂ where
  toFun A := ((A : DL ι) : Mat ι) (Sum.inl i) (Sum.inl i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] lemma eps_CH (i : ι) (t : ι → ℂ) : eps i (CH t) = t i := by
  change HD t (Sum.inl i) (Sum.inl i) = t i
  simp [HD]

noncomputable def cartanCoord : cartan (ι:=ι) ≃ₗ[ℂ] (ι → ℂ) where
  toFun A i := eps i A
  invFun := CH
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    exact (diagonal_repr (A : DL ι) A.property).symm
  right_inv t := by ext i; simp
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] lemma bar_eq_bar (p q : Idx ι) : bar p = bar q ↔ p=q := by
  constructor
  · intro h; simpa using congrArg bar h
  · exact congrArg bar

lemma eq_bar_iff (p q : Idx ι) : p=bar q ↔ bar p=q := by
  constructor
  · intro h; simpa using congrArg bar h
  · intro h; simpa using congrArg bar h

noncomputable def Q (p q : Idx ι) : Mat ι :=
  Matrix.single p q 1 - Matrix.single (bar q) (bar p) 1

lemma Q_mem (p q : Idx ι) : Q p q ∈ LieAlgebra.Orthogonal.typeD ι ℂ := by
  rw [mem_D]
  intro i j
  simp only [Q,Matrix.sub_apply,Matrix.single_apply,eq_bar_iff,bar_eq_bar,bar_bar]
  simp only [and_comm]
  ring

lemma Q_ne_zero (p q : Idx ι) (hpq : p ≠ bar q) : Q p q ≠ 0 := by
  intro h
  have he := congrFun (congrFun h p) q
  have hb : ¬(bar q=p ∧ bar p=q) := fun hh => hpq hh.1.symm
  norm_num [Q,Matrix.single_apply,hb] at he

noncomputable def wt (p : Idx ι) : cartan (ι:=ι) →ₗ[ℂ] ℂ where
  toFun A := ((A : DL ι) : Mat ι) p p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] lemma wt_inl (i : ι) : wt (Sum.inl i) = eps i := rfl
@[simp] lemma wt_bar (p : Idx ι) : wt (bar p) = -wt p := by
  ext A
  exact (mem_D (((A : DL ι) : Mat ι))).mp (A : DL ι).property p p

@[simp] lemma wt_inr (i : ι) : wt (Sum.inr i) = -eps i := wt_bar (Sum.inl i)

lemma cartan_bracket_apply (D : cartan (ι:=ι)) (A : DL ι) (p q : Idx ι) :
    ((⁅(D : DL ι),A⁆ : DL ι) : Mat ι) p q =
      (wt p D - wt q D) * (A : Mat ι) p q := by
  change ((((D : DL ι) : Mat ι) * (A : Mat ι) -
      (A : Mat ι) * ((D : DL ι) : Mat ι)) p q) = _
  have hD := D.property.diagonal_diag
  change _ = ((((D : DL ι) : Mat ι) p p) - (((D : DL ι) : Mat ι) q q)) * _
  conv_lhs => rw [← hD]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diag_apply]
  ring

lemma bracket_diagonal_single (D : Mat ι) (hD : D.IsDiag) (p q : Idx ι) :
    ⁅D,Matrix.single p q (1:ℂ)⁆ = (D p p-D q q) • Matrix.single p q (1:ℂ) := by
  change D*Matrix.single p q 1-Matrix.single p q 1*D = _
  conv_lhs => rw [← hD.diagonal_diag]
  ext i j
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,Matrix.single_apply,Matrix.diag_apply]
  by_cases h : p=i ∧ q=j
  · rcases h with ⟨rfl,rfl⟩
    simp <;> ring
  · simp [h]

lemma bracket_Q (D : cartan (ι:=ι)) (p q : Idx ι) :
    ⁅((D : DL ι) : Mat ι), Q p q⁆ = (wt p D-wt q D) • Q p q := by
  have he : ⁅((D : DL ι) : Mat ι), Q p q⁆ =
      ⁅((D : DL ι) : Mat ι), Matrix.single p q 1⁆ -
        ⁅((D : DL ι) : Mat ι), Matrix.single (bar q) (bar p) 1⁆ := by
    change ((D : DL ι) : Mat ι) * (Matrix.single p q 1-Matrix.single (bar q) (bar p) 1) -
      (Matrix.single p q 1-Matrix.single (bar q) (bar p) 1) * ((D : DL ι) : Mat ι) = _
    change _ = (((D : DL ι) : Mat ι)*Matrix.single p q 1-Matrix.single p q 1*((D : DL ι) : Mat ι)) -
      (((D : DL ι) : Mat ι)*Matrix.single (bar q) (bar p) 1-Matrix.single (bar q) (bar p) 1*((D : DL ι) : Mat ι))
    noncomm_ring
  rw [he,bracket_diagonal_single _ D.property,bracket_diagonal_single _ D.property]
  have h : (((D : DL ι) : Mat ι) (bar q) (bar q) - ((D : DL ι) : Mat ι) (bar p) (bar p)) =
      wt p D-wt q D := by
    change wt (bar q) D-wt (bar p) D= _
    rw [wt_bar,wt_bar]
    simp only [LinearMap.neg_apply]
    ring
  rw [h]
  change (wt p D-wt q D) • Matrix.single p q 1 -
    (wt p D-wt q D) • Matrix.single (bar q) (bar p) 1 = _
  simpa only [Q] using (smul_sub (wt p D-wt q D)
    (Matrix.single p q (1:ℂ)) (Matrix.single (bar q) (bar p) 1)).symm

noncomputable def qvec (p q : Idx ι) : DL ι := ⟨Q p q,Q_mem p q⟩

lemma qvec_ne_zero (p q : Idx ι) (h : p ≠ bar q) : qvec p q ≠ 0 := by
  intro hz
  apply Q_ne_zero p q h
  exact congrArg (fun a : DL ι => (a : Mat ι)) hz

lemma qvec_eigen (p q : Idx ι) (D : cartan (ι:=ι)) :
    ⁅(D : DL ι),qvec p q⁆ = (wt p D-wt q D) • qvec p q := by
  apply Subtype.ext
  exact bracket_Q D p q

lemma root_entry_classification (α : cartan (ι:=ι) →ₗ[ℂ] ℂ) (hα : α ≠ 0)
    (x : DL ι) (hx : x ≠ 0) (heigen : ∀ D : cartan (ι:=ι), ⁅(D : DL ι),x⁆ = α D • x) :
    ∃ p q : Idx ι, p ≠ q ∧ p ≠ bar q ∧ α = wt p-wt q := by
  have hxval : (x : Mat ι) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨p,q,hpq⟩ : ∃ p q, (x : Mat ι) p q ≠ 0 := by
    by_contra h
    push_neg at h
    apply hxval
    ext p q
    exact h p q
  have ha : α = wt p-wt q := by
    ext D
    have h := congrArg (fun y : DL ι => (y : Mat ι) p q) (heigen D)
    rw [cartan_bracket_apply] at h
    change (wt p D-wt q D)*(x : Mat ι) p q = α D*(x : Mat ι) p q at h
    exact (mul_right_cancel₀ hpq h).symm
  refine ⟨p,q,?_,?_,ha⟩
  · intro h; subst q
    exact hα (by rw [ha]; simp)
  · intro h
    subst p
    have hh := (mem_D (x : Mat ι)).mp x.property (bar q) q
    simp only [bar_bar] at hh
    apply hpq
    linear_combination (1/2:ℂ)*hh

lemma root_epsilon_classification (α : cartan (ι:=ι) →ₗ[ℂ] ℂ) (hα : α ≠ 0)
    (x : DL ι) (hx : x ≠ 0) (heigen : ∀ D : cartan (ι:=ι), ⁅(D : DL ι),x⁆ = α D • x) :
    ∃ i j : ι, i ≠ j ∧
      (α = eps i-eps j ∨ α = eps i+eps j ∨ α = -(eps i+eps j)) := by
  obtain ⟨p,q,hpq,hbar,ha⟩ := root_entry_classification α hα x hx heigen
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      refine ⟨i,j,(fun h => hpq (congrArg Sum.inl h)),Or.inl ?_⟩
      simpa using ha
    | inr j =>
      refine ⟨i,j,(fun h => hbar (by simpa [bar,h])),Or.inr (Or.inl ?_)⟩
      simpa using ha
  | inr i =>
    cases q with
    | inl j =>
      refine ⟨i,j,(fun h => hbar (by simpa [bar,h])),Or.inr (Or.inr ?_)⟩
      rw [ha,wt_inr,wt_inl]
      abel
    | inr j =>
      refine ⟨j,i,(fun h => hpq (congrArg Sum.inr h.symm)),Or.inl ?_⟩
      rw [ha,wt_inr,wt_inr]
      abel
end Split
section Simple
variable {n : ℕ}

def zfin (hn : 2 ≤ n) : Fin n := ⟨0,by omega⟩
def ofin (hn : 2 ≤ n) : Fin n := ⟨1,by omega⟩
def prev (i : Fin n) : Fin n := ⟨i.val-1,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

noncomputable def simple (hn : 2 ≤ n) (i : Fin n) : cartan (ι:=Fin n) →ₗ[ℂ] ℂ :=
  if i.val=0 then eps (ofin hn)-eps (zfin hn)
  else if i.val=1 then eps (ofin hn)+eps (zfin hn)
  else eps i-eps (prev i)

noncomputable def cutoff (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 2 ≤ j.val ∧ j.val ≤ k)

lemma cutoff_low (k : ℕ) (hk : k<2) : cutoff n k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and] at hj
  omega

lemma cutoff_step (i : Fin n) (hi : 2 ≤ i.val) :
    cutoff n i.val = insert i (cutoff n (i.val-1)) := by
  classical
  ext j
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

lemma cutoff_not_mem (i : Fin n) (hi : 2 ≤ i.val) : i ∉ cutoff n (i.val-1) := by
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

noncomputable def invSimple (hn : 2 ≤ n) (s : Fin n → ℂ) (i : Fin n) : ℂ :=
  if i.val=0 then (s (ofin hn)-s (zfin hn))/2
  else (s (zfin hn)+s (ofin hn))/2 + ∑ j ∈ cutoff n i.val, s j

lemma simple_inv_eval (hn : 2 ≤ n) (s : Fin n → ℂ) (i : Fin n) :
    simple hn i (CH (invSimple hn s)) = s i := by
  classical
  by_cases hi0 : i.val=0
  · have hi : i=zfin hn := Fin.ext hi0
    subst i
    simp [simple,invSimple,zfin,ofin,cutoff_low (n:=n) 0 (by omega),
      cutoff_low (n:=n) 1 (by omega)]
    ring
  · by_cases hi1 : i.val=1
    · have hi : i=ofin hn := Fin.ext hi1
      subst i
      simp [simple,invSimple,zfin,ofin,cutoff_low (n:=n) 0 (by omega),
        cutoff_low (n:=n) 1 (by omega)]
      ring
    · have hi2 : 2 ≤ i.val := by omega
      have hp0 : (prev i).val ≠ 0 := by simp only [prev,Fin.val_mk]; omega
      simp only [simple,if_neg hi0,if_neg hi1,LinearMap.sub_apply,eps_CH]
      unfold invSimple
      rw [if_neg hi0,if_neg hp0]
      simp only [prev,Fin.val_mk]
      rw [cutoff_step i hi2,Finset.sum_insert (cutoff_not_mem i hi2)]
      ring

lemma simple_linearIndependent (hn : 2 ≤ n) : LinearIndependent ℂ (simple hn) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun f : cartan (ι:=Fin n) →ₗ[ℂ] ℂ =>
    f (CH (invSimple hn (Pi.single i 1)))) hc
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,simple_inv_eval,LinearMap.zero_apply] at h
  simpa [Pi.single_apply,smul_eq_mul] using h
end Simple

section Positive
variable {n : ℕ}

lemma simple_zfin (hn : 2 ≤ n) :
    simple hn (zfin hn)=eps (ofin hn)-eps (zfin hn) := by
  rw [simple,if_pos (show (zfin hn).val=0 from rfl)]

lemma simple_ofin (hn : 2 ≤ n) :
    simple hn (ofin hn)=eps (ofin hn)+eps (zfin hn) := by
  rw [simple,if_neg (by simp [ofin]),if_pos (show (ofin hn).val=1 from rfl)]

noncomputable def positive (hn : 2 ≤ n) : AddSubmonoid (cartan (ι:=Fin n) →ₗ[ℂ] ℂ) where
  carrier := {a | ∃ c : Fin n → ℕ, a = ∑ i, c i • simple hn i}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨c,rfl⟩ ⟨d,rfl⟩
    refine ⟨c+d,?_⟩
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

lemma simple_positive (hn : 2 ≤ n) (i : Fin n) : simple hn i ∈ positive hn := by
  classical
  refine ⟨Pi.single i 1,?_⟩
  simp [Pi.single_apply,ite_smul]

noncomputable def chain (hn : 2 ≤ n) (i : Fin n) : cartan (ι:=Fin n) →ₗ[ℂ] ℂ :=
  ∑ j ∈ cutoff n i.val, simple hn j

lemma chain_positive (hn : 2 ≤ n) (i : Fin n) : chain hn i ∈ positive hn := by
  classical
  exact (positive hn).sum_mem fun j hj => simple_positive hn j

lemma chain_eq (hn : 2 ≤ n) (i : Fin n) (hi : 1 ≤ i.val) :
    chain hn i = eps i-eps (ofin hn) := by
  classical
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases h1 : i.val=1
    · have he : i=ofin hn := Fin.ext h1
      subst i
      simp [chain,ofin,cutoff_low (n:=n) 1 (by omega)]
    · have h2 : 2 ≤ i.val := by omega
      have hp : 1 ≤ (prev i).val := by simp only [prev,Fin.val_mk]; omega
      have he := ih (prev i).val (by simp only [prev,Fin.val_mk]; omega) (prev i) hp rfl
      unfold chain
      rw [cutoff_step i h2,Finset.sum_insert (cutoff_not_mem i h2)]
      change simple hn i + chain hn (prev i) = _
      rw [he]
      have h0 : i.val≠0 := by omega
      rw [simple,if_neg h0,if_neg h1]
      dsimp only [zfin,ofin]
      abel

lemma cutoff_mono {i j : Fin n} (hij : i ≤ j) : cutoff n i.val ⊆ cutoff n j.val := by
  intro k hk
  simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
  exact ⟨hk.1,le_trans hk.2 hij⟩

lemma eps_diff_positive (hn : 2 ≤ n) (i j : Fin n) (hij : i<j) :
    eps j-eps i ∈ positive hn := by
  classical
  have hj : 1 ≤ j.val := by exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hij)
  by_cases hi0 : i.val=0
  · have hi : i=zfin hn := Fin.ext hi0
    have he : eps j-eps i = simple hn (zfin hn)+chain hn j := by
      rw [chain_eq hn j hj]
      subst i
      rw [simple_zfin]
      abel
    rw [he]
    exact (positive hn).add_mem (simple_positive hn _) (chain_positive hn j)
  · have hi : 1 ≤ i.val := by omega
    have he : eps j-eps i = ∑ k ∈ cutoff n j.val \ cutoff n i.val, simple hn k := by
      rw [Finset.sum_sdiff_eq_sub (cutoff_mono (le_of_lt hij))]
      change _ = chain hn j-chain hn i
      rw [chain_eq hn j hj,chain_eq hn i hi]
      dsimp only [zfin,ofin]
      abel
    rw [he]
    exact (positive hn).sum_mem fun k hk => simple_positive hn k

lemma eps_sum_positive (hn : 2 ≤ n) (i j : Fin n) (hij : i<j) :
    eps j+eps i ∈ positive hn := by
  have hj : 1 ≤ j.val := by exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hij)
  by_cases hi0 : i.val=0
  · have hi : i=zfin hn := Fin.ext hi0
    have he : eps j+eps i = simple hn (ofin hn)+chain hn j := by
      rw [chain_eq hn j hj]
      subst i
      rw [simple_ofin]
      abel
    rw [he]
    exact (positive hn).add_mem (simple_positive hn _) (chain_positive hn j)
  · have hi : 1 ≤ i.val := by omega
    have he : eps j+eps i = simple hn (zfin hn)+simple hn (ofin hn)+
        chain hn i+chain hn i+(eps j-eps i) := by
      rw [chain_eq hn i hi]
      rw [simple_zfin,simple_ofin]
      abel
    rw [he]
    exact (positive hn).add_mem
      ((positive hn).add_mem
        ((positive hn).add_mem
          ((positive hn).add_mem (simple_positive hn _) (simple_positive hn _))
          (chain_positive hn i)) (chain_positive hn i)) (eps_diff_positive hn i j hij)

lemma root_signed_nat_combination (hn : 2 ≤ n)
    (α : cartan (ι:=Fin n) →ₗ[ℂ] ℂ) (hα : α≠0) (x : DL (Fin n))
    (hx : x≠0) (heigen : ∀ D : cartan (ι:=Fin n), ⁅(D : DL (Fin n)),x⁆ = α D • x) :
    ∃ c : Fin n → ℕ, α=∑ i,c i • simple hn i ∨ α= -∑ i,c i • simple hn i := by
  have hsign : α ∈ positive hn ∨ -α ∈ positive hn := by
    obtain ⟨i,j,hij,ha⟩ := root_epsilon_classification α hα x hx heigen
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases ha with ha | ha | ha
      · right
        rw [ha,neg_sub]
        exact eps_diff_positive hn i j hij
      · left
        rw [ha,add_comm]
        exact eps_sum_positive hn i j hij
      · right
        rw [ha,neg_neg,add_comm]
        exact eps_sum_positive hn i j hij
    · rcases ha with ha | ha | ha
      · left
        rw [ha]
        exact eps_diff_positive hn j i hji
      · left
        rw [ha]
        exact eps_sum_positive hn j i hji
      · right
        rw [ha,neg_neg]
        exact eps_sum_positive hn j i hji
  rcases hsign with ⟨c,hc⟩ | ⟨c,hc⟩
  · exact ⟨c,Or.inl hc⟩
  · exact ⟨c,Or.inr (by rw [←hc,neg_neg])⟩
end Positive

section GenericPinning
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

def RootVector (h : LieSubalgebra ℂ L) (a : h →ₗ[ℂ] ℂ) (x : L) : Prop :=
  x≠0 ∧ ∀ H : h, ⁅(H : L),x⁆ = a H • x

def Root (h : LieSubalgebra ℂ L) (a : h →ₗ[ℂ] ℂ) : Prop :=
  a≠0 ∧ ∃ x : L, RootVector h a x

def Base {n : ℕ} (h : LieSubalgebra ℂ L) (d : Fin n → (h →ₗ[ℂ] ℂ)) : Prop :=
  (∀ i,Root h (d i)) ∧ LinearIndependent ℂ d ∧
    ∀ a : h →ₗ[ℂ] ℂ,Root h a →
      ∃ c : Fin n → ℕ,a=∑ i,c i • d i ∨ a= -∑ i,c i • d i

def Pinning {n : ℕ} (h : LieSubalgebra ℂ L) (d : Fin n → (h →ₗ[ℂ] ℂ))
    (e : Fin n → L) : Prop :=
  h.IsCartanSubalgebra ∧ Base h d ∧ ∀ i,RootVector h (d i) (e i)
end GenericPinning

section Model
variable {n : ℕ}

noncomputable def simpleVec (hn : 2 ≤ n) (i : Fin n) : DL (Fin n) :=
  if i.val=0 then qvec (Sum.inl (ofin hn)) (Sum.inl (zfin hn))
  else if i.val=1 then -qvec (Sum.inl (ofin hn)) (Sum.inr (zfin hn))
  else qvec (Sum.inl i) (Sum.inl (prev i))

lemma simpleVec_nonzero (hn : 2 ≤ n) (i : Fin n) : simpleVec hn i≠0 := by
  unfold simpleVec
  split_ifs with h0 h1
  · exact qvec_ne_zero _ _ (by simp [bar])
  · apply neg_ne_zero.mpr
    apply qvec_ne_zero
    intro he
    have hh : (1:ℕ)=0 := congrArg (fun p : Idx (Fin n) => p.elim Fin.val Fin.val) he
    omega
  · exact qvec_ne_zero _ _ (by simp [bar])

lemma simpleVec_eigen (hn : 2 ≤ n) (i : Fin n) (D : cartan (ι:=Fin n)) :
    ⁅(D : DL (Fin n)),simpleVec hn i⁆ = simple hn i D • simpleVec hn i := by
  by_cases h0 : i.val=0
  · simp only [simpleVec,simple,if_pos h0]
    exact qvec_eigen _ _ D
  · by_cases h1 : i.val=1
    · simp only [simpleVec,simple,if_neg h0,if_pos h1,lie_neg]
      rw [qvec_eigen]
      simp only [wt_inl,wt_inr,LinearMap.neg_apply,sub_neg_eq_add,LinearMap.add_apply,smul_neg]
    · simp only [simpleVec,simple,if_neg h0,if_neg h1]
      exact qvec_eigen _ _ D

lemma model_pinning (hn : 2 ≤ n) : Pinning (cartan (ι:=Fin n)) (simple hn) (simpleVec hn) := by
  refine ⟨inferInstance,⟨?_,simple_linearIndependent hn,?_⟩,?_⟩
  · intro i
    exact ⟨LinearIndependent.ne_zero i (simple_linearIndependent hn),
      simpleVec hn i,simpleVec_nonzero hn i,simpleVec_eigen hn i⟩
  · rintro a ⟨ha,x,hx,heigen⟩
    exact root_signed_nat_combination hn a ha x hx heigen
  · intro i
    exact ⟨simpleVec_nonzero hn i,simpleVec_eigen hn i⟩
end Model

section Transport
variable {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']

noncomputable def weightsEquiv (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L) :
    (h →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (h.map e.toLieHom →ₗ[ℂ] ℂ) :=
  (e.lieSubalgebraMap h).toLinearEquiv.arrowCongr (LinearEquiv.refl ℂ ℂ)

lemma map_subalgebra_symm_val (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L)
    (D : h.map e.toLieHom) : e (((e.lieSubalgebraMap h).symm D : h) : L) = (D : L') := by
  exact congrArg (fun A : h.map e.toLieHom => (A : L')) ((e.lieSubalgebraMap h).apply_symm_apply D)

lemma cartan_map (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L) (hh : h.IsCartanSubalgebra) :
    (h.map e.toLieHom).IsCartanSubalgebra := by
  constructor
  · exact (e.lieSubalgebraMap h).nilpotent_iff_equiv_nilpotent.mp hh.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro y hy
    have hx : e.symm y ∈ h.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro z hz
      have hyz : ⁅y,e z⁆ ∈ h.map e.toLieHom :=
        (LieSubalgebra.mem_normalizer_iff _ _).mp hy (e z) ⟨z,hz,rfl⟩
      rcases hyz with ⟨w,hw,hew⟩
      have he : ⁅e.symm y,z⁆ = w := by
        apply e.injective
        change e ⁅e.symm y,z⁆ = e w
        rw [e.map_lie,e.apply_symm_apply]
        exact hew.symm
      rw [he]
      exact hw
    rw [hh.self_normalizing] at hx
    exact ⟨e.symm y,hx,e.apply_symm_apply y⟩

lemma rootVector_transport (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L)
    (a : h →ₗ[ℂ] ℂ) (x : L) (hx : RootVector h a x) :
    RootVector (h.map e.toLieHom) (weightsEquiv e h a) (e x) := by
  constructor
  · intro he
    exact hx.1 (e.injective (he.trans (map_zero e).symm))
  · intro D
    change ⁅(D : L'),e x⁆ = a ((e.lieSubalgebraMap h).symm D) • e x
    rw [←map_subalgebra_symm_val e h D,←e.map_lie,hx.2,map_smul]

lemma root_pull (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L)
    (b : h.map e.toLieHom →ₗ[ℂ] ℂ) (hb : Root (h.map e.toLieHom) b) :
    Root h ((weightsEquiv e h).symm b) := by
  constructor
  · intro he
    apply hb.1
    apply (weightsEquiv e h).symm.injective
    simpa only [map_zero] using he
  · obtain ⟨x,hx,heigen⟩ := hb.2
    refine ⟨e.symm x,?_,?_⟩
    · intro he
      exact hx (e.symm.injective (he.trans (map_zero e.symm).symm))
    · intro D
      apply e.injective
      change e ⁅(D : L),e.symm x⁆ = e (((weightsEquiv e h).symm b) D • e.symm x)
      rw [e.map_lie,e.apply_symm_apply,map_smul,e.apply_symm_apply]
      change ⁅e (D : L),x⁆ = b ((e.lieSubalgebraMap h) D) • x
      exact heigen ((e.lieSubalgebraMap h) D)

lemma pinning_transport {n : ℕ} (e : L ≃ₗ⁅ℂ⁆ L') (h : LieSubalgebra ℂ L)
    (d : Fin n → (h →ₗ[ℂ] ℂ)) (v : Fin n → L) (hp : Pinning h d v) :
    Pinning (h.map e.toLieHom) (fun i => weightsEquiv e h (d i)) (fun i => e (v i)) := by
  refine ⟨cartan_map e h hp.1,⟨?_,?_,?_⟩,?_⟩
  · intro i
    refine ⟨?_,e (v i),rootVector_transport e h (d i) (v i) (hp.2.2 i)⟩
    intro he
    exact (hp.2.1.1 i).1 ((weightsEquiv e h).injective (he.trans (map_zero _).symm))
  · exact hp.2.1.2.1.map' (weightsEquiv e h).toLinearMap (LinearMap.ker_eq_bot_of_injective (weightsEquiv e h).injective)
  · intro b hb
    obtain ⟨c,hc⟩ := hp.2.1.2.2 _ (root_pull e h b hb)
    refine ⟨c,?_⟩
    rcases hc with hc | hc
    · left
      apply (weightsEquiv e h).symm.injective
      simpa only [map_sum,map_nsmul,LinearEquiv.symm_apply_apply] using hc
    · right
      apply (weightsEquiv e h).symm.injective
      simpa only [map_neg,map_sum,map_nsmul,LinearEquiv.symm_apply_apply] using hc
  · intro i
    exact rootVector_transport e h (d i) (v i) (hp.2.2 i)
end Transport

section Coordinates
local instance matrixLieRingCoordinates {κ : Type*} [Fintype κ] [DecidableEq κ] :
    LieRing (Matrix κ κ ℂ) := LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def CB : Mat ι :=
  Matrix.fromBlocks 1 (-Complex.I • (1 : Matrix ι ι ℂ)) 1 (Complex.I • (1 : Matrix ι ι ℂ))
noncomputable def CBi : Mat ι :=
  (1/2:ℂ) • Matrix.fromBlocks 1 1 (Complex.I • (1 : Matrix ι ι ℂ)) (-Complex.I • (1 : Matrix ι ι ℂ))

lemma CB_CBi : (CB : Mat ι)*CBi=1 := by
  ext p q
  cases p <;> cases q <;>
    simp [CB,CBi,Matrix.mul_smul,Matrix.smul_mul,Matrix.fromBlocks_multiply,
      smul_smul,Complex.I_mul_I,Matrix.one_apply]
  all_goals split_ifs <;> norm_num

lemma CBi_CB : (CBi : Mat ι)*CB=1 := by
  exact mul_eq_one_comm.mpr CB_CBi

lemma CB_form : (CB : Mat ι).transpose * LieAlgebra.Orthogonal.JD ι ℂ * CB = (2:ℂ) • 1 := by
  ext p q
  cases p <;> cases q <;>
    simp [CB,LieAlgebra.Orthogonal.JD,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
      Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,
      Matrix.one_apply,two_smul]
  all_goals split_ifs <;> norm_num

noncomputable def cbInvertible : Invertible (CB : Mat ι) :=
  invertibleOfRightInverse _ CBi CB_CBi

noncomputable def splitEquiv : DL ι ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Idx ι) ℂ := by
  apply (skewAdjointMatricesLieSubalgebraEquiv (LieAlgebra.Orthogonal.JD ι ℂ) CB cbInvertible).trans
  apply LieEquiv.ofEq
  ext A
  rw [CB_form]
  letI : Invertible (2:ℂ) := invertibleOfNonzero (by norm_num)
  rw [←val_unitOfInvertible (2:ℂ),←Units.smul_def,LieSubalgebra.mem_coe,
    mem_skewAdjointMatricesLieSubalgebra_unit_smul]
  rfl

lemma splitEquiv_apply (A : DL ι) :
    (splitEquiv A : Mat ι) = CBi * (A : Mat ι) * CB := by
  unfold splitEquiv
  rw [LieEquiv.trans_apply,LieEquiv.ofEq_apply,skewAdjointMatricesLieSubalgebraEquiv_apply,
    Matrix.inv_eq_right_inv CB_CBi]
end Coordinates

section Reflection
variable {n : ℕ}

def reflect (hn : 2 ≤ n) : Idx (Fin n) → Idx (Fin n)
  | Sum.inl i => if i=zfin hn then Sum.inr i else Sum.inl i
  | Sum.inr i => if i=zfin hn then Sum.inl i else Sum.inr i

lemma reflect_reflect (hn : 2 ≤ n) (p : Idx (Fin n)) : reflect hn (reflect hn p)=p := by
  cases p with
  | inl i => by_cases hi : i=zfin hn <;> simp [reflect,hi]
  | inr i => by_cases hi : i=zfin hn <;> simp [reflect,hi]

lemma reflect_bar (hn : 2 ≤ n) (p : Idx (Fin n)) : reflect hn (bar p)=bar (reflect hn p) := by
  cases p with
  | inl i => by_cases hi : i=zfin hn <;> simp [reflect,bar,hi]
  | inr i => by_cases hi : i=zfin hn <;> simp [reflect,bar,hi]

noncomputable def sign (hn : 2 ≤ n) (p : Idx (Fin n)) : ℂ :=
  if p.elim id id=zfin hn then -1 else 1

@[simp] lemma sign_reflect (hn : 2 ≤ n) (p : Idx (Fin n)) : sign hn (reflect hn p)=sign hn p := by
  cases p with
  | inl i => by_cases hi : i=zfin hn <;> simp [sign,reflect,hi]
  | inr i => by_cases hi : i=zfin hn <;> simp [sign,reflect,hi]

@[simp] lemma sign_bar (hn : 2 ≤ n) (p : Idx (Fin n)) : sign hn (bar p)=sign hn p := by
  cases p <;> rfl

noncomputable def Sref (hn : 2 ≤ n) : Mat (Fin n) :=
  fun p q => if reflect hn p=q then sign hn p else 0

lemma Sref_symm_form (hn : 2 ≤ n) (p q : Idx (Fin n)) :
    Sref hn p q = if p=reflect hn q then sign hn q else 0 := by
  by_cases he : reflect hn p=q
  · subst q
    simp [Sref,reflect_reflect]
  · have hf : p≠reflect hn q := by
      intro hh
      apply he
      simpa only [reflect_reflect] using congrArg (reflect hn) hh
    simp [Sref,he,hf]

lemma Sref_mul (hn : 2 ≤ n) (A : Mat (Fin n)) (p q : Idx (Fin n)) :
    (Sref hn*A) p q = sign hn p*A (reflect hn p) q := by
  simp [Matrix.mul_apply,Sref,ite_mul]

lemma mul_Sref (hn : 2 ≤ n) (A : Mat (Fin n)) (p q : Idx (Fin n)) :
    (A*Sref hn) p q = A p (reflect hn q)*sign hn q := by
  simp only [Matrix.mul_apply,Sref_symm_form,mul_ite,mul_zero]
  simp

noncomputable def tau (hn : 2 ≤ n) (A : Mat (Fin n)) : Mat (Fin n) :=
  fun p q => sign hn p*sign hn q*A (reflect hn p) (reflect hn q)

lemma Sref_conj (hn : 2 ≤ n) (A : Mat (Fin n)) : Sref hn*A*Sref hn=tau hn A := by
  ext p q
  rw [mul_Sref,Sref_mul]
  unfold tau
  ring

lemma tau_sub (hn : 2 ≤ n) (A B : Mat (Fin n)) : tau hn (A-B)=tau hn A-tau hn B := by
  ext p q
  simp only [tau,Matrix.sub_apply]
  ring

lemma tau_smul (hn : 2 ≤ n) (c : ℂ) (A : Mat (Fin n)) : tau hn (c • A)=c • tau hn A := by
  ext p q
  simp only [tau,Matrix.smul_apply,smul_eq_mul]
  ring

lemma tau_single (hn : 2 ≤ n) (a b : Idx (Fin n)) :
    tau hn (Matrix.single a b 1) =
      (sign hn a*sign hn b) • Matrix.single (reflect hn a) (reflect hn b) 1 := by
  ext p q
  by_cases h : reflect hn p=a ∧ reflect hn q=b
  · obtain ⟨ha,hb⟩ := h
    have hp : p=reflect hn a := by simpa only [reflect_reflect] using congrArg (reflect hn) ha
    have hq : q=reflect hn b := by simpa only [reflect_reflect] using congrArg (reflect hn) hb
    subst p
    subst q
    simp [tau,Matrix.single_apply,reflect_reflect]
  · have hh : ¬(reflect hn a=p ∧ reflect hn b=q) := by
      rintro ⟨rfl,rfl⟩
      exact h (by simp [reflect_reflect])
    have hh' : ¬(a=reflect hn p ∧ b=reflect hn q) := by
      rintro ⟨ha,hb⟩
      exact h ⟨ha.symm,hb.symm⟩
    simp [tau,Matrix.single_apply,h,hh,hh']

lemma tau_Q (hn : 2 ≤ n) (p q : Idx (Fin n)) :
    tau hn (Q p q) = (sign hn p*sign hn q) • Q (reflect hn p) (reflect hn q) := by
  rw [Q,tau_sub,tau_single,tau_single,reflect_bar,reflect_bar,sign_bar,sign_bar]
  simp only [Q,smul_sub,mul_comm]
end Reflection

section Intertwine
variable {n : ℕ}

noncomputable def Xsplit (hn : 2 ≤ n) : Mat (Fin n) :=
  Matrix.diagonal (Sum.elim (fun i => if i=zfin hn then -1 else 1) (fun _ => 1))

lemma CB_Xsplit (hn : 2 ≤ n) : (CB : Mat (Fin n))*Xsplit hn=Sref hn*CB := by
  ext p q
  unfold Xsplit
  rw [Matrix.mul_diagonal,Sref_mul]
  rcases p with i | i <;> rcases q with j | j
  all_goals
    by_cases hij : i=j
    · subst j
      by_cases hi : i=zfin hn <;> simp [CB,Xsplit,reflect,sign,Matrix.one_apply,hi]
    · by_cases hi : i=zfin hn
      · subst i
        simp [CB,reflect,sign,Matrix.one_apply,hij,Ne.symm hij]
      · simp [CB,reflect,sign,Matrix.one_apply,hi,hij]

lemma Xsplit_CBi (hn : 2 ≤ n) : Xsplit hn*(CBi : Mat (Fin n))=CBi*Sref hn := by
  calc
    Xsplit hn*CBi = (CBi*CB)*Xsplit hn*CBi := by rw [CBi_CB]; simp
    _ = CBi*(CB*Xsplit hn)*CBi := by noncomm_ring
    _ = CBi*(Sref hn*CB)*CBi := by rw [CB_Xsplit]
    _ = CBi*Sref hn := by simp only [mul_assoc,CB_CBi,mul_one]

lemma split_intertwine (hn : 2 ≤ n) (A : DL (Fin n)) :
    Xsplit hn*(splitEquiv A : Mat (Fin n))*Xsplit hn = CBi*tau hn (A : Mat (Fin n))*CB := by
  rw [splitEquiv_apply,←Sref_conj]
  calc
    Xsplit hn*(CBi*(A : Mat (Fin n))*CB)*Xsplit hn =
      (Xsplit hn*CBi)*(A : Mat (Fin n))*(CB*Xsplit hn) := by noncomm_ring
    _ = CBi*(Sref hn*(A : Mat (Fin n))*Sref hn)*CB := by
      rw [Xsplit_CBi,CB_Xsplit]
      noncomm_ring

noncomputable def flipT (hn : 2 ≤ n) (t : Fin n → ℂ) : Fin n → ℂ :=
  fun i => if i=zfin hn then -t i else t i

lemma tau_HD (hn : 2 ≤ n) (t : Fin n → ℂ) : tau hn (HD t)=HD (flipT hn t) := by
  ext p q
  by_cases hpq : p=q
  · subst q
    rcases p with i | i <;> by_cases hi : i=zfin hn <;>
      simp [tau,HD,reflect,sign,flipT,hi]
  · have hRef : reflect hn p≠reflect hn q := by
      intro he
      apply hpq
      simpa only [reflect_reflect] using congrArg (reflect hn) he
    change sign hn p*sign hn q*(Matrix.diagonal (Sum.elim t (-t)))
      (reflect hn p) (reflect hn q) = Matrix.diagonal (Sum.elim (flipT hn t) (-flipT hn t)) p q
    rw [Matrix.diagonal_apply_ne _ hRef,Matrix.diagonal_apply_ne _ hpq]
    simp

lemma zfin_ne_ofin (hn : 2 ≤ n) : zfin hn≠ofin hn := by
  intro he
  have hh := congrArg Fin.val he
  simp [zfin,ofin] at hh

noncomputable def nodeSwap (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap (zfin hn) (ofin hn)

lemma nodeSwap_ne_one (hn : 2 ≤ n) : nodeSwap hn≠1 := by
  intro he
  have hh := congrArg (fun p : Equiv.Perm (Fin n) => p (zfin hn)) he
  have hbad : ofin hn=zfin hn := by simpa [nodeSwap] using hh
  exact zfin_ne_ofin hn hbad.symm

lemma tau_neg (hn : 2 ≤ n) (A : Mat (Fin n)) : tau hn (-A)= -tau hn A := by
  simpa only [neg_one_smul] using tau_smul hn (-1) A

lemma tau_simpleVec (hn : 2 ≤ n) (i : Fin n) :
    tau hn (simpleVec hn i : Mat (Fin n)) = (simpleVec hn (nodeSwap hn i) : Mat (Fin n)) := by
  classical
  have h01 := zfin_ne_ofin hn
  have h10 := Ne.symm h01
  by_cases hi0 : i=zfin hn
  · subst i
    simp only [nodeSwap,Equiv.swap_apply_left]
    change tau hn (Q (Sum.inl (ofin hn)) (Sum.inl (zfin hn))) =
      -Q (Sum.inl (ofin hn)) (Sum.inr (zfin hn))
    rw [tau_Q]
    simp [sign,reflect,h10]
  · by_cases hi1 : i=ofin hn
    · subst i
      simp only [nodeSwap,Equiv.swap_apply_right]
      change tau hn (-Q (Sum.inl (ofin hn)) (Sum.inr (zfin hn))) =
        Q (Sum.inl (ofin hn)) (Sum.inl (zfin hn))
      rw [tau_neg,tau_Q]
      simp [sign,reflect,h10]
    · have hiv0 : i.val≠0 := fun he => hi0 (Fin.ext he)
      have hiv1 : i.val≠1 := fun he => hi1 (Fin.ext he)
      have hp0 : prev i≠zfin hn := by
        intro he
        have hh := congrArg Fin.val he
        simp only [prev,zfin,Fin.val_mk] at hh
        omega
      have hs : nodeSwap hn i=i := by simp [nodeSwap,Equiv.swap_apply_of_ne_of_ne,hi0,hi1]
      rw [hs]
      simp only [simpleVec,if_neg hiv0,if_neg hiv1]
      change tau hn (Q (Sum.inl i) (Sum.inl (prev i))) = Q (Sum.inl i) (Sum.inl (prev i))
      rw [tau_Q]
      simp [sign,reflect,hi0,hp0]
end Intertwine

section Reindex
local instance matrixLieRingReindex {κ : Type*} [Fintype κ] [DecidableEq κ] :
    LieRing (Matrix κ κ ℂ) := LieRing.ofAssociativeRing

def idxEquiv (n : ℕ) : Idx (Fin n) ≃ Fin (2*n) :=
  finSumFinEquiv.trans (finCongr (by omega))

noncomputable def reindexAlg (n : ℕ) : Mat (Fin n) ≃ₐ[ℂ] Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (idxEquiv n)

noncomputable def reindexSo (n : ℕ) :
    LieAlgebra.Orthogonal.so (Idx (Fin n)) ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ := by
  apply (skewAdjointMatricesLieSubalgebraEquivTranspose (1 : Mat (Fin n)) (reindexAlg n)
    (fun A => Matrix.transpose_reindex _ _ A)).trans
  apply LieEquiv.ofEq
  rw [map_one]
  rfl

lemma reindexSo_apply (n : ℕ) (A : LieAlgebra.Orthogonal.so (Idx (Fin n)) ℂ) :
    (reindexSo n A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)=reindexAlg n (A : Mat (Fin n)) := rfl

noncomputable def fullEquiv (n : ℕ) :
    DL (Fin n) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ :=
  splitEquiv.trans (reindexSo n)

lemma fullEquiv_apply_split (n : ℕ) (A : DL (Fin n)) :
    (fullEquiv n A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)=
      reindexAlg n (splitEquiv A : Mat (Fin n)) := rfl

lemma fullEquiv_apply (n : ℕ) (A : DL (Fin n)) :
    (fullEquiv n A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)=
      reindexAlg n (CBi*(A : Mat (Fin n))*CB) := by
  rw [fullEquiv_apply_split,splitEquiv_apply]

lemma reindex_Xsplit {n : ℕ} (hn : 2 ≤ n) : reindexAlg n (Xsplit hn)=X n := by
  ext p q
  obtain ⟨p,rfl⟩ := (idxEquiv n).surjective p
  obtain ⟨q,rfl⟩ := (idxEquiv n).surjective q
  simp only [reindexAlg,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  by_cases hpq : p=q
  · subst q
    rw [Xsplit,X,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    rcases p with i | i
    · have hzero : (idxEquiv n (Sum.inl i)).val=0 ↔ i=zfin hn := by
        change i.val=0 ↔ i=zfin hn
        simp only [Fin.ext_iff,zfin,Fin.val_mk]
      simp only [Sum.elim_inl,hzero]
    · have hnonzero : (idxEquiv n (Sum.inr i)).val≠0 := by
        change n+i.val≠0
        omega
      simp [hnonzero]
  · have heq : idxEquiv n p≠idxEquiv n q := fun h => hpq ((idxEquiv n).injective h)
    exact (Matrix.diagonal_apply_ne _ hpq).trans (Matrix.diagonal_apply_ne _ heq).symm

lemma full_intertwine {n : ℕ} (hn : 2 ≤ n) (A B : DL (Fin n))
    (h : tau hn (A : Mat (Fin n))=(B : Mat (Fin n))) :
    sigma n (fullEquiv n A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)=
      (fullEquiv n B : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) := by
  calc
    sigma n (fullEquiv n A : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) =
        reindexAlg n (Xsplit hn*(splitEquiv A : Mat (Fin n))*Xsplit hn) := by
      rw [map_mul,map_mul,reindex_Xsplit]
      rfl
    _ = reindexAlg n (CBi*tau hn (A : Mat (Fin n))*CB) :=
      congrArg (reindexAlg n) (split_intertwine hn A)
    _ = (fullEquiv n B : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) := by
      rw [h,fullEquiv_apply]

lemma fullCartan_stable {n : ℕ} (hn : 2 ≤ n)
    (D : (cartan (ι:=Fin n)).map (fullEquiv n).toLieHom) :
    ∃ D' : (cartan (ι:=Fin n)).map (fullEquiv n).toLieHom,
      sigma n (((D : LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)) =
      (((D' : LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)) := by
  let B : cartan (ι:=Fin n) := ((fullEquiv n).lieSubalgebraMap cartan).symm D
  let t : Fin n → ℂ := fun i => eps i B
  let D' := (fullEquiv n).lieSubalgebraMap cartan (CH (flipT hn t))
  refine ⟨D',?_⟩
  have hB : ((B : DL (Fin n)) : Mat (Fin n))=HD t := diagonal_repr (B : DL (Fin n)) B.property
  have he : tau hn ((B : DL (Fin n)) : Mat (Fin n))=(H (flipT hn t) : Mat (Fin n)) := by
    rw [hB]
    exact tau_HD hn t
  have hs := full_intertwine hn (B : DL (Fin n)) (H (flipT hn t)) he
  have hD : fullEquiv n (B : DL (Fin n))=(D : LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ) :=
    map_subalgebra_symm_val (fullEquiv n) cartan D
  rw [hD] at hs
  exact hs
end Reindex

lemma whole (n : ℕ) (hn : 2 ≤ n) :
    (∀ A ∈ SO n,sigma n A ∈ SO n) ∧
    (∀ A B,sigma n (A*B)=sigma n A*sigma n B) ∧
    (∀ A,sigma n (sigma n A)=A) ∧
    ∃ (h : LieSubalgebra ℂ (LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ))
      (d : Fin n → (h →ₗ[ℂ] ℂ)) (e : Fin n → LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ),
      Pinning h d e ∧
      (∀ H : h,∃ H' : h,sigma n (((H : LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ) :
        Matrix (Fin (2*n)) (Fin (2*n)) ℂ))=
          (((H' : LieAlgebra.Orthogonal.so (Fin (2*n)) ℂ) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ))) ∧
      ∃ p : Equiv.Perm (Fin n),p≠1 ∧
        ∀ i,sigma n (e i : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)=
          (e (p i) : Matrix (Fin (2*n)) (Fin (2*n)) ℂ) := by
  refine ⟨sigma_SO n,sigma_mul n,sigma_involutive n,
    cartan.map (fullEquiv n).toLieHom,
    (fun i => weightsEquiv (fullEquiv n) cartan (simple hn i)),
    (fun i => fullEquiv n (simpleVec hn i)),
    pinning_transport (fullEquiv n) cartan (simple hn) (simpleVec hn) (model_pinning hn),
    fullCartan_stable hn,nodeSwap hn,nodeSwap_ne_one hn,?_⟩
  intro i
  exact full_intertwine hn (simpleVec hn i) (simpleVec hn (nodeSwap hn i)) (tau_simpleVec hn i)

end D8Pinning

/-- The explicit order-two automorphism preserves the constructed type-D pinning. -/
theorem OMA.solution : type_of% @OMA.S_mo_376699.main := by
  intro n hn
  exact D8Pinning.whole n hn
