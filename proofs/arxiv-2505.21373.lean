import OMAStatements.S_arxiv_2505_21373

/-!
Source: Dušan Đorđević, Danica Kosanović, Jovana Nikolić and Zoran Petrić,
Restricted (2+1)-TQFTs supported by thickened and solid tori,
arXiv2505.21373v2, Definition2.19 and Lemma2.20.
https://arxiv.org/html/2505.21373v2#S2.SS5
Preprint; v2 incorporates referee comments, but no final refereed
publication verified.
Uses: unchanged canonical statement, credited there to @yhay81;
generic Mathlib integer congruence, matrix inverse and relation closure.
No external same-target Lean proof or other agent mathematical note used.

Equality-or-inverse modulo p is transitive by comparing q*r*s. Generating
moves preserve it and determinant1. Conversely, same-column SL2 matrices
differ by a unipotent right factor; a congruent lower-left entry adds one
left factor. An inverse congruence is realized by reflection and one such
move, with explicit coefficient and no division by p. The construction
also covers p0 and negativep, retaining the root's original hypotheses.
Only this matrix criterion is asserted, not a faithful full TQFT.
-/

namespace OMA.Lens250521373
open Matrix

open OMA.S_arxiv_2505_21373

def Qrel (p q r : ℤ) : Prop := Int.ModEq p q r ∨ Int.ModEq p (q*r) 1

def R (A B : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A 0 0=B 0 0 ∧ Qrel (A 0 0) (A 1 0) (B 1 0)

lemma qrel_trans {p q r s : ℤ} (h : Qrel p q r) (k : Qrel p r s) : Qrel p q s := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · exact Or.inr ((h.mul_right s).trans k)
  · exact Or.inr ((k.mul_left q).symm.trans h)
  · have h1 : Int.ModEq p ((q*r)*s) s := by simpa using h.mul_right s
    have h2 : Int.ModEq p ((q*r)*s) q := by simpa [mul_assoc] using k.mul_left q
    exact Or.inl (h2.symm.trans h1)

lemma r_trans {A B C : Matrix (Fin 2) (Fin 2) ℤ} (h : R A B) (k : R B C) : R A C := by
  refine ⟨h.1.trans k.1,?_⟩
  have k' : Qrel (A 0 0) (B 1 0) (C 1 0) := by rw [h.1]; exact k.2
  exact qrel_trans h.2 k'

lemma det_equation (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det=1) :
    A 0 0*A 1 1-A 0 1*A 1 0=1 := by simpa only [Matrix.det_fin_two] using h

lemma reflection_form (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det=1) :
    OMA.S_arxiv_2505_21373.J*A⁻¹*OMA.S_arxiv_2505_21373.J=!![A 0 0,-A 1 0;-A 0 1,A 1 1] := by
  have hi : A⁻¹=A.adjugate := by rw [Matrix.inv_def,h]; simp
  rw [hi,Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_arxiv_2505_21373.J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

lemma reflection_det (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det=1) :
    (OMA.S_arxiv_2505_21373.J*A⁻¹*OMA.S_arxiv_2505_21373.J).det=1 := by
  rw [reflection_form A h,Matrix.det_fin_two]
  simpa [mul_comm] using det_equation A h

lemma step_sound {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det=1) (h : OneStep A B) :
    B.det=1 ∧ R A B := by
  rcases h with ⟨n,k,rfl⟩|rfl
  · refine ⟨?_,?_,Or.inl ?_⟩
    · rw [Matrix.det_mul,Matrix.det_mul,hA]
      norm_num [DbNeg,DaPow,Matrix.det_fin_two]
    · simp [DbNeg,DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨n,?_⟩
      simp [DbNeg,DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      ring
  · refine ⟨reflection_det A hA,?_,Or.inr ?_⟩
    · rw [reflection_form A hA]
      rfl
    · rw [reflection_form A hA]
      change Int.ModEq (A 0 0) (A 1 0*(-A 0 1)) 1
      apply Int.modEq_iff_dvd.mpr
      refine ⟨A 1 1,?_⟩
      nlinarith only [det_equation A hA]

lemma chain_sound {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : Relation.ReflTransGen OneStep A B) (hA : A.det=1) : B.det=1 ∧ R A B := by
  induction h with
  | refl => exact ⟨hA,rfl,Or.inl (Int.ModEq.refl _)⟩
  | tail h hstep ih =>
    obtain ⟨hB,hAB⟩ := ih
    obtain ⟨hC,hBC⟩ := step_sound hB hstep
    exact ⟨hC,r_trans hAB hBC⟩

lemma same_column (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det=1) (hB : B.det=1)
    (hp : A 0 0=B 0 0) (hq : A 1 0=B 1 0) : ∃ k : ℤ, B=A*DaPow k := by
  let k := A 1 1*B 0 1-A 0 1*B 1 1
  have hdA := det_equation A hA
  have hdB : A 0 0*B 1 1-B 0 1*A 1 0=1 := by
    simpa only [← hp,← hq] using det_equation B hB
  refine ⟨k,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using hp.symm
  · simp [DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    dsimp only [k]
    linear_combination -(B 0 1)*hdA+(A 0 1)*hdB
  · simpa [DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using hq.symm
  · simp [DaPow,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    dsimp only [k]
    linear_combination -(B 1 1)*hdA+(A 1 1)*hdB

lemma congruent_step (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det=1) (hB : B.det=1)
    (hp : A 0 0=B 0 0) (hq : Int.ModEq (A 0 0) (A 1 0) (B 1 0)) : OneStep A B := by
  obtain ⟨n,hn⟩ := hq.dvd
  let C := DbNeg n*A
  have hC : C.det=1 := by
    dsimp only [C]
    rw [Matrix.det_mul,hA]
    norm_num [DbNeg,Matrix.det_fin_two]
  have hCp : C 0 0=B 0 0 := by
    simpa [C,DbNeg,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using hp
  have hCq : C 1 0=B 1 0 := by
    simp [C,DbNeg,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    nlinarith only [hn]
  obtain ⟨k,hk⟩ := same_column C B hC hB hCp hCq
  exact Or.inl ⟨n,k,hk⟩

lemma complete (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det=1) (hB : B.det=1)
    (h : R A B) : Relation.ReflTransGen OneStep A B := by
  rcases h with ⟨hp,hq|hq⟩
  · exact .single (congruent_step A B hA hB hp hq)
  · let C := OMA.S_arxiv_2505_21373.J*A⁻¹*OMA.S_arxiv_2505_21373.J
    have hC : C.det=1 := reflection_det A hA
    have hCp : C 0 0=B 0 0 := by
      dsimp only [C]
      rw [reflection_form A hA]
      exact hp
    obtain ⟨m,hm⟩ := hq.dvd
    have hCq : Int.ModEq (C 0 0) (C 1 0) (B 1 0) := by
      dsimp only [C]
      rw [reflection_form A hA]
      change Int.ModEq (A 0 0) (-A 0 1) (B 1 0)
      apply Int.modEq_iff_dvd.mpr
      refine ⟨A 1 1*B 1 0+A 0 1*m,?_⟩
      linear_combination -(B 1 0)*(det_equation A hA)+(A 0 1)*hm
    have hAC : Relation.ReflTransGen OneStep A C :=
      Relation.ReflTransGen.single (Or.inr rfl)
    exact hAC.trans (Relation.ReflTransGen.single (congruent_step C B hC hB hCp hCq))

theorem full_target : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A.det=1 → B.det=1 →
    0 ≤ A 0 0 → 0 ≤ B 0 0 →
    (Relation.ReflTransGen OneStep A B ↔
      A 0 0=B 0 0 ∧ (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨
        Int.ModEq (A 0 0) (A 1 0*B 1 0) 1)) := by
  intro A B hA hB _ _
  exact ⟨fun h => (chain_sound h hA).2,complete A B hA hB⟩

end OMA.Lens250521373

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main :=
  OMA.Lens250521373.full_target
