import OMAStatements.S_arxiv_2109_14504

/-!
Source: Aicke Hinrichs, Joscha Prochno and Mathias Sonnleitner, Random
sections of lp-ellipsoids, optimal recovery and Gelfand numbers of diagonal
operators, Journal of Approximation Theory293(2023),105919,
DOI10.1016/j.jat.2023.105919 (refereed), Lemma3.
https://arxiv.org/html/2109.14504v2#S3.SS1
Uses: unchanged canonical statement and generic Mathlib module, norm,
complete-lattice and ENNReal arithmetic facts. No other agent's proof or
mathematical note is used. All submitted proof code is new.

The lower bound applies quasi-triangle to the two errors at x and -x,
cancels2, and handles infinite error separately before using toNNReal.
The upper bound chooses a point of each nonempty information fiber;
its difference from x is CK times a point of the kernel section.
All suprema/infima remain in ENNReal. No boundedness, extremum attainment
or measurability assumption is added. This is the exact universal
recovery lemma, not the abstract's random-section asymptotic conjecture.
-/

namespace OMA.Recovery210914504
open OMA.S_arxiv_2109_14504
open scoped NNReal ENNReal

lemma pair_bound {m : ℕ} (q : V m → ℝ≥0) (CX T : ℝ≥0)
    (hhom : ∀ (a : ℝ) x, q (a • x)=‖a‖₊*q x)
    (htri : ∀ x y, q (x+y) ≤ CX*(q x+q y)) (x y : V m)
    (hplus : q (x-y) ≤ T) (hminus : q (-x-y) ≤ T) : q x ≤ CX*T := by
  have hneg (u : V m) : q (-u)=q u := by simpa using hhom (-1) u
  have htwo : q ((2 : ℝ) • x)=2*q x := by simpa using hhom 2 x
  have hsum : (x-y)+ -(-x-y)=(2 : ℝ) • x := by rw [two_smul]; abel
  have hh := htri (x-y) (-(-x-y))
  rw [hsum,htwo,hneg] at hh
  have hu : CX*(q (x-y)+q (-x-y)) ≤ 2*(CX*T) := by
    calc
      _ ≤ CX*(T+T) := mul_le_mul_right (add_le_add hplus hminus) CX
      _=2*(CX*T) := by ring
  exact le_of_mul_le_mul_left (hh.trans hu) (by norm_num : 0 < (2 : ℝ≥0))

lemma lower_bound {m n : ℕ} (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CX : ℝ≥0) (hCX : 0 < CX)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hhom : ∀ (a : ℝ) x, q (a • x)=‖a‖₊*q x)
    (htri : ∀ x y, q (x+y) ≤ CX*(q x+q y)) :
    (CX : ℝ≥0∞)⁻¹*sectionRadius K N q ≤ recoveryError K N q := by
  unfold recoveryError
  refine le_iInf (fun φ => ?_)
  let E : ℝ≥0∞ := ⨆ (x : V m) (_ : x ∈ K), (q (x-φ (N x)) : ℝ≥0∞)
  change _ ≤ E
  by_cases hE : E=∞
  · simp [hE]
  have hbound (x : V m) (hx : x ∈ K) : q (x-φ (N x)) ≤ E.toNNReal := by
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_toNNReal hE]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hR : sectionRadius K N q ≤ (CX : ℝ≥0∞)*(E.toNNReal : ℝ≥0∞) := by
    unfold sectionRadius
    refine iSup_le (fun x => iSup_le (fun hx => ?_))
    have hker : N x=0 := LinearMap.mem_ker.mp hx.2
    have hmker : N (-x)=0 := by simp [hker]
    have hq := pair_bound q CX E.toNNReal hhom htri x (φ 0)
      (by simpa only [hker] using hbound x hx.1)
      (by simpa only [hmker] using hbound (-x) (hsym x hx.1))
    exact_mod_cast hq
  calc
    _ ≤ (CX : ℝ≥0∞)⁻¹*((CX : ℝ≥0∞)*(E.toNNReal : ℝ≥0∞)) :=
      mul_le_mul_right hR _
    _=E := by
      rw [ENNReal.inv_mul_cancel_left (by exact_mod_cast hCX.ne') ENNReal.coe_ne_top,
        ENNReal.coe_toNNReal hE]

lemma upper_bound {m n : ℕ} (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CK : ℝ≥0) (hCK : 2 ≤ CK)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, x+y=(CK : ℝ) • z)
    (hhom : ∀ (a : ℝ) x, q (a • x)=‖a‖₊*q x) :
    recoveryError K N q ≤ (CK : ℝ≥0∞)*sectionRadius K N q := by
  classical
  let φ : V n → V m := fun y => if hy : ∃ z, z ∈ K ∧ N z=y then hy.choose else 0
  have hφ (y : V n) (hy : ∃ z, z ∈ K ∧ N z=y) : φ y ∈ K ∧ N (φ y)=y := by
    simpa only [φ,dif_pos hy] using hy.choose_spec
  have hCKpos : 0 < (CK : ℝ) := by
    have hh : (0 : ℝ≥0) < CK := lt_of_lt_of_le (by norm_num) hCK
    exact_mod_cast hh
  have hnorm : ‖(CK : ℝ)‖₊=CK := by ext; simp
  unfold recoveryError
  refine (iInf_le (fun ψ : V n → V m =>
    ⨆ (x : V m) (_ : x ∈ K), (q (x-ψ (N x)) : ℝ≥0∞)) φ).trans ?_
  refine iSup_le (fun x => iSup_le (fun hx => ?_))
  have hp := hφ (N x) ⟨x,hx,rfl⟩
  obtain ⟨z,hz,heq⟩ := hadd x hx (-(φ (N x))) (hsym _ hp.1)
  have hdiff : x-φ (N x)=(CK : ℝ) • z := by simpa only [sub_eq_add_neg] using heq
  have hker : N z=0 := by
    have hh : (CK : ℝ) • N z=0 := by
      rw [← N.map_smul, ← hdiff, map_sub, hp.2, sub_self]
    exact (smul_eq_zero.mp hh).resolve_left hCKpos.ne'
  have hq : q (x-φ (N x))=CK*q z := by rw [hdiff,hhom,hnorm]
  have hzR : (q z : ℝ≥0∞) ≤ sectionRadius K N q := by
    unfold sectionRadius
    exact le_iSup_of_le z (le_iSup_of_le ⟨hz,LinearMap.mem_ker.mpr hker⟩ le_rfl)
  calc
    (q (x-φ (N x)) : ℝ≥0∞)=(CK : ℝ≥0∞)*(q z : ℝ≥0∞) := by rw [hq,ENNReal.coe_mul]
    _ ≤ (CK : ℝ≥0∞)*sectionRadius K N q :=
      mul_le_mul_right hzR _

theorem full_target : ∀ (m n : ℕ) (K : Set (V m)) (N : V m →ₗ[ℝ] V n)
    (q : V m → ℝ≥0) (CK CX : ℝ≥0),
    2 ≤ CK → 0 < CX → (∀ x ∈ K, -x ∈ K) →
    (∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, x+y=(CK : ℝ) • z) →
    (∀ x, q x=0 ↔ x=0) → (∀ (a : ℝ) x, q (a • x)=‖a‖₊*q x) →
    (∀ x y, q (x+y) ≤ CX*(q x+q y)) →
    (CX : ℝ≥0∞)⁻¹*sectionRadius K N q ≤ recoveryError K N q ∧
      recoveryError K N q ≤ (CK : ℝ≥0∞)*sectionRadius K N q := by
  intro m n K N q CK CX hCK hCX hsym hadd _ hhom htri
  exact ⟨lower_bound K N q CX hCX hsym hhom htri, upper_bound K N q CK hCK hsym hadd hhom⟩

end OMA.Recovery210914504

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main :=
  OMA.Recovery210914504.full_target
