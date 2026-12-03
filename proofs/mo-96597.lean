import OMAStatements.S_mo_96597
open scoped BigOperators
namespace D8Query
noncomputable section
open Matrix

def constraints {n k : ℕ} (q : Fin k → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun v i := q i ⬝ᵥ v
  map_add' x y := by ext i; exact dotProduct_add _ _ _
  map_smul' c x := by ext i; exact dotProduct_smul _ _ _

lemma kernel_vector {n k : ℕ} (q : Fin k → Fin n → ℝ) (hk : k < n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, q i ⬝ᵥ v = 0 := by
  have hh : LinearMap.ker (constraints q) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨v,hv,hv0⟩ := (LinearMap.ker (constraints q)).ne_bot_iff.mp hh
  refine ⟨v,hv0,?_⟩
  intro i
  have he : constraints q v = 0 := hv
  exact congrFun he i

lemma two_support {n k : ℕ} (q : Fin k → Fin n → ℝ) (hk : k+2 ≤ n) :
    ∃ v : Fin n → ℝ, (∀ t, q t ⬝ᵥ v = 0) ∧
      ∃ i j : Fin n, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 := by
  classical
  obtain ⟨v,hv0,hvq⟩ := kernel_vector q (by omega)
  have hi : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  obtain ⟨i,hi⟩ := hi
  by_cases hh : ∃ j, j ≠ i ∧ v j ≠ 0
  · obtain ⟨j,hji,hj⟩ := hh
    exact ⟨v,hvq,i,j,hji.symm,hi,hj⟩
  · let q' : Fin (k+1) → Fin n → ℝ := Fin.lastCases (Pi.single i 1) q
    obtain ⟨w,hw0,hwq⟩ := kernel_vector q' (by omega)
    have hwi : w i = 0 := by simpa [q'] using hwq (Fin.last k)
    have hj : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hw0 (funext h)
    obtain ⟨j,hj⟩ := hj
    have hji : j ≠ i := by intro h; subst j; exact hj hwi
    have hvj : v j = 0 := by simpa [hji] using not_exists.mp hh j
    refine ⟨v+w,?_,i,j,hji.symm,?_,?_⟩
    · intro t
      have hw := hwq (Fin.castSucc t)
      simp only [q',Fin.lastCases_castSucc] at hw
      rw [dotProduct_add,hvq,hw,add_zero]
    · simpa [hwi] using hi
    · simpa [hvj] using hj

def norm2 {n : ℕ} (v : Fin n → ℝ) : ℝ := v ⬝ᵥ v

def outer {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecMulVec v v

def house {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / norm2 v) • outer v

lemma outer_square {n : ℕ} (v : Fin n → ℝ) : outer v * outer v = norm2 v • outer v := by
  ext i j
  simp only [outer,Matrix.mul_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = ∑ k : Fin n, (v i*v j)*(v k*v k) := by apply Finset.sum_congr rfl; intro k _; ring
    _ = (v i*v j)*(∑ k : Fin n,v k*v k) := (Finset.mul_sum _ _ _).symm
    _ = _ := by simp only [norm2,dotProduct];ring

lemma outer_transpose {n : ℕ} (v : Fin n → ℝ) : (outer v).transpose = outer v := by
  ext i j
  exact mul_comm _ _

lemma house_transpose {n : ℕ} (v : Fin n → ℝ) : (house v).transpose = house v := by
  simp [house,outer_transpose]

lemma house_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    house v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hn : norm2 v ≠ 0 := by simpa [norm2] using (dotProduct_self_eq_zero.not.mpr hv)
  apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
  rw [house_transpose]
  unfold house
  simp only [mul_sub,sub_mul,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,
    outer_square,smul_smul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hn]
  ring

lemma house_fix {n : ℕ} (v q : Fin n → ℝ) (hq : v ⬝ᵥ q = 0) : (house v).mulVec q = q := by
  ext i
  simp [house,outer,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,hq]

def weight {n : ℕ} (lam x : Fin n → ℝ) : ℝ := ∑ i,lam i * x i ^ 2

def colSq {n : ℕ} (lam : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  weight lam (fun i => W i j)

lemma weight_sub_smul {n : ℕ} (lam x v : Fin n → ℝ) (c : ℝ) :
    weight lam (x-c • v) = weight lam x - 2*c*(∑ i,lam i*x i*v i)+c^2*weight lam v := by
  calc
    _ = ∑ i : Fin n,(lam i*x i^2-2*c*(lam i*x i*v i)+c^2*(lam i*v i^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by
      simp only [weight,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

lemma weight_single {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    weight lam (Pi.single j 1) = lam j := by
  classical
  simp [weight,Pi.single_apply]

lemma house_col {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    (fun i => house v i j) = Pi.single j 1 - ((2/norm2 v)*v j) • v := by
  classical
  funext i
  by_cases h : i=j
  · subst j
    simp [house,outer,Matrix.one_apply,Matrix.vecMulVec_apply,Pi.single_apply]
    ring
  · simp [house,outer,Matrix.one_apply,Matrix.vecMulVec_apply,Pi.single_apply,h,Ne.symm h]
    ring

lemma colSq_one {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) : colSq lam 1 j = lam j := by
  classical
  simp [colSq,weight,Matrix.one_apply,eq_comm]

lemma colSq_house {n : ℕ} (lam v : Fin n → ℝ) (hv : v ≠ 0) (j : Fin n) :
    norm2 v ^ 2 * (colSq lam (house v) j-lam j) =
      4*v j^2*(weight lam v-norm2 v*lam j) := by
  classical
  have hn : norm2 v ≠ 0 := by simpa [norm2] using (dotProduct_self_eq_zero.not.mpr hv)
  rw [colSq,house_col,weight_sub_smul,weight_single]
  have hx : (∑ i : Fin n,lam i*((Pi.single j (1:ℝ) : Fin n → ℝ) i)*v i) = lam j*v j := by
    simp [Pi.single_apply]
  rw [hx]
  field_simp [hn]
  ring

lemma changed_column {n : ℕ} (lam v : Fin n → ℝ) (hl : Function.Injective lam)
    (i j : Fin n) (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ t : Fin n, colSq lam (house v) t ≠ lam t := by
  by_contra! h
  have hv : v ≠ 0 := by intro he;exact hi (congrFun he i)
  have hn : norm2 v ≠ 0 := by simpa [norm2] using (dotProduct_self_eq_zero.not.mpr hv)
  have he (r : Fin n) (hr : v r ≠ 0) : weight lam v = norm2 v*lam r := by
    have hh := colSq_house lam v hv r
    rw [h r,sub_self,mul_zero] at hh
    have hz : weight lam v-norm2 v*lam r = 0 :=
      (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr))
    exact sub_eq_zero.mp hz
  exact hij (hl (mul_left_cancel₀ hn ((he i hi).symm.trans (he j hj))))

lemma colSq_nonneg {n : ℕ} (lam : Fin n → ℝ) (hl : ∀ i,0 ≤ lam i)
    (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : 0 ≤ colSq lam W j := by
  unfold colSq weight
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hl i) (sq_nonneg _))

lemma colNorms_squared {n : ℕ} (sig : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    OMA.S_mo_96597.colNorms sig W j ^ 2 = colSq (fun r => sig r ^ 2) W j := by
  have hh : OMA.S_mo_96597.colNorms sig W j = Real.sqrt (colSq (fun r => sig r^2) W j) := by
    simp [OMA.S_mo_96597.colNorms,colSq,weight,Matrix.diagonal_mul,mul_pow]
  rw [hh,Real.sq_sqrt (colSq_nonneg _ (fun r => sq_nonneg _) W j)]

lemma norms_house_ne {n : ℕ} (sig v : Fin n → ℝ)
    (hs : Function.Injective (fun i => sig i^2))
    (i j : Fin n) (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    OMA.S_mo_96597.colNorms sig (house v) ≠ OMA.S_mo_96597.colNorms sig 1 := by
  intro he
  obtain ⟨t,ht⟩ := changed_column (fun r => sig r^2) v hs i j hij hi hj
  apply ht
  have hh := congrArg (fun f : Fin n → ℝ => f t^2) he
  rw [colNorms_squared,colNorms_squared,colSq_one] at hh
  exact hh

lemma answer_one {n : ℕ} (q : Bool × (Fin n → ℝ)) :
    OMA.S_mo_96597.answer (1 : Matrix (Fin n) (Fin n) ℝ) q = q.2 := by
  simp [OMA.S_mo_96597.answer]

lemma trace_length {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ)) (t : ℕ) :
    (OMA.S_mo_96597.transcript W step t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [OMA.S_mo_96597.transcript,ih]

lemma trace_equal_house {n k : ℕ} (v : Fin n → ℝ)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (hv : ∀ t : Fin k,v ⬝ᵥ (step (OMA.S_mo_96597.transcript 1 step t.val)).2 = 0) :
    OMA.S_mo_96597.transcript (house v) step k = OMA.S_mo_96597.transcript 1 step k := by
  have ha (t : ℕ) (ht : t < k) :
      OMA.S_mo_96597.answer (house v) (step (OMA.S_mo_96597.transcript 1 step t)) =
        OMA.S_mo_96597.answer 1 (step (OMA.S_mo_96597.transcript 1 step t)) := by
    rw [answer_one]
    have hf := house_fix v (step (OMA.S_mo_96597.transcript 1 step t)).2 (hv ⟨t,ht⟩)
    simp only [OMA.S_mo_96597.answer,house_transpose]
    split_ifs <;> exact hf
  have he : ∀ t : ℕ,t ≤ k → OMA.S_mo_96597.transcript (house v) step t = OMA.S_mo_96597.transcript 1 step t := by
    intro t
    induction t with
    | zero => intro _;rfl
    | succ t ih =>
        intro ht
        rw [OMA.S_mo_96597.transcript,OMA.S_mo_96597.transcript,ih (by omega),ha t (by omega)]
  exact he k le_rfl

lemma lower {n : ℕ} (sig : Fin n → ℝ) (hs : Function.Injective (fun i => sig i^2))
    (k : ℕ) (hk : k+2 ≤ n)
    (step : List (Fin n → ℝ) → Bool × (Fin n → ℝ))
    (output : List (Fin n → ℝ) → Fin n → ℝ) : ¬ OMA.S_mo_96597.Computes sig k step output := by
  intro hc
  let q : Fin k → Fin n → ℝ := fun t => (step (OMA.S_mo_96597.transcript 1 step t.val)).2
  obtain ⟨v,hvq,i,j,hij,hi,hj⟩ := two_support q hk
  have hv0 : v ≠ 0 := by intro he;exact hi (congrFun he i)
  have hv : ∀ t : Fin k,v ⬝ᵥ (step (OMA.S_mo_96597.transcript 1 step t.val)).2 = 0 := by
    intro t
    rw [dotProduct_comm]
    exact hvq t
  have htrace := trace_equal_house v step hv
  have hI := hc 1 (by apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr;simp)
  have hR := hc (house v) (house_orthogonal v hv0)
  apply norms_house_ne sig v hs i j hij hi hj
  calc
    OMA.S_mo_96597.colNorms sig (house v) = output (OMA.S_mo_96597.transcript (house v) step k) := hR.symm
    _ = output (OMA.S_mo_96597.transcript 1 step k) := congrArg output htrace
    _ = OMA.S_mo_96597.colNorms sig 1 := hI

def schedule (s : ℕ) (t : ℕ) : Bool × (Fin (s+1) → ℝ) :=
  (true,if h : t < s then Pi.single (Fin.castSucc ⟨t,h⟩) 1 else 0)

def rowStep (s : ℕ) (a : List (Fin (s+1) → ℝ)) : Bool × (Fin (s+1) → ℝ) :=
  schedule s a.length

lemma trace_schedule {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (q : ℕ → Bool × (Fin n → ℝ)) (k : ℕ) :
    OMA.S_mo_96597.transcript W (fun a => q a.length) k = (List.range k).map (fun t => OMA.S_mo_96597.answer W (q t)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OMA.S_mo_96597.transcript,ih,List.range_succ]

lemma row_trace (s : ℕ) (W : Matrix (Fin (s+1)) (Fin (s+1)) ℝ) (i : Fin s) :
    (OMA.S_mo_96597.transcript W (rowStep s) s).getD i.val 0 = fun j => W (Fin.castSucc i) j := by
  classical
  let L : List (Fin (s+1) → ℝ) := (List.range s).map (fun t => OMA.S_mo_96597.answer W (schedule s t))
  have htrace : OMA.S_mo_96597.transcript W (rowStep s) s = L := trace_schedule W (schedule s) s
  have he := congrArg (fun a : List (Fin (s+1) → ℝ) => a.getD i.val 0) htrace
  have hlt : i.val < L.length := by simpa [L] using i.isLt
  have hp : L.getD i.val 0 = OMA.S_mo_96597.answer W (schedule s i.val) :=
    (List.getD_eq_getElem L (0 : Fin (s+1) → ℝ) hlt).trans (by simp [L])
  refine he.trans (hp.trans ?_)
  funext j
  simp [schedule,i.isLt,OMA.S_mo_96597.answer,Matrix.mulVec,dotProduct,Pi.single_apply]

lemma norms_as_sqrt {n : ℕ} (sig : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    OMA.S_mo_96597.colNorms sig W j = Real.sqrt (colSq (fun r => sig r^2) W j) := by
  simp [OMA.S_mo_96597.colNorms,colSq,weight,Matrix.diagonal_mul,mul_pow]

lemma reconstruct (s : ℕ) (sig : Fin (s+1) → ℝ)
    (W : Matrix (Fin (s+1)) (Fin (s+1)) ℝ)
    (hW : W ∈ Matrix.orthogonalGroup (Fin (s+1)) ℝ) (j : Fin (s+1)) :
    colSq (fun r => sig r^2) W j =
      (∑ i : Fin s,sig (Fin.castSucc i)^2*W (Fin.castSucc i) j^2)+
      sig (Fin.last s)^2*(1-∑ i : Fin s,W (Fin.castSucc i) j^2) := by
  have hm := (Matrix.mem_orthogonalGroup_iff' (Fin (s+1)) ℝ).mp hW
  have hn : (∑ i : Fin (s+1),W i j^2) = 1 := by
    have he := congrArg (fun A : Matrix (Fin (s+1)) (Fin (s+1)) ℝ => A j j) hm
    simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two] using he
  rw [Fin.sum_univ_castSucc] at hn
  have hl : W (Fin.last s) j^2 = 1-∑ i : Fin s,W (Fin.castSucc i) j^2 := by linarith
  change (∑ i : Fin (s+1),sig i^2*W i j^2) = _
  rw [Fin.sum_univ_castSucc,hl]

def rowOut {s : ℕ} (sig : Fin (s+1) → ℝ) (a : List (Fin (s+1) → ℝ))
    (j : Fin (s+1)) : ℝ :=
  Real.sqrt ((∑ i : Fin s,sig (Fin.castSucc i)^2*(a.getD i.val 0 j)^2)+
    sig (Fin.last s)^2*(1-∑ i : Fin s,(a.getD i.val 0 j)^2))

lemma upper_succ (s : ℕ) (sig : Fin (s+1) → ℝ) :
    ∃ step output,OMA.S_mo_96597.Computes sig s step output := by
  refine ⟨rowStep s,rowOut sig,?_⟩
  intro W hW
  funext j
  simp only [rowOut]
  simp_rw [row_trace]
  rw [norms_as_sqrt,reconstruct s sig W hW j]

lemma upper {n : ℕ} (sig : Fin n → ℝ) :
    ∃ step output,OMA.S_mo_96597.Computes sig (n-1) step output := by
  cases n with
  | zero =>
      refine ⟨fun _ => (false,0),fun _ => 0,?_⟩
      intro W hW
      funext j
      exact Fin.elim0 j
  | succ s => simpa using upper_succ s sig

lemma whole :
    ∀ (n : ℕ) (sig : Fin n → ℝ),Function.Injective (fun i => sig i^2) →
      (∃ step output,OMA.S_mo_96597.Computes sig (n-1) step output) ∧
      ∀ k,k+2 ≤ n → ∀ step output,¬OMA.S_mo_96597.Computes sig k step output := by
  intro n sig hs
  exact ⟨upper sig,fun k hk step output => lower sig hs k hk step output⟩

end
end D8Query

theorem OMA.solution : type_of% @OMA.S_mo_96597.main := by
  exact D8Query.whole
