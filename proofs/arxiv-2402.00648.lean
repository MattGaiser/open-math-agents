import OMAStatements.S_arxiv_2402_00648

-- Proof by MattGaiser.

namespace X1Mobius

noncomputable section
open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

def wr {T : Type*} [CommRing T] (a : T) (f g : T[X]) : T[X] :=
  C a * (f.derivative * g) - f * g.derivative

lemma deg_step {f : K[X]} {k : ℕ} (h : f.natDegree ≤ k+1)
    (hz : f.coeff (k+1) = 0) : f.natDegree ≤ k := by
  by_contra! hn
  have eq : f.natDegree = k+1 := by omega
  have hf : f ≠ 0 := by intro hh; simp [hh] at eq
  have := leadingCoeff_ne_zero.mpr hf
  rw [← coeff_natDegree, eq, hz] at this
  contradiction

lemma wr_bound (a : K) {f g : K[X]} {i j : ℕ}
    (hf : f.natDegree ≤ i+1) (hg : g.natDegree ≤ j+1) :
    (wr a f g).natDegree ≤ i+j+1 := by
  have hf' : f.derivative.natDegree ≤ i := by rw [natDegree_derivative]; omega
  have hg' : g.derivative.natDegree ≤ j := by rw [natDegree_derivative]; omega
  apply (natDegree_sub_le _ _).trans (max_le _ _)
  · exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))
  · exact natDegree_mul_le.trans (by omega)

lemma wr_coeff (a : K) {f g : K[X]} {i j : ℕ}
    (hf : f.natDegree ≤ i+1) (hg : g.natDegree ≤ j+1) :
    (wr a f g).coeff (i+j+1) =
      (a*((i:K)+1)-((j:K)+1))*f.coeff (i+1)*g.coeff (j+1) := by
  have hf' : f.derivative.natDegree ≤ i := by rw [natDegree_derivative]; omega
  have hg' : g.derivative.natDegree ≤ j := by rw [natDegree_derivative]; omega
  have h1 := coeff_mul_add_eq_of_natDegree_le hf' hg
  have h2 := coeff_mul_add_eq_of_natDegree_le hf hg'
  rw [show i + (j+1) = i+j+1 by omega] at h1
  rw [show i+1+j = i+j+1 by omega] at h2
  simp only [wr, coeff_sub, coeff_C_mul, h1, h2, coeff_derivative]
  ring

lemma profile_bound (k : ℕ) {f g : K[X]} (hf : f.natDegree ≤ k+2)
    (hg : g.natDegree ≤ 2*k+4) : (wr 2 f g).natDegree ≤ 3*k+4 := by
  have hg' : g.natDegree ≤ (2*k+3)+1 := by omega
  have h := wr_bound (2:K) (i:=k+1) (j:=2*k+3) hf hg'
  have e := wr_coeff (2:K) (i:=k+1) (j:=2*k+3) hf hg'
  rw [show k+1+(2*k+3)+1 = (3*k+4)+1 by omega] at h e
  apply deg_step h
  rw [e]
  push_cast
  ring

lemma wr_exact (a : K) {f g : K[X]} {i j : ℕ} (hf : f.natDegree = i+1)
    (hg : g.natDegree = j+1) (hne : a*((i:K)+1)-((j:K)+1) ≠ 0) :
    (wr a f g).natDegree = i+j+1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (wr_bound _ hf.le hg.le)
  rw [wr_coeff _ hf.le hg.le, ← hf, ← hg, coeff_natDegree, coeff_natDegree]
  have hfn : f ≠ 0 := by intro h; simp [h] at hf
  have hgn : g ≠ 0 := by intro h; simp [h] at hg
  exact mul_ne_zero (mul_ne_zero hne (leadingCoeff_ne_zero.mpr hfn)) (leadingCoeff_ne_zero.mpr hgn)

def Simple (f : K[X]) : Prop := ∀ t, f.eval t = 0 → f.derivative.eval t ≠ 0

def DisjointRoots (f g : K[X]) : Prop := ∀ t, f.eval t = 0 → g.eval t ≠ 0

lemma avoid_finite (F : Finset K) : ∃ z : K, z ∉ F := Infinite.exists_notMem_finset F

lemma shift_bad {f : K[X]} (hf : f.derivative ≠ 0) :
    ∃ bad : Finset K, ∀ s ∉ bad, Simple (f + C s) := by
  classical
  refine ⟨f.derivative.roots.toFinset.image (fun t => - f.eval t), ?_⟩
  intro s hs t h hn
  simp only [eval_add, eval_C] at h
  simp only [derivative_add, derivative_C, add_zero] at hn
  apply hs
  exact mem_image.mpr ⟨t, by simpa [Polynomial.mem_roots hf, Polynomial.IsRoot] using hn, by linear_combination -h⟩

lemma pencil_bad {f g : K[X]} (hcop : DisjointRoots g f)
    (hw : wr 1 f g ≠ 0) :
    ∃ bad : Finset K, ∀ s ∉ bad, Simple (f - C s * g) := by
  classical
  refine ⟨(wr 1 f g).roots.toFinset.image (fun t => f.eval t / g.eval t), ?_⟩
  intro s hs t eq der
  simp only [eval_sub, eval_mul, eval_C] at eq
  simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at der
  have hgz : g.eval t ≠ 0 := by
    intro hz
    exact hcop t hz (by simpa [hz] using eq)
  have hz : (wr 1 f g).eval t = 0 := by
    simp only [wr, map_one, one_mul, eval_sub, eval_mul]
    linear_combination (g.eval t)*der - (g.derivative.eval t)*eq
  apply hs
  exact mem_image.mpr ⟨t, by simpa [Polynomial.mem_roots hw, Polynomial.IsRoot] using hz,
    (div_eq_iff hgz).mpr (by linear_combination eq)⟩

lemma finite_pencil_values (f g : K[X]) (F : Finset K) (hcop : DisjointRoots g f) :
    ∃ bad : Finset K, ∀ s ∉ bad, ∀ t ∈ F, (f - C s * g).eval t ≠ 0 := by
  classical
  refine ⟨F.image (fun t => f.eval t / g.eval t), ?_⟩
  intro s hs t ht he
  simp only [eval_sub, eval_mul, eval_C] at he
  have hgz : g.eval t ≠ 0 := by
    intro hz
    exact hcop t hz (by simpa [hz] using he)
  exact hs (mem_image.mpr ⟨t,ht,(div_eq_iff hgz).mpr (by linear_combination he)⟩)

lemma simple_coprime (f : ℂ[X]) (hf : Simple f) : f.Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ f f.derivative).2
  intro t
  by_cases h : f.eval t = 0
  · exact Or.inr (by simpa using hf t h)
  · exact Or.inl (by simpa using h)

lemma resultant_good {f g : ℂ[X]} {d e : ℕ} (h : f.natDegree = d)
    (hf : f ≠ 0) (hg : g.natDegree ≤ e) :
    f.resultant g d e ≠ 0 ↔ DisjointRoots f g := by
  classical
  rw [← h, resultant_eq_prod_eval f g e hg (IsAlgClosed.splits f)]
  simp only [ne_eq, mul_eq_zero, not_or, pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf),
    not_false_eq_true, true_and, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · intro hn t ht hz
    exact hn ⟨t, (Polynomial.mem_roots hf).2 ht,hz⟩
  · rintro hn ⟨t,ht,hz⟩
    exact hn t ((Polynomial.mem_roots hf).1 ht) hz

lemma roots_equiv (f : ℂ[X]) (h : Simple f) {d : ℕ} (hd : f.natDegree = d)
    (hf : f ≠ 0) : Nonempty ({t : ℂ // f.eval t = 0} ≃ Fin d) := by
  classical
  let S := f.roots.toFinset
  let e : {t : ℂ // f.eval t = 0} ≃ S :=
    Equiv.subtypeEquivRight (fun t => by simp [S, Polynomial.mem_roots hf, Polynomial.IsRoot])
  have hc : S.card = d := by
    rw [show S.card = f.roots.card from Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (simple_coprime f h)),
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots, hd]
  exact ⟨e.trans (Fintype.equivFinOfCardEq (by simpa using hc))⟩

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Finset Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

def cov (v w : Fin n → R) : R := n * ∑ i, v i*w i - (∑ i, v i)*(∑ i,w i)
def nodal (x : Fin n → R) : R[X] := ∏ i, (X-C (x i))
def part (x : Fin n → R) (i : Fin n) : R[X] := ∏ j ∈ univ.erase i, (X-C (x j))
def pa (x y : Fin n → R) := cov (fun i => C (y i)) (part x)
def pb (x : Fin n → R) := cov (part x) (part x)
def determinant (x y : Fin n → R) :=
  cov x x * cov y (fun i => (x i)^2) - cov y x * cov x (fun i => (x i)^2)

lemma map_cov (φ : R →+* S) (v w : Fin n → R) :
    φ (cov v w) = cov (fun i => φ (v i)) (fun i => φ (w i)) := by simp [cov]
lemma cov_comm (v w : Fin n → R) : cov v w = cov w v := by
  simp [cov,mul_comm]
lemma cov_sub (v w z : Fin n → R) : cov v (fun i => w i-z i) = cov v w - cov v z := by
  simp only [cov,mul_sub,sum_sub_distrib]; ring
lemma cov_scale (v w : Fin n → R) (c : R) : cov v (fun i => c*w i) = c*cov v w := by
  simp only [cov,show ∀ i, v i*(c*w i)=c*(v i*w i) by intro i; ring, ← mul_sum]
  ring
lemma cov_const (v : Fin n → R) (c : R) : cov v (fun _ => c) = 0 := by
  simp [cov, ← sum_mul]; ring
lemma cov_sub_left (v w z : Fin n → R) : cov (fun i => v i-w i) z = cov v z-cov w z := by
  rw [cov_comm,cov_sub,cov_comm z v,cov_comm z w]
lemma cov_scale_left (v w : Fin n → R) (c : R) : cov (fun i => c*v i) w = c*cov v w := by
  rw [cov_comm,cov_scale,cov_comm]
lemma cov_const_left (v : Fin n → R) (c : R) : cov (fun _ => c) v = 0 := by
  rw [cov_comm,cov_const]

lemma part_factor (x : Fin n → R) (i : Fin n) : (X-C (x i))*part x i = nodal x := by
  exact Finset.mul_prod_erase univ (fun j => X-C (x j)) (mem_univ i)
lemma nodal_deriv (x : Fin n → R) : (nodal x).derivative = ∑ i, part x i := by
  classical
  simp [nodal,Polynomial.derivative_prod_finset,part]
lemma part_deriv (x : Fin n → R) (i : Fin n) :
    (nodal x).derivative * part x i = (part x i)^2 + nodal x*(part x i).derivative := by
  rw [←part_factor x i,derivative_mul]
  simp only [derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]
  ring
lemma pb_hessian (x : Fin n → R) :
    pb x = (n-1 : R[X])*(nodal x).derivative^2 - n*nodal x*(nodal x).derivative.derivative := by
  have e : (nodal x).derivative^2 = ∑ i, (part x i)^2 + nodal x*(nodal x).derivative.derivative := by
    have h := Finset.sum_congr (s₁:= (univ : Finset (Fin n))) rfl (fun i _ => part_deriv x i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← nodal_deriv,
      ← Polynomial.derivative_sum, ← nodal_deriv] at h
    simpa [pow_two] using h
  simp only [pb,cov,← pow_two,← nodal_deriv]
  linear_combination -(n:R[X])*e

lemma derivative_cov (v w : Fin n → R[X]) :
    (cov v w).derivative = cov (fun i => (v i).derivative) w + cov v (fun i => (w i).derivative) := by
  simp only [cov,derivative_sub,derivative_add,derivative_mul,derivative_natCast,zero_mul,
    zero_add,derivative_sum,sum_add_distrib]
  ring

lemma nodal_map (φ : R →+* S) (x : Fin n → R) :
    (nodal x).map φ = nodal (fun i => φ (x i)) := by simp [nodal,Polynomial.map_prod]
lemma part_map (φ : R →+* S) (x : Fin n → R) (i) :
    (part x i).map φ = part (fun j => φ (x j)) i := by simp [part,Polynomial.map_prod]

lemma pa_map (φ : R →+* S) (x y : Fin n → R) :
    (pa x y).map φ = pa (fun i => φ (x i)) (fun i => φ (y i)) := by
  simpa only [Polynomial.coe_mapRingHom,map_C,part_map,pa] using
    (map_cov (Polynomial.mapRingHom φ) (fun i => C (y i)) (part x))
lemma pb_map (φ : R →+* S) (x : Fin n → R) :
    (pb x).map φ = pb (fun i => φ (x i)) := by
  simpa only [Polynomial.coe_mapRingHom,part_map,pb] using
    (map_cov (Polynomial.mapRingHom φ) (part x) (part x))
lemma det_map (φ : R →+* S) (x y : Fin n → R) :
    φ (determinant x y) = determinant (fun i => φ (x i)) (fun i => φ (y i)) := by
  simp only [determinant,map_sub,map_mul,map_cov,map_pow]

variable {K : Type*} [Field K] [CharZero K]

lemma part_monic (x : Fin n → K) (i) : (part x i).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
lemma part_degree (x : Fin n → K) (i) : (part x i).natDegree = n-1 := by
  unfold part
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
  simp [card_erase_of_mem]
lemma nodal_monic (x : Fin n → K) : (nodal x).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
lemma nodal_degree (x : Fin n → K) : (nodal x).natDegree = n := by
  unfold nodal
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
  simp
lemma part_eval_own {x : Fin n → K} (hx : Function.Injective x) (i) :
    (part x i).eval (x i) ≠ 0 := by
  classical
  simp only [part,eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hx h).symm)
lemma part_eval_other {x : Fin n → K} {i j} (h : i ≠ j) :
    (part x i).eval (x j) = 0 := by
  simp only [part,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_eq_zero (by simpa [ne_comm] using h : j ∈ univ.erase i) (sub_self _)

lemma part_diff_degree (k : ℕ) (x : Fin (k+4) → K) (b i) :
    (part x i-part x b).natDegree ≤ k+2 := by
  apply deg_step
  · exact (natDegree_sub_le _ _).trans (max_le (by rw [part_degree]; omega) (by rw [part_degree]; omega))
  · have hc (v) : (part x v).coeff ((k+2)+1) = 1 := by
      rw [show k+2+1 = (part x v).natDegree by rw [part_degree]; omega,coeff_natDegree]
      exact part_monic x v
    simp [coeff_sub,hc]

lemma cov_degree {n : ℕ} (w v : Fin n → K[X]) {a b : ℕ}
    (hw : ∀ i, (w i).natDegree ≤ a) (hv : ∀ i, (v i).natDegree ≤ b) :
    (cov w v).natDegree ≤ a+b := by
  apply (natDegree_sub_le _ _).trans (max_le _ _)
  · have hc := natDegree_C_mul_le (n:K) (∑ i, w i*v i)
    rw [map_natCast] at hc
    exact hc.trans (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hw i) (hv i))))
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun i _ => hw i)
      (natDegree_sum_le_of_forall_le _ _ fun i _ => hv i))

lemma pa_bound (k : ℕ) (x y : Fin (k+4) → K) : (pa x y).natDegree ≤ k+2 := by
  let v := fun i => part x i-part x 0
  have eq : pa x y = cov (fun i => C (y i)) v := by
    simp [pa,v,cov_sub,cov_const]
  rw [eq]
  simpa using cov_degree (fun i => C (y i)) v (a:=0) (b:=k+2)
    (fun _ => by simp) (part_diff_degree k x 0)
lemma pb_bound (k : ℕ) (x : Fin (k+4) → K) : (pb x).natDegree ≤ 2*k+4 := by
  let v := fun i => part x i-part x 0
  have eq : pb x = cov v v := by
    simp [pb,v,cov_sub,cov_sub_left,cov_const,cov_const_left]
  rw [eq]
  have h := cov_degree v v (part_diff_degree k x 0) (part_diff_degree k x 0)
  omega

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Finset
open OMA.S_arxiv_2402_00648

def Normal (m : Fin 4 → ℂ) := ∃ j, m j = 1 ∧ ∀ k < j, m k = 0

def rowVal (m : Fin 4 → ℂ) (x : ℂ) := (m 0*x + m 1)/(m 2*x+m 3)
def rowDir (m v : Fin 4 → ℂ) (x : ℂ) :=
  ((v 0*x+v 1)*(m 2*x+m 3)-(m 0*x+m 1)*(v 2*x+v 3))/(m 2*x+m 3)^2

def KeyCrit {n : ℕ} (x y : Fin n → ℂ) (m : Fin 4 → ℂ) :=
  Normal m ∧ m 0*m 3 ≠ m 1*m 2 ∧ (∀ i, m 2*x i+m 3 ≠ 0) ∧
  ∀ v, ∑ i, (rowVal m (x i)-y i)*rowDir m v (x i) = 0

lemma site_eq {n : ℕ} (x y : Fin n → ℝ) (m : Fin 4 → ℂ) :
    IsCritical x y m ↔ KeyCrit (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) m := Iff.rfl

def nearMat (c a b t : ℂ) : Fin 4 → ℂ := ![-c*a, c*(a*t+b), -c, c*t]
def farMat (c a b : ℂ) : Fin 4 → ℂ := ![c*a,c*b,0,c]

lemma recover_near (m : Fin 4 → ℂ) (hc : m 2 ≠ 0) :
    ∃ c a b t, c ≠ 0 ∧ m = nearMat c a b t := by
  refine ⟨-m 2,m 0/m 2,m 1/(-m 2) - (m 0/m 2)*(m 3/(-m 2)), m 3/(-m 2), neg_ne_zero.mpr hc, ?_⟩
  funext i
  fin_cases i <;> simp [nearMat] <;> field_simp <;> ring

lemma recover_far (m : Fin 4 → ℂ) (hc : m 2 = 0) (hd : m 0*m 3 ≠ m 1*m 2) :
    ∃ c a b, c ≠ 0 ∧ a ≠ 0 ∧ m = farMat c a b := by
  rw [hc,mul_zero] at hd
  obtain ⟨h0,h3⟩ := mul_ne_zero_iff.mp hd
  refine ⟨m 3,m 0/m 3,m 1/m 3,h3,div_ne_zero h0 h3,?_⟩
  funext i
  fin_cases i <;> simp [farMat,hc] <;> field_simp

lemma normal_near (a b t : ℂ) (hb : b ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Normal (nearMat c a b t) := by
  by_cases ha : a = 0
  · refine ⟨b⁻¹, inv_ne_zero hb, 1, ?_, ?_⟩
    · simp [nearMat,ha,hb]
    · intro k hk
      fin_cases k <;> simp [nearMat,ha] at *
  · exact ⟨-a⁻¹, neg_ne_zero.mpr (inv_ne_zero ha), 0, by simp [nearMat,ha], by simp⟩

lemma normal_near_unique {c d a b t : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0)
    (h1 : Normal (nearMat c a b t)) (h2 : Normal (nearMat d a b t)) : c = d := by
  have formula (z : ℂ) (hz : z ≠ 0) (h : Normal (nearMat z a b t)) :
      z = if a=0 then b⁻¹ else -a⁻¹ := by
    obtain ⟨j,hj,hk⟩ := h
    by_cases ha : a = 0
    · rw [if_pos ha]
      have hfirst : j = 1 := by
        fin_cases j
        · simp [nearMat,ha] at hj
        · rfl
        · simpa [nearMat,ha,hz,hb] using hk 1 (by decide)
        · simpa [nearMat,ha,hz,hb] using hk 1 (by decide)
      subst j
      simp [nearMat,ha] at hj
      field_simp
      linear_combination hj
    · rw [if_neg ha]
      have hfirst : j = 0 := by
        by_contra h'
        have := hk 0 (Fin.pos_iff_ne_zero.mpr h')
        simp [nearMat,hz,ha] at this
      subst j
      simp [nearMat] at hj
      field_simp
      linear_combination -hj
  rw [formula c hc h1, formula d hd h2]

def Moment {n : ℕ} (r h : Fin n → ℂ) : Prop := ∀ p q s : ℂ,
  ∑ i, r i*(p+q*h i+s*(h i)^2) = 0

lemma near_val (c a b t z : ℂ) (hc : c ≠ 0) (ht : t-z ≠ 0) :
    rowVal (nearMat c a b t) z = a+b*(t-z)⁻¹ := by
  have hden : -c*z+c*t ≠ 0 := by convert mul_ne_zero hc ht using 1 <;> ring
  change (-c*a*z+c*(a*t+b))/(-c*z+c*t) = _
  rw [show -c*z+c*t = c*(t-z) by ring]
  field_simp [ht,hc] <;> ring

lemma near_dir (c a b t z : ℂ) (v : Fin 4 → ℂ) (hc : c ≠ 0) (ht : t-z ≠ 0) :
    rowDir (nearMat c a b t) v z =
      (-v 0+a*v 2)/c + (((v 0-a*v 2)*t+v 1-a*v 3+b*v 2)/c)*(t-z)⁻¹ +
      (-(b*(v 2*t+v 3))/c)*((t-z)⁻¹)^2 := by
  have hden : -c*z+c*t ≠ 0 := by convert mul_ne_zero hc ht using 1 <;> ring
  simp only [rowDir,nearMat,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val_fin_one]
  change ((v 0*z+v 1)*(-c*z+c*t)-(-c*a*z+c*(a*t+b))*(v 2*z+v 3))/(-c*z+c*t)^2 = _
  rw [show -c*z+c*t = c*(t-z) by ring]
  field_simp [ht,hc] <;> ring

lemma near_crit {n : ℕ} (x y : Fin n → ℂ) (c a b t : ℂ) (hc : c ≠ 0) :
    KeyCrit x y (nearMat c a b t) ↔ Normal (nearMat c a b t) ∧ b ≠ 0 ∧
      (∀ i, t-x i ≠ 0) ∧ Moment (fun i => (a+b*(t-x i)⁻¹)-y i) (fun i => (t-x i)⁻¹) := by
  have det : (nearMat c a b t) 0*(nearMat c a b t) 3 -
      (nearMat c a b t) 1*(nearMat c a b t) 2 = c^2*b := by simp [nearMat] <;> ring
  have den (i) : (nearMat c a b t) 2*x i+(nearMat c a b t) 3 = c*(t-x i) := by simp [nearMat] <;> ring
  constructor
  · rintro ⟨hm,hn,hd,hv⟩
    have hb : b ≠ 0 := by
      intro he
      exact (sub_ne_zero.mpr hn) (by rw [det,he,mul_zero])
    have ht (i) : t-x i ≠ 0 := (mul_ne_zero_iff.mp ((den i) ▸ hd i)).2
    refine ⟨hm,hb,ht,?_⟩
    intro p q s
    let v : Fin 4 → ℂ := ![-p*c, q*c+p*c*t+a*(-s*c/b), 0, -s*c/b]
    have h := hv v
    simp_rw [near_val _ _ _ _ _ hc (ht _),near_dir _ _ _ _ _ _ hc (ht _)] at h
    have h0 : (-v 0+a*v 2)/c = p := by simp [v,hc]
    have h1 : ((v 0-a*v 2)*t+v 1-a*v 3+b*v 2)/c = q := by simp [v] <;> field_simp <;> ring
    have h2 : -(b*(v 2*t+v 3))/c = s := by simp [v] <;> field_simp <;> ring
    simpa only [h0,h1,h2] using h
  · rintro ⟨hm,hb,ht,h⟩
    refine ⟨hm,sub_ne_zero.mp (det ▸ mul_ne_zero (pow_ne_zero _ hc) hb),fun i => (den i).symm ▸ mul_ne_zero hc (ht i),?_⟩
    intro v
    simp_rw [near_val _ _ _ _ _ hc (ht _),near_dir _ _ _ _ _ _ hc (ht _)]
    exact h _ _ _

lemma far_mom {n : ℕ} (x y : Fin n → ℂ) (c a b : ℂ) (hc : c ≠ 0) (ha : a ≠ 0)
    (hm : KeyCrit x y (farMat c a b)) :
    Moment (fun i => a*x i+b-y i) x := by
  intro p q s
  let v : Fin 4 → ℂ := ![q*c+b*(-s*c/a),p*c,-s*c/a,0]
  have val (z : ℂ) : rowVal (farMat c a b) z = a*z+b := by
    simp [rowVal,farMat] <;> field_simp <;> ring
  have dir (z : ℂ) : rowDir (farMat c a b) v z = p+q*z+s*z^2 := by
    simp [rowDir,farMat,v] <;> field_simp <;> ring
  simpa only [val,dir] using hm.2.2.2 v

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Finset Polynomial
variable {n : ℕ}

def recip (x : Fin n → ℂ) (t : ℂ) (i : Fin n) := (t-x i)⁻¹
def slope (h y : Fin n → ℂ) := cov y h / cov h h
def offset (h y : Fin n → ℂ) := ((∑ i, y i)-slope h y*(∑ i,h i))/(n:ℂ)
def pole (m : Fin 4 → ℂ) := m 3/(-m 2)

lemma moment_three (r h : Fin n → ℂ) : Moment r h ↔
    ∑ i, r i = 0 ∧ ∑ i, r i*h i = 0 ∧ ∑ i, r i*(h i)^2 = 0 := by
  constructor
  · intro hm
    exact ⟨by simpa using hm 1 0 0, by simpa using hm 0 1 0, by simpa using hm 0 0 1⟩
  · rintro ⟨h0,h1,h2⟩ p q s
    calc
      _ = ∑ i, (p*r i+q*(r i*h i)+s*(r i*(h i)^2)) := sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [sum_add_distrib,←mul_sum,h0,h1,h2]; ring

lemma regression (h y : Fin n → ℂ) (a b : ℂ) (hn : (n:ℂ) ≠ 0) :
    Moment (fun i => a+b*h i-y i) h ↔
      (n:ℂ)*a + b*(∑ i,h i) - (∑ i,y i) = 0 ∧
      b*cov h h = cov y h ∧ b*cov h (fun i => h i^2) = cov y (fun i => h i^2) := by
  have h0 : (∑ i, (a+b*h i-y i)) = (n:ℂ)*a+b*(∑ i,h i)-(∑ i,y i) := by
    simp [sum_sub_distrib,sum_add_distrib,mul_sum]
  have htest (z : Fin n → ℂ) :
      (∑ i, (a+b*h i-y i)*z i) =
        a*(∑ i,z i)+b*(∑ i,h i*z i)-(∑ i,y i*z i) := by
    simp [sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,mul_sum]
  rw [moment_three,h0,htest h,htest (fun i => h i^2)]
  simp only [cov]
  constructor
  · rintro ⟨h0,h1,h2⟩
    exact ⟨h0,by linear_combination (n:ℂ)*h1 - (∑ i,h i)*h0,
      by linear_combination (n:ℂ)*h2 - (∑ i,h i^2)*h0⟩
  · rintro ⟨h0,h1,h2⟩
    refine ⟨h0,?_,?_⟩
    · apply (mul_eq_zero.mp ?_).resolve_left hn
      linear_combination h1+(∑ i,h i)*h0
    · apply (mul_eq_zero.mp ?_).resolve_left hn
      linear_combination h2+(∑ i,h i^2)*h0

lemma determinant_zero_of_moment (h y : Fin n → ℂ) {a b : ℂ} (hn : (n:ℂ) ≠ 0)
    (hm : Moment (fun i => a+b*h i-y i) h) : determinant h y = 0 := by
  obtain ⟨_,e,f⟩ := (regression h y a b hn).1 hm
  simp only [determinant,← e,← f]; ring

lemma regular_fit (h y : Fin n → ℂ) (a b : ℂ) (hn : (n:ℂ) ≠ 0) (hD : cov h h ≠ 0) :
    Moment (fun i => a+b*h i-y i) h ↔
      determinant h y = 0 ∧ a = offset h y ∧ b = slope h y := by
  constructor
  · intro hm
    obtain ⟨h0,h1,h2⟩ := (regression h y a b hn).1 hm
    have hs : b = slope h y := (eq_div_iff hD).mpr h1
    refine ⟨determinant_zero_of_moment h y hn hm, ?_, hs⟩
    apply (eq_div_iff hn).mpr
    rw [← hs]
    linear_combination h0
  · rintro ⟨hd,rfl,rfl⟩
    rw [regression _ _ _ _ hn]
    unfold determinant at hd
    simp only [offset,slope]
    constructor
    · field_simp <;> ring
    constructor
    · field_simp
    · field_simp
      linear_combination -hd

lemma nodal_eval_nz (x : Fin n → ℂ) (t : ℂ) :
    (nodal x).eval t ≠ 0 ↔ ∀ i, t-x i ≠ 0 := by
  classical
  simp [nodal,Polynomial.eval_prod,Finset.prod_ne_zero_iff]

lemma eval_parts (x : Fin n → ℂ) (t : ℂ) (ht : ∀ i, t-x i ≠ 0) (i) :
    (part x i).eval t = (nodal x).eval t*recip x t i ∧
    (part x i).derivative.eval t = (nodal x).derivative.eval t*recip x t i -
       (nodal x).eval t*(recip x t i)^2 := by
  have e := congrArg (Polynomial.eval t) (part_factor x i)
  have d := congrArg (Polynomial.eval t) (congrArg Polynomial.derivative (part_factor x i))
  simp only [eval_mul,eval_sub,eval_X,eval_C,derivative_mul,derivative_sub,derivative_X,
    derivative_C,sub_zero,one_mul,eval_add] at e d
  have h := ht i
  simp only [recip]
  constructor
  · field_simp
    linear_combination e
  · field_simp
    linear_combination (t-x i)*d-e

lemma eval_data (x y : Fin n → ℂ) (t : ℂ) (ht : ∀ i, t-x i ≠ 0) :
    let h := recip x t
    let u := (nodal x).eval t
    (pa x y).eval t = u*cov y h ∧ (pb x).eval t = u^2*cov h h ∧
      (wr 2 (pa x y) (pb x)).eval t = -(2*u^3)*determinant h y := by
  let h := recip x t
  let u := (nodal x).eval t
  let v := (nodal x).derivative.eval t
  have he : (fun i => (part x i).eval t) = fun i => u*h i := funext fun i => (eval_parts x t ht i).1
  have hed : (fun i => (part x i).derivative.eval t) = fun i => v*h i-u*h i^2 :=
    funext fun i => (eval_parts x t ht i).2
  have evalc (z w : Fin n → ℂ[X]) :
      (cov z w).eval t = cov (fun i => (z i).eval t) (fun i => (w i).eval t) :=
    map_cov (Polynomial.evalRingHom t) z w
  have ha : (pa x y).eval t = u*cov y h := by
    simp only [pa,evalc,eval_C,he,cov_scale]
  have hb : (pb x).eval t = u^2*cov h h := by
    simp only [pb,evalc,he,cov_scale,cov_scale_left]; ring
  have had : (pa x y).derivative.eval t = v*cov y h-u*cov y (fun i => h i^2) := by
    simp only [pa,derivative_cov,derivative_C,cov_const_left,zero_add,evalc,eval_C,hed,cov_sub,cov_scale]
  have hbd : (pb x).derivative.eval t = 2*(v*u*cov h h-u^2*cov h (fun i => h i^2)) := by
    rw [pb,derivative_cov,cov_comm (fun i => (part x i).derivative),eval_add,evalc]
    simp only [he,hed,cov_sub,cov_scale,cov_scale_left]
    ring
  refine ⟨ha,hb,?_⟩
  change (wr _ _ _).eval _ = -(2*u^3)*determinant h y
  simp only [wr,eval_sub,eval_mul,eval_C,ha,hb,had,hbd,determinant]
  ring

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Polynomial Finset
variable {n : ℕ} (x y : Fin n → ℂ)

lemma pole_near (c a b t : ℂ) (hc : c ≠ 0) : pole (nearMat c a b t) = t := by
  simp [pole,nearMat,hc]

lemma finite_chart (hn : (n:ℂ) ≠ 0) (hinf : determinant x y ≠ 0)
    {m : Fin 4 → ℂ} (hm : KeyCrit x y m) :
    ∃ c a b t, c ≠ 0 ∧ m = nearMat c a b t := by
  by_cases hz : m 2 = 0
  · obtain ⟨c,a,b,hc,ha,rfl⟩ := recover_far m hz hm.2.1
    have h := far_mom x y c a b hc ha hm
    have h' : Moment (fun i => b+a*x i-y i) x := by simpa [add_comm] using h
    exact (hinf (determinant_zero_of_moment x y hn h')).elim
  · exact recover_near m hz

def Excludes (x y : Fin n → ℂ) := ∀ t, (wr 2 (pa x y) (pb x)).eval t = 0 →
  (pa x y).eval t ≠ 0 ∧ (pb x).eval t ≠ 0 ∧ (nodal x).eval t ≠ 0

lemma crit_pole (hn : (n:ℂ) ≠ 0) (hinf : determinant x y ≠ 0)
    (m : Fin 4 → ℂ) (hm : KeyCrit x y m) : (wr 2 (pa x y) (pb x)).eval (pole m) = 0 := by
  obtain ⟨c,a,b,t,hc,rfl⟩ := finite_chart x y hn hinf hm
  obtain ⟨_,_,ht,h⟩ := (near_crit x y c a b t hc).1 hm
  rw [pole_near _ _ _ _ hc,(eval_data x y t ht).2.2,
    determinant_zero_of_moment (recip x t) y hn h,mul_zero]

lemma chart_of_root (hn : (n:ℂ) ≠ 0) (he : Excludes x y) {t : ℂ}
    (ht : (wr 2 (pa x y) (pb x)).eval t = 0) :
    let h := recip x t
    slope h y ≠ 0 ∧ (∀ i, t-x i ≠ 0) ∧
    ∀ a b, Moment (fun i => a+b*h i-y i) h ↔ (a=offset h y ∧ b=slope h y) := by
  let h := recip x t
  obtain ⟨ha,hb,hH⟩ := he t ht
  have hreg := (nodal_eval_nz x t).1 hH
  obtain ⟨aaa,bbb,ww⟩ := eval_data x y t hreg
  rw [aaa] at ha
  rw [bbb] at hb
  have hD : cov h h ≠ 0 := (mul_ne_zero_iff.mp hb).2
  have hd : determinant h y = 0 := by
    rw [ww] at ht
    exact (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hH)))
  refine ⟨div_ne_zero (mul_ne_zero_iff.mp ha).2 hD,hreg,?_⟩
  intro a b
  simpa only [hd,true_and,eq_self] using (regular_fit h y a b hn hD)

lemma critical_equiv (hn : (n:ℂ) ≠ 0) (hinf : determinant x y ≠ 0) (he : Excludes x y) :
    Nonempty ({m : Fin 4 → ℂ // KeyCrit x y m} ≃ {t : ℂ // (wr 2 (pa x y) (pb x)).eval t=0}) := by
  classical
  let F := fun m : {m : Fin 4 → ℂ // KeyCrit x y m} => (⟨pole m.val,crit_pole x y hn hinf m.val m.property⟩ :
    {t : ℂ // (wr 2 (pa x y) (pb x)).eval t=0})
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · rintro ⟨m,hm⟩ ⟨p,hp⟩ h
    obtain ⟨c,a,b,t,hc,rfl⟩ := finite_chart x y hn hinf hm
    obtain ⟨d,a',b',t',hd,rfl⟩ := finite_chart x y hn hinf hp
    have ht : t=t' := by
      simpa only [F,pole_near _ _ _ _ hc,pole_near _ _ _ _ hd] using congrArg Subtype.val h
    subst t'
    have w : (wr 2 (pa x y) (pb x)).eval t=0 := by
      simpa only [pole_near _ _ _ _ hc] using crit_pole x y hn hinf _ hm
    obtain ⟨_,_,z⟩ := chart_of_root x y hn he w
    obtain ⟨Nm,hb,_,Mm⟩ := (near_crit x y c a b t hc).1 hm
    obtain ⟨Np,_,_,Mp⟩ := (near_crit x y d a' b' t hd).1 hp
    obtain ⟨aa,bb⟩ := (z a b).1 Mm
    obtain ⟨aa',bb'⟩ := (z a' b').1 Mp
    have ea : a'=a := aa'.trans aa.symm
    have eb : b'=b := bb'.trans bb.symm
    clear aa' bb' aa bb
    subst a'; subst b'
    have cc := normal_near_unique hc hd hb Nm Np
    subst d
    rfl
  · rintro ⟨t,w⟩
    obtain ⟨hb,ht,z⟩ := chart_of_root x y hn he w
    let a := offset (recip x t) y
    let b := slope (recip x t) y
    obtain ⟨c,hc,N⟩ := normal_near a b t hb
    have hm : KeyCrit x y (nearMat c a b t) :=
      (near_crit x y c a b t hc).2 ⟨N,hb,ht,(z a b).2 ⟨rfl,rfl⟩⟩
    refine ⟨⟨_,hm⟩, Subtype.ext ?_⟩
    exact pole_near c a b t hc

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Polynomial Finset

lemma deg_add {f g : ℂ[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (f+g).natDegree ≤ d := (natDegree_add_le ..).trans (max_le hf hg)

lemma deg_sub {f g : ℂ[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (f-g).natDegree ≤ d := (natDegree_sub_le ..).trans (max_le hf hg)

lemma wr_nonzero {f g : ℂ[X]} (hg : 0 < g.natDegree) (hf : g.natDegree < f.natDegree) :
    wr 1 f g ≠ 0 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f.natDegree ≠ 0)
  have hn : (1:ℂ)*((i:ℂ)+1)-((j:ℂ)+1) ≠ 0 := by
    simp only [one_mul,sub_ne_zero]
    exact_mod_cast (show i+1 ≠ j+1 by omega)
  have h := wr_exact (1:ℂ) hi hj hn
  intro hz
  rw [hz,natDegree_zero] at h
  omega

def hessian (k : ℕ) (f : ℂ[X]) : ℂ[X] :=
  ((k:ℂ[X])+3)*f.derivative^2 - ((k:ℂ[X])+4)*f*f.derivative.derivative

def baseH (k : ℕ) : ℂ[X] := X^(k+4) + X^(k+3)

lemma baseH_monic (k) : (baseH k).Monic :=
  (monic_X_pow (k+4)).add_of_left (degree_lt_degree (by simp <;> omega))

lemma baseH_degree (k) : (baseH k).natDegree = k+4 := by
  rw [baseH,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

lemma baseH_hessian (k) : hessian k (baseH k) = C ((k:ℂ)+3)*X^(2*k+4) := by
  simp only [hessian,baseH,derivative_add,derivative_X_pow,derivative_C_mul,
    show k+4-1 = k+3 by omega,show k+3-1 = k+2 by omega,show k+2-1 = k+1 by omega]
  simp only [map_natCast,map_add,map_ofNat,Nat.cast_add,Nat.cast_ofNat]
  rw [show 2*k+4=k*2+4 by omega]
  simp only [pow_add,pow_mul]
  ring

lemma hessian_adjust (k : ℕ) (f : ℂ[X]) (c : ℂ) :
    hessian k (f+C c*X) = hessian k f +
      (C ((k:ℂ)+3)*(C (2*c)*f.derivative + C (c^2)) -
       C (((k:ℂ)+4)*c)*(X*f.derivative.derivative)) := by
  simp only [hessian,derivative_add,derivative_C_mul_X,derivative_C,add_zero,
    map_add,map_mul,map_natCast,map_ofNat,map_pow]
  ring

lemma hessian_shift (k : ℕ) (f : ℂ[X]) (s : ℂ) :
    hessian k (f+C s) = hessian k f - C s*(C ((k:ℂ)+4)*f.derivative.derivative) := by
  simp only [hessian,derivative_add,derivative_C,add_zero,map_add,map_natCast,map_ofNat]
  ring

lemma shifted_H (k : ℕ) : ∃ h : ℂ[X], h.Monic ∧ h.natDegree = k+4 ∧
    Simple h ∧ (hessian k h).natDegree = 2*k+4 ∧ Simple (hessian k h) := by
  classical
  let f := baseH k
  have fd : f.natDegree = k+4 := baseH_degree k
  have d1 : f.derivative.natDegree = k+3 := by rw [natDegree_derivative,fd]; omega
  have d2 : f.derivative.derivative.natDegree = k+2 := by rw [natDegree_derivative,d1]; omega
  have nz2 : f.derivative.derivative ≠ 0 := by intro h; simp [h] at d2
  obtain ⟨c,hc⟩ := avoid_finite (f.derivative.derivative.roots.toFinset.image (fun t => -f.derivative.eval t))
  let q := f+C c*X
  have q1 : q.derivative = f.derivative+C c := by simp [q,derivative_add]
  have q2 : q.derivative.derivative = f.derivative.derivative := by rw [q1]; simp
  have qc (t : ℂ) (ht : q.derivative.derivative.eval t = 0) : q.derivative.eval t ≠ 0 := by
    intro h
    rw [q2] at ht
    rw [q1,eval_add,eval_C] at h
    exact hc (mem_image.mpr ⟨t,by simpa [Polynomial.mem_roots nz2,Polynomial.IsRoot] using ht,
      by linear_combination -h⟩)
  have slow : (C c*X : ℂ[X]).natDegree < f.natDegree :=
    (natDegree_C_mul_le c X).trans_lt (by rw [fd,natDegree_X]; omega)
  have qmon : q.Monic := (baseH_monic k).add_of_left (degree_lt_degree slow)
  have qdeg : q.natDegree = k+4 := (natDegree_add_eq_left_of_natDegree_lt slow).trans fd
  have h3 : (k:ℂ)+3 ≠ 0 := by exact_mod_cast (by omega : k+3 ≠ 0)
  have h4 : (k:ℂ)+4 ≠ 0 := by exact_mod_cast (by omega : k+4 ≠ 0)
  have baseDeg : (hessian k f).natDegree = 2*k+4 := by
    rw [show f=baseH k by rfl,baseH_hessian,natDegree_C_mul h3,natDegree_X_pow]
  have qHdeg : (hessian k q).natDegree = 2*k+4 := by
    unfold q
    rw [hessian_adjust,natDegree_add_eq_left_of_natDegree_lt _, baseDeg]
    rw [baseDeg]
    refine lt_of_le_of_lt (b:=k+3) (deg_sub ?_ ?_) (by omega)
    · apply (natDegree_C_mul_le ..).trans
      exact deg_add ((natDegree_C_mul_le ..).trans d1.le) (by simp)
    · apply (natDegree_C_mul_le ..).trans
      exact natDegree_mul_le.trans (by rw [natDegree_X,d2]; omega)
  let g := C ((k:ℂ)+4)*q.derivative.derivative
  have gd : g.natDegree = k+2 := by rw [show g=C ((k:ℂ)+4)*q.derivative.derivative by rfl,
    natDegree_C_mul h4,q2,d2]
  have cop : DisjointRoots g (hessian k q) := by
    intro t ht
    have z : q.derivative.derivative.eval t = 0 := by
      simpa [g,eval_mul, h4] using ht
    simp only [hessian,eval_sub,eval_pow,eval_mul,z,mul_zero,sub_zero,eval_add,eval_natCast,eval_ofNat]
    exact mul_ne_zero h3 (pow_ne_zero _ (qc t z))
  obtain ⟨badB,hB⟩ := pencil_bad cop (wr_nonzero (by omega) (by omega))
  obtain ⟨badQ,hQ⟩ := shift_bad (f:=q) (derivative_ne_zero.mpr (by omega))
  obtain ⟨s,hs⟩ := avoid_finite (badB ∪ badQ)
  have hsB : s ∉ badB := fun h => hs (mem_union_left _ h)
  have hsQ : s ∉ badQ := fun h => hs (mem_union_right _ h)
  have sh : (C s : ℂ[X]).natDegree < q.natDegree := by rw [qdeg,natDegree_C]; omega
  have shB : (C s*g).natDegree < (hessian k q).natDegree :=
    (natDegree_C_mul_le ..).trans_lt (by omega)
  refine ⟨q+C s,qmon.add_of_left (degree_lt_degree sh),
    (natDegree_add_eq_left_of_natDegree_lt sh).trans qdeg,hQ s hsQ,?_,?_⟩
  · rw [hessian_shift]
    exact (natDegree_sub_eq_left_of_natDegree_lt shB).trans qHdeg
  · rw [hessian_shift]
    exact hB s hsB

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Finset Polynomial

lemma ordered_nodes (k : ℕ) {h : ℂ[X]} (hm : h.Monic) (hd : h.natDegree = k+4)
    (hs : Simple h) : ∃ x : Fin (k+4) → ℂ, Function.Injective x ∧ nodal x = h := by
  classical
  obtain ⟨e⟩ := roots_equiv h hs hd hm.ne_zero
  let x := fun i : Fin (k+4) => (e.symm i).val
  have hx : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  refine ⟨x,hx,sub_eq_zero.mp ?_⟩
  have d := nodal_degree x
  have hl : (nodal x-h).natDegree ≤ k+3 := by
    apply deg_step
    · exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
    · have c1 : (nodal x).coeff (k+4) = 1 := ((congrArg (nodal x).coeff d).symm.trans coeff_natDegree).trans (nodal_monic x).leadingCoeff
      have c2 : h.coeff (k+4) = 1 := ((congrArg h.coeff hd).symm.trans coeff_natDegree).trans hm.leadingCoeff
      rw [coeff_sub,c1,c2,sub_self]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro i
    rw [eval_sub,←part_factor x i,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,
      show h.eval (x i)=0 from (e.symm i).property,sub_zero]
  · rw [Fintype.card_fin]; omega

lemma data_interpolate (k : ℕ) {x : Fin (k+4) → ℂ} (hx : Function.Injective x)
    (f : ℂ[X]) (hd : f.natDegree ≤ k+2) : ∃ y : Fin (k+4) → ℂ, pa x y = f := by
  classical
  let z := fun i => f.eval (x i)/(part x i).eval (x i)
  let q := ∑ i, C (z i)*part x i
  have qdeg : q.natDegree ≤ k+3 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le ..).trans (by rw [part_degree]; omega)
  have ev (i) : q.eval (x i) = f.eval (x i) := by
    simp only [q,eval_finsetSum,eval_mul,eval_C]
    rw [Finset.sum_eq_single i]
    · exact div_mul_cancel₀ _ (part_eval_own hx i)
    · intro j _ hji
      simp [part_eval_other hji]
    · simp
  have qf : q = f := by
    apply sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx ?_ ?_)
    · intro i; simp only [eval_sub,ev,sub_self]
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le qdeg (by omega))) (by omega)
  have coeffpart (i) : (part x i).coeff (k+3) = 1 := by
    rw [show k+3=(part x i).natDegree by rw [part_degree]; omega,coeff_natDegree]
    exact part_monic x i
  have zs : ∑ i, z i = 0 := by
    have v := congrArg (fun P : ℂ[X] => P.coeff (k+3)) qf
    simpa [q,finsetSum_coeff,coeff_C_mul,coeffpart,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k+3)] using v
  let u : ℂ := ((k+4:ℕ):ℂ)
  have hu : u ≠ 0 := by dsimp [u]; exact_mod_cast (by omega : k+4 ≠ 0)
  refine ⟨fun i => u⁻¹*z i,?_⟩
  unfold pa
  rw [show (fun i => C (u⁻¹*z i)) = (fun i => C u⁻¹*C (z i)) by funext i; exact map_mul _ _ _,cov_scale_left]
  simp only [cov,← map_sum, zs,map_zero,zero_mul,sub_zero]
  change C u⁻¹ * (((k+4:ℕ):ℂ[X])*q) = f
  rw [←mul_assoc,← show C u = ((k+4:ℕ):ℂ[X]) from map_natCast _ _,← map_mul,inv_mul_cancel₀ hu,
    map_one,one_mul,qf]

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Polynomial Finset

lemma shifted_A (k : ℕ) (B H : ℂ[X]) (bd : B.natDegree = 2*k+4) (bs : Simple B)
    (hnz : H ≠ 0) : ∃ A : ℂ[X], A.natDegree ≤ k+2 ∧
      (wr 2 A B).natDegree = 3*k+4 ∧ Simple (wr 2 A B) ∧
      ∀ t, (wr 2 A B).eval t = 0 → A.eval t ≠ 0 ∧ B.eval t ≠ 0 ∧ H.eval t ≠ 0 := by
  classical
  let v : ℂ[X] := X^(k+1)
  have vd : v.natDegree = k+1 := natDegree_X_pow _
  have gd : B.derivative.natDegree = 2*k+3 := by rw [natDegree_derivative,bd]; omega
  have gnz : B.derivative ≠ 0 := by intro z; simp [z] at gd
  obtain ⟨c,hc⟩ := avoid_finite (insert (-1:ℂ) (B.derivative.roots.toFinset.image (fun t => -v.derivative.eval t)))
  let f := v+C c*X
  have fd : f.natDegree=k+1 := by
    cases k with
    | zero =>
      have nc : (1:ℂ)+c ≠ 0 := by
        intro h; apply hc; apply mem_insert.mpr; left; linear_combination h
      have he : f = C (1+c)*X := by simp [f,v]; ring
      rw [he,natDegree_C_mul nc,natDegree_X]
    | succ k =>
      exact (natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le c X).trans_lt
        (by rw [vd,natDegree_X]; omega))).trans vd
  have ddeg : (wr 2 f B).natDegree = 3*k+4 := by
    have d := wr_exact (2:ℂ) fd (show B.natDegree=(2*k+3)+1 by omega)
      (by push_cast <;> ring_nf <;> norm_num : (2:ℂ)*((k:ℂ)+1)-((↑(2*k+3):ℂ)+1) ≠ 0)
    omega
  have fdroot (t : ℂ) (h : B.derivative.eval t = 0) : f.derivative.eval t ≠ 0 := by
    intro hz
    have h' : v.derivative.eval t+c=0 := by simpa [f,derivative_add] using hz
    apply hc
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨t,by simpa [Polynomial.mem_roots gnz,Polynomial.IsRoot] using h,
      by linear_combination -h'⟩
  have cop : DisjointRoots B.derivative (wr 2 f B) := by
    intro t ht
    have hb : B.eval t ≠ 0 := fun h => bs t h ht
    simp [wr,eval_sub,eval_mul,ht,fdroot t ht,hb]
  obtain ⟨badW,hW⟩ := pencil_bad cop (wr_nonzero (by omega) (by omega))
  obtain ⟨badPole,hPole⟩ := finite_pencil_values _ _ H.roots.toFinset cop
  obtain ⟨badA,hA⟩ := shift_bad (f:=f) (derivative_ne_zero.mpr (by omega))
  let badB := B.roots.toFinset.image (fun t => -f.eval t)
  obtain ⟨s,hs⟩ := avoid_finite (badW ∪ badPole ∪ badA ∪ badB)
  simp only [mem_union,not_or] at hs
  let A := f+C s
  have eq : wr 2 A B = wr 2 f B-C s*B.derivative := by simp [A,wr,derivative_add]; ring
  have nB : B ≠ 0 := by intro z; simp [z] at bd
  have ds (t : ℂ) (h : B.eval t = 0) : A.eval t ≠ 0 := by
    intro he
    apply hs.2
    have v : f.eval t+s=0 := by simpa [A] using he
    exact mem_image.mpr ⟨t,by simpa [Polynomial.mem_roots nB,Polynomial.IsRoot] using h,
      by linear_combination -v⟩
  refine ⟨A, deg_add (by omega) (by simp),?_,eq ▸ hW s hs.1.1.1,?_⟩
  · rw [eq,natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le ..).trans_lt (by omega)),ddeg]
  · intro t h
    have he : 2*f.derivative.eval t*B.eval t - A.eval t*B.derivative.eval t=0 := by
      simpa [wr,A,derivative_add,mul_assoc] using h
    have hb : B.eval t ≠ 0 := by
      intro z
      have he' := mul_ne_zero (ds t z) (bs t z)
      simp [z,he'] at he
    have ha : A.eval t ≠ 0 := by
      intro z
      have hn := hA s hs.1.2 t z
      have hv : f.derivative.eval t ≠ 0 := by simpa [derivative_add] using hn
      simp [z,hb,hv] at he
    refine ⟨ha,hb,?_⟩
    intro z
    have hp := hPole s hs.1.1.2 t (by simpa [Polynomial.mem_roots hnz,Polynomial.IsRoot] using z)
    exact hp (eq ▸ h)

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Polynomial Finset

def equation {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) :=
  wr (2:R) (pa x y) (pb x)
def excluded {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) :=
  (equation x y).derivative * pa x y * pb x * nodal x
def certificate {R : Type*} [CommRing R] (k : ℕ) (x y : Fin (k+4) → R) : R :=
  (equation x y).coeff (3*k+4) * (equation x y).resultant (excluded x y) (3*k+4) (20*(k+4))

lemma eq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (x y : Fin n → R) :
    (equation x y).map φ = equation (fun i => φ (x i)) (fun i => φ (y i)) := by
  simp only [equation,wr,Polynomial.map_sub,Polynomial.map_mul,map_C,← derivative_map,pa_map,pb_map,
    map_ofNat]
  simp [← Polynomial.coe_mapRingHom]
lemma excluded_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (x y : Fin n → R) :
    (excluded x y).map φ = excluded (fun i => φ (x i)) (fun i => φ (y i)) := by
  simp only [excluded,Polynomial.map_mul,← derivative_map,eq_map,pa_map,pb_map,nodal_map]
lemma cert_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) (x y : Fin (k+4) → R) :
    φ (certificate k x y) = certificate k (fun i => φ (x i)) (fun i => φ (y i)) := by
  unfold certificate
  rw [map_mul,← resultant_map_map,← coeff_map,eq_map,excluded_map]

lemma cert_iff (k : ℕ) (x y : Fin (k+4) → ℂ) :
    certificate k x y ≠ 0 ↔ (equation x y).natDegree = 3*k+4 ∧ Simple (equation x y) ∧
      ∀ t, (equation x y).eval t = 0 →
        (pa x y).eval t ≠ 0 ∧ (pb x).eval t ≠ 0 ∧ (nodal x).eval t ≠ 0 := by
  let w := equation x y
  have da := pa_bound k x y
  have db := pb_bound k x
  have dw : w.natDegree ≤ 3*k+4 := profile_bound k da db
  have dh := nodal_degree x
  have de : (excluded x y).natDegree ≤ 20*(k+4) := by
    have v1 := natDegree_mul_le (p:=w.derivative) (q:=pa x y)
    have v2 := natDegree_mul_le (p:=w.derivative*pa x y) (q:=pb x)
    have v3 := natDegree_mul_le (p:=w.derivative*pa x y*pb x) (q:=nodal x)
    rw [natDegree_derivative] at v1
    change (w.derivative*pa x y*pb x*nodal x).natDegree ≤ _
    omega
  have criteria (d : w.natDegree=3*k+4) :
      w.resultant (excluded x y) (3*k+4) (20*(k+4)) ≠ 0 ↔
      Simple w ∧ ∀ t, w.eval t=0 → (pa x y).eval t ≠ 0 ∧ (pb x).eval t ≠ 0 ∧ (nodal x).eval t ≠ 0 := by
    have wn : w ≠ 0 := by intro h; simp [h] at d
    rw [resultant_good d wn de]
    change (∀ t, w.eval t=0 → ((w.derivative*pa x y*pb x*nodal x).eval t ≠ 0)) ↔ _
    simp only [eval_mul, mul_ne_zero_iff]
    constructor
    · intro e
      exact ⟨fun t ht => (e t ht).1.1.1, fun t ht => ⟨(e t ht).1.1.2,(e t ht).1.2,(e t ht).2⟩⟩
    · rintro ⟨s,h⟩ t ht
      exact ⟨⟨⟨s t ht,(h t ht).1⟩,(h t ht).2.1⟩,(h t ht).2.2⟩
  change w.coeff (3*k+4)*w.resultant _ _ _ ≠ 0 ↔ _
  rw [mul_ne_zero_iff]
  constructor
  · rintro ⟨hc,hr⟩
    have d := natDegree_eq_of_le_of_coeff_ne_zero dw hc
    exact ⟨d,(criteria d).1 hr⟩
  · rintro ⟨d,h⟩
    change w.natDegree = 3*k+4 at d
    have wn : w ≠ 0 := by intro z; simp [z] at d
    exact ⟨((congrArg w.coeff d).symm.trans coeff_natDegree) ▸ leadingCoeff_ne_zero.mpr wn,
      (criteria d).2 h⟩

lemma cert_witness (k : ℕ) : ∃ x y : Fin (k+4) → ℂ, certificate k x y ≠ 0 := by
  obtain ⟨f,hm,hd,hs,bdeg,bs⟩ := shifted_H k
  obtain ⟨x,hx,nx⟩ := ordered_nodes k hm hd hs
  have eq : pb x = hessian k f := by
    rw [pb_hessian,nx]
    simp only [Nat.cast_add,Nat.cast_ofNat,hessian]
    ring
  obtain ⟨A,adeg,wdeg,sw,hgood⟩ := shifted_A k (pb x) (nodal x) (eq ▸ bdeg) (eq ▸ bs) (nodal_monic x).ne_zero
  obtain ⟨y,ay⟩ := data_interpolate k hx A adeg
  refine ⟨x,y,(cert_iff k x y).2 ?_⟩
  simp only [equation,ay]
  exact ⟨wdeg,sw,hgood⟩

lemma affine_witness (k : ℕ) : ∃ x y : Fin (k+4) → ℝ, determinant x y ≠ 0 := by
  let x : Fin (k+4) → ℝ := Fin.cons 1 (Fin.cons (-1) (fun _ => 0))
  refine ⟨x,fun i => x i^2,?_⟩
  have h : determinant x (fun i => x i^2) = 4*((k:ℝ)+4)*((k:ℝ)+2) := by
    simp [determinant,cov,x,Fin.sum_univ_succ]
    ring
  rw [h]; positivity

end
end X1Mobius

namespace X1Mobius
noncomputable section
open Polynomial Finset
open OMA.S_arxiv_2402_00648

lemma generic_count (k : ℕ) :
    ∃ p : MvPolynomial (Fin (k+4) ⊕ Fin (k+4)) ℝ, p ≠ 0 ∧
      ∀ x y : Fin (k+4) → ℝ, p.eval (Sum.elim x y) ≠ 0 →
        Nonempty ({m : Fin 4 → ℂ // IsCritical x y m} ≃ Fin (3*k+4)) := by
  classical
  let u : Fin (k+4) → MvPolynomial (Fin (k+4) ⊕ Fin (k+4)) ℝ := fun i => MvPolynomial.X (.inl i)
  let v : Fin (k+4) → MvPolynomial (Fin (k+4) ⊕ Fin (k+4)) ℝ := fun i => MvPolynomial.X (.inr i)
  have hc : certificate k u v ≠ 0 := by
    obtain ⟨x,y,h⟩ := cert_witness k
    let φ := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (Sum.elim x y)
    intro hz
    have he := congrArg φ hz
    simpa [φ,cert_map,u,v,h] using he
  have hd : determinant u v ≠ 0 := by
    obtain ⟨x,y,h⟩ := affine_witness k
    intro hz
    have he := congrArg (MvPolynomial.eval (Sum.elim x y)) hz
    simpa [det_map,u,v,h] using he
  refine ⟨certificate k u v * determinant u v,mul_ne_zero hc hd,?_⟩
  intro x y hp
  have e := (mul_ne_zero_iff.mp (show certificate k x y * determinant x y ≠ 0 by
    simpa [map_mul,cert_map,det_map,u,v] using hp))
  let xc := fun i => (x i : ℂ)
  let yc := fun i => (y i : ℂ)
  have hc' : certificate k xc yc ≠ 0 := by
    have h := (algebraMap ℝ ℂ).injective.ne e.1
    rw [map_zero,cert_map] at h
    exact h
  have hd' : determinant xc yc ≠ 0 := by
    have h := (algebraMap ℝ ℂ).injective.ne e.2
    rw [map_zero,det_map] at h
    exact h
  obtain ⟨deg,hs,hgood⟩ := (cert_iff k xc yc).1 hc'
  have hn : (((k+4:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (show k+4 ≠ 0 by omega)
  obtain ⟨bij⟩ := critical_equiv xc yc hn hd' hgood
  have hnz : equation xc yc ≠ 0 := by intro z; simp [z] at deg
  obtain ⟨r⟩ := roots_equiv (equation xc yc) hs deg hnz
  exact ⟨bij.trans r⟩

end
end X1Mobius

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00648.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  obtain ⟨p,hp,h⟩ := X1Mobius.generic_count k
  refine ⟨p,hp,?_⟩
  intro x y hxy _
  rw [show 3*(k+4)-8=3*k+4 by omega]
  exact h x y hxy
