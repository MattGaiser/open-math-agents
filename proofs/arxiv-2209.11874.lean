import OMAStatements.S_arxiv_2209_11874

open Filter Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section
namespace X1Pell
open OMA.S_arxiv_2209_11874

-- Eisenstein coordinates and the norm x² − xy + y².

theorem ore : omega.re = -1 / 2 := by
  rw [omega, Complex.exp_ofReal_mul_I_re, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem oim : omega.im = Real.sqrt 3 / 2 := by
  rw [omega, Complex.exp_ofReal_mul_I_im, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

theorem oroot : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, ore, oim] <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem onorm : ‖omega‖ = 1 := by exact Complex.norm_exp_ofReal_mul_I _

theorem lsq : lambda ^ 2 = -3 := by
  unfold lambda
  linear_combination 4 * oroot

theorem lcube : lambda ^ 3 = -3 - 6 * omega := by
  rw [pow_succ, lsq, lambda]
  ring

theorem lnorm : ‖lambda‖ = Real.sqrt 3 := by
  have h := congrArg norm lsq
  rw [norm_pow] at h
  norm_num at h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), norm_nonneg lambda,
    Real.sqrt_nonneg (3:ℝ)]

theorem lne : lambda ≠ 0 := by
  intro h
  simpa [h] using lsq

def elt (x y : ℤ) : Eisenstein := (x : Eisenstein) + (y : Eisenstein) * omegaInt

@[simp] theorem elt_val (x y : ℤ) : ((elt x y : Eisenstein) : ℂ) = x + y * omega := rfl

theorem coord (a : Eisenstein) : ∃ x y : ℤ, a = elt x y := by
  suffices H : ∃ x y : ℤ, (a : ℂ) = x + y * omega by
    obtain ⟨x,y,h⟩ := H
    exact ⟨x,y,Subtype.ext h⟩
  generalize hz : (a : ℂ) = w
  have hw : w ∈ Subring.closure {omega} := hz ▸ a.2
  clear hz a
  induction hw using Subring.closure_induction with
  | mem z hz => obtain rfl : z = omega := hz; exact ⟨0,1,by simp⟩
  | zero => exact ⟨0,0,by simp⟩
  | one => exact ⟨1,0,by simp⟩
  | add x y hx hy h1 h2 =>
    obtain ⟨i,j,h⟩ := h1
    obtain ⟨k,l,h'⟩ := h2
    exact ⟨i+k,j+l,by rw [h,h']; push_cast; ring⟩
  | neg x hx h1 =>
    obtain ⟨i,j,h⟩ := h1
    exact ⟨-i,-j,by rw [h]; push_cast; ring⟩
  | mul x y hx hy h1 h2 =>
    obtain ⟨i,j,h⟩ := h1
    obtain ⟨k,l,h'⟩ := h2
    refine ⟨i*k-j*l,i*l+j*k-j*l,?_⟩
    rw [h,h']
    push_cast
    linear_combination (j:ℂ)*l*oroot

def qnorm (x y : ℤ) : ℤ := x^2 - x*y + y^2

theorem enorm (x y : ℤ) : ‖((elt x y : Eisenstein) : ℂ)‖ ^ 2 = (qnorm x y : ℝ) := by
  simp [elt_val, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    ore, oim, qnorm]
  linear_combination ((y:ℝ)^2 / 4) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem nonzero_norm (a : Eisenstein) (h : a ≠ 0) : 1 ≤ ‖(a:ℂ)‖ := by
  obtain ⟨x,y,rfl⟩ := coord a
  have hn : 0 < ‖((elt x y : Eisenstein):ℂ)‖ := norm_pos_iff.mpr (fun t => h (Subtype.ext t))
  have hq : (0:ℝ) < qnorm x y := by rw [← enorm]; positivity
  have hq' : (1:ℝ) ≤ qnorm x y := by
    have hp : (0:ℤ) < qnorm x y := by exact_mod_cast hq
    exact_mod_cast (show (1:ℤ) ≤ qnorm x y by omega)
  nlinarith [enorm x y]

theorem three_not_unit : ¬ (3:Eisenstein) ∣ 1 := by
  rintro ⟨u, hu⟩
  have h : (1:ℂ) = 3 * (u:ℂ) := congrArg Subtype.val hu
  have hu0 : u ≠ 0 := by intro he; rw [he] at h; norm_num at h
  have hn := congrArg norm h
  rw [norm_mul] at hn
  norm_num at hn
  linarith [nonzero_norm u hu0]

theorem primary_nonzero {a : Eisenstein} (h : (3:Eisenstein) ∣ a-1) : a ≠ 0 := by
  rintro rfl
  simpa using (show ¬ (3:Eisenstein) ∣ 1 from three_not_unit) (by simpa using h)

theorem primary_unit {a : Eisenstein} (h : (3:Eisenstein) ∣ a-1) (ha : ‖(a:ℂ)‖ ≤ 1) : a = 1 := by
  obtain ⟨v,hv⟩ := h
  by_contra hn
  have hv' : v ≠ 0 := by rintro rfl; exact hn (sub_eq_zero.mp (by simpa using hv))
  have hc : (a:ℂ) - 1 = 3 * (v:ℂ) := congrArg Subtype.val hv
  have h' := congrArg norm hc
  rw [norm_mul] at h'
  norm_num at h'
  have ht := norm_sub_le (a:ℂ) 1
  simp only [norm_one] at ht
  linarith [nonzero_norm v hv']

-- A coarse Gauss sum bound suffices for convergence far to the right.

theorem norm_dvd (a : Eisenstein) (ha : a ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) = ‖(a:ℂ)‖^2 ∧ a ∣ (N:Eisenstein) := by
  obtain ⟨x,y,rfl⟩ := coord a
  have hq : (0:ℝ) < qnorm x y := by
    rw [← enorm]; have := nonzero_norm _ ha; positivity
  have hp : 0 < qnorm x y := by exact_mod_cast hq
  refine ⟨(qnorm x y).toNat, by omega, ?_, ?_⟩
  · rw [enorm, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  · refine ⟨elt (x-y) (-y), ?_⟩
    apply Subtype.ext
    change (((qnorm x y).toNat:ℕ):ℂ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
    simp only [Subring.coe_mul, elt_val, qnorm]
    push_cast
    linear_combination (y:ℂ)^2 * oroot

theorem quot_bound (a : Eisenstein) (ha : a ≠ 0) :
    Finite (Eisenstein ⧸ Ideal.span {a}) ∧
      (Nat.card (Eisenstein ⧸ Ideal.span {a}) : ℝ) ≤ ‖(a:ℂ)‖^4 := by
  classical
  obtain ⟨N,hN,hsize,hd⟩ := norm_dvd a ha
  let I : Ideal Eisenstein := Ideal.span {a}
  let Q := Eisenstein ⧸ I
  let mk := Ideal.Quotient.mk I
  have hnq : (N:Q) = 0 := by
    rw [← map_natCast mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  let f : Fin N × Fin N → Q := fun t => (t.1.val:Q) + (t.2.val:Q)*mk omegaInt
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨a',rfl⟩ := Ideal.Quotient.mk_surjective (I := I) v
    obtain ⟨x,y,rfl⟩ := coord a'
    have hpos : (0:ℤ) < N := by exact_mod_cast hN
    let ix (k:ℤ) : Fin N := ⟨(k % N).toNat, by
      have h := Int.emod_lt_of_pos k hpos
      omega⟩
    have hix (k:ℤ) : ((ix k).val:Q) = (k:Q) := by
      have hk : ((ix k).val:ℤ) = k % N := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
      rw [← Int.cast_natCast, hk]
      have he := congrArg (fun z : ℤ => (z:Q)) (Int.emod_add_mul_ediv k N)
      simpa [hnq] using he
    exact ⟨(ix x,ix y),by simp [f,elt,map_add,map_mul,hix,mk]⟩
  haveI : Finite Q := Finite.of_surjective f hs
  refine ⟨inferInstance,?_⟩
  have hc := Nat.card_le_card_of_surjective f hs
  simp only [Nat.card_prod, Nat.card_fin] at hc
  calc (Nat.card Q:ℝ) ≤ ((N*N:ℕ):ℝ) := by exact_mod_cast hc
    _ = ‖(a:ℂ)‖^4 := by rw [Nat.cast_mul,hsize]; ring

theorem prime_bound (a b : Eisenstein) : ‖primeSymbol b a‖ ≤ 1 := by
  classical
  unfold primeSymbol
  simp only [Fin.sum_univ_three]
  have h1 : 1 + omega + omega^2 = 0 := by linear_combination oroot
  have h2 : 1 + omega = -(omega^2) := by linear_combination oroot
  have h3 : 1 + omega^2 = -omega := by linear_combination oroot
  have h4 : omega + omega^2 = -1 := by linear_combination oroot
  split_ifs <;> norm_num [h1,h2,h3,h4,onorm,norm_pow]

theorem cubic_bound (a b : Eisenstein) : ‖cubicSymbol b a‖ ≤ 1 := by
  classical
  simp only [cubicSymbol]
  split <;> rename_i h
  · rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => prime_bound _ _)
  · simp

theorem gauss_bound (μ:ℂ) (a:Eisenstein) (ha:a≠0) : ‖gaussSum μ a‖ ≤ ‖(a:ℂ)‖^4 := by
  classical
  obtain ⟨hfin,hcard⟩ := quot_bound a ha
  letI : Fintype (Eisenstein ⧸ Ideal.span {a}) := Fintype.ofFinite _
  unfold OMA.S_arxiv_2209_11874.gaussSum
  rw [tsum_fintype]
  refine (norm_sum_le _ _).trans <| le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_) ?_
  · intro r hr
    rw [norm_mul, additiveCharacter, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact cubic_bound _ _
  · simpa [Nat.card_eq_fintype_card] using hcard

theorem char_int (a:Eisenstein) : additiveCharacter (a:ℂ) = 1 := by
  obtain ⟨x,y,rfl⟩ := coord a
  unfold additiveCharacter
  convert Complex.exp_int_mul_two_pi_mul_I (2*x-y) using 2
  simp [Complex.mul_re,elt_val,ore]
  push_cast
  ring

theorem gauss_one (μ:Eisenstein) : gaussSum (μ:ℂ) 1 = 1 := by
  classical
  haveI : Subsingleton (Eisenstein ⧸ Ideal.span {(1:Eisenstein)}) := by
    rw [Ideal.span_singleton_one]; infer_instance
  have (r:Eisenstein) : cubicSymbol (3*r) 1 = 1 := by
    have h : {p:Eisenstein | Prime p ∧ (3:Eisenstein) ∣ p-1 ∧ p ∣ 1} = ∅ := by
      ext p; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨hp,_,hd⟩; exact hp.not_unit (isUnit_of_dvd_one hd)
    simp [cubicSymbol,h]
  unfold OMA.S_arxiv_2209_11874.gaussSum
  rw [tsum_eq_single (0:Eisenstein ⧸ Ideal.span {(1:Eisenstein)}) (fun r hr => (hr (Subsingleton.elim _ _)).elim)]
  dsimp only
  rw [this,one_mul]
  rw [Subring.coe_one,div_one]
  exact char_int (3 * μ * ((0:Eisenstein ⧸ Ideal.span {(1:Eisenstein)}).out))

-- The defining theta decompositions give a uniform polynomial coefficient bound.

theorem shape_norm (n k j : ℕ) (u μ : ℂ) (a b : Eisenstein) (hu:‖u‖=1)
    (h : μ = u * omega^j * lambda^(3*(n:ℤ)-(k:ℤ)) * (a:ℂ) * (b:ℂ)^3) :
    ‖μ‖ * ‖lambda‖ ^ k = (‖lambda‖ ^ n)^3 * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 := by
  rw [h]
  simp only [norm_mul,norm_pow,norm_zpow,hu,onorm,one_pow,one_mul]
  have hn : ‖lambda‖ ≠ 0 := norm_ne_zero_iff.mpr lne
  rw [zpow_sub₀ hn, show 3*(n:ℤ) = ((n*3:ℕ):ℤ) by push_cast; ring,
    zpow_natCast,zpow_natCast,pow_mul]
  field_simp

theorem lrange : 1 < ‖lambda‖ ∧ ‖lambda‖ < 2 ∧ ‖lambda‖^2 = 3 := by
  rw [lnorm]
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  exact ⟨by nlinarith [Real.sqrt_nonneg (3:ℝ)],by nlinarith [Real.sqrt_nonneg (3:ℝ)],h⟩

theorem sign_norm {u:ℂ} (hu:u=1 ∨ u= -1) : ‖u‖=1 := by rcases hu with rfl|rfl <;> simp

theorem phase_norm (j:Fin 3) : ‖phase j‖=1 := by
  unfold phase
  split
  · simp
  · exact Complex.norm_exp_ofReal_mul_I _

theorem three_half (n:ℕ) : (3:ℝ)^((n:ℝ)/2) = ‖lambda‖^n := by
  rw [lnorm, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3:ℝ))]
  congr 1; ring

theorem aux_theta_bound {μ:ℂ} {a b:Eisenstein} {n k:ℕ} (ha : a≠0) (hb : b≠0)
    (hk:k≤4) (hs : ‖μ‖ * ‖lambda‖^k = (‖lambda‖ ^ n)^3 * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3) :
    ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * (20 * ‖lambda‖^n) ≤
      20 * (16*(1+‖μ‖))^6 := by
  let T := 16*(1+‖μ‖)
  have hT : 1 ≤ T := by dsimp [T]; linarith [norm_nonneg μ]
  have hn : 1 ≤ ‖lambda‖^n := one_le_pow₀ lrange.1.le
  have hA := nonzero_norm _ ha
  have hB := nonzero_norm _ hb
  have h3 : 1 ≤ ‖(b:ℂ)‖^3 := one_le_pow₀ hB
  have hnc : 1 ≤ (‖lambda‖ ^ n)^3 := one_le_pow₀ hn
  have htotal : (‖lambda‖ ^ n)^3 * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 ≤ T := by
    rw [← hs]
    have hk' : ‖lambda‖^k ≤ 2^4 := (pow_le_pow_right₀ lrange.1.le hk).trans (by gcongr; exact lrange.2.1.le)
    dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left hk' (norm_nonneg μ)]
  have A : ‖(a:ℂ)‖ ≤ T := calc
    _ = 1 * ‖(a:ℂ)‖ * 1 := by ring
    _ ≤ (‖lambda‖ ^ n)^3 * ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 := by gcongr
    _ ≤ _ := htotal
  have B : ‖(b:ℂ)‖ ≤ T := calc
    _ ≤ ‖(b:ℂ)‖^3 := le_self_pow₀ hB (by decide)
    _ ≤ _ := by calc
      _ = 1 * 1 * ‖(b:ℂ)‖^3 := by ring
      _ ≤ _ := by gcongr
      _ ≤ _ := htotal
  have N : ‖lambda‖^n ≤ T := calc
    _ ≤ (‖lambda‖^n)^3 := le_self_pow₀ hn (by decide)
    _ ≤ _ := by calc
      _ = (‖lambda‖^n)^3 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
      _ ≤ _ := htotal
  have d : ‖(b:ℂ)‖ / ‖(a:ℂ)‖ ≤ T := (div_le_self (norm_nonneg _) hA).trans B
  calc _ ≤ T^4 * T * (20*T) := by gcongr
    _ = _ := by dsimp [T]; ring

theorem size_factor (a b : Eisenstein) (t : ℝ) :
    ‖((‖(b:ℂ)/(a:ℂ)‖ * (3:ℝ)^t:ℝ):ℂ)‖ = (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * 3^t := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_div]

theorem bound_theta (μ:ℂ) : ‖theta μ‖ ≤ 20 * (16*(1+‖μ‖))^6 := by
  classical
  unfold theta
  split <;> rename_i h
  · let z := Classical.choose h
    change ‖z‖ ≤ _
    obtain ⟨a,b,n,j,u,hd,hn,hu,hmu,hz⟩ | ⟨a,b,n,u,hd,hu,hmu,hz⟩ := Classical.choose_spec h
    · have ha := primary_nonzero hd.2.1
      have hb := primary_nonzero hd.2.2
      have hsh := shape_norm n 4 j.val u μ a b (sign_norm hu) hmu
      have hp : (3:ℝ)^((n:ℝ)/2+2) ≤ 20*‖lambda‖^n := by
        rw [Real.rpow_add (by norm_num : (0:ℝ)<3), three_half]
        norm_num; linarith [pow_nonneg (norm_nonneg lambda) n]
      rw [show z = _ from hz]
      rw [norm_mul,norm_mul,phase_norm,one_mul,norm_star,size_factor]
      calc _ ≤ ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * (20 * ‖lambda‖^n) := by
              rw [← mul_assoc]; gcongr; exact gauss_bound _ a ha
        _ ≤ _ := aux_theta_bound ha hb (by decide : 4≤4) hsh
    · have ha := primary_nonzero hd.2.1
      have hb := primary_nonzero hd.2.2
      have hsh := shape_norm n 3 0 u μ a b (sign_norm hu) (by simpa using hmu)
      have hp : (3:ℝ)^(((n:ℝ)+5)/2) ≤ 20*‖lambda‖^n := by
        rw [show ((n:ℝ)+5)/2 = n/2 + (1/2+2) by ring,
          Real.rpow_add (by norm_num : (0:ℝ)<3),three_half,Real.rpow_add (by norm_num : (0:ℝ)<3),
          ← Real.sqrt_eq_rpow,← lnorm]
        norm_num
        rw [mul_comm (20:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [lrange.2.1]) (by positivity)
      rw [show z = _ from hz]
      rw [norm_mul,norm_star,size_factor]
      calc _ ≤ ‖(a:ℂ)‖^4 * (‖(b:ℂ)‖ / ‖(a:ℂ)‖) * (20 * ‖lambda‖^n) := by
              rw [← mul_assoc]; gcongr; exact gauss_bound _ a ha
        _ ≤ _ := aux_theta_bound ha hb (by decide : 3≤4) hsh
  · simp only [norm_zero]; positivity

-- At a unit divided by lambda only the first theta branch with n = 1 contributes.

def weight : ℝ := (3:ℝ)^((1:ℝ)/2+2)

theorem weight_pos : 0 < weight := by unfold weight; positivity

theorem phase_pos (j:Fin 3) : 0 < (phase j).re := by
  fin_cases j <;> norm_num [phase,Complex.exp_ofReal_mul_I_re,← Complex.ofReal_div] <;>
    apply Real.cos_pos_of_mem_Ioo <;> constructor <;> linarith [Real.pi_pos]

theorem gauss_phase (j:Fin 3) : OMA.S_arxiv_2209_11874.gaussSum (omega^j.val*lambda^2) 1 = 1 := by
  rw [lsq]
  convert gauss_one (omegaInt^j.val * (-3:Eisenstein)) using 2
  rfl

theorem no_zero_branch (e a b : Eisenstein) (hd:ThetaDecomposition a b) (u:ℂ) (hu:u=1 ∨ u= -1)
    (h:(e:ℂ)/lambda = u * lambda^(-3:ℤ) * (a:ℂ) * (b:ℂ)^3) : False := by
  have rel : (e:ℂ)*lambda^2 = u*(a:ℂ)*(b:ℂ)^3 := by
    calc _ = ((e:ℂ)/lambda) * lambda^3 := by field_simp [lne] <;> ring
      _ = _ := by rw [h]; simp only [zpow_neg,zpow_ofNat]; field_simp [lne]
  rw [lsq] at rel
  have hab : (3:Eisenstein) ∣ a*b^3 := by
    rcases hu with rfl|rfl
    · refine ⟨-e,Subtype.ext ?_⟩; change (a:ℂ)*(b:ℂ)^3 = 3*(-(e:ℂ)); linear_combination -rel
    · refine ⟨e,Subtype.ext ?_⟩; change (a:ℂ)*(b:ℂ)^3 = 3*(e:ℂ); linear_combination rel
  obtain ⟨k,hk⟩ := hd.2.1
  obtain ⟨l,hl⟩ := hd.2.2
  have hab' : (3:Eisenstein) ∣ a*b^3-1 := by
    refine ⟨k*b^3+l*(b^2+b+1),?_⟩
    linear_combination b^3*hk+(b^2+b+1)*hl
  exact three_not_unit (by simpa using dvd_sub hab hab')

theorem nth_shape {A B : ℝ} (hA:1≤A) (hB:1≤B) (n:ℕ) :
    (‖lambda‖^n)^3 ≤ (‖lambda‖^n)^3*A*B^3 := by
  calc _ = (‖lambda‖^n)^3*1*1 := by ring
    _ ≤ _ := by gcongr; exact one_le_pow₀ hB

theorem unit_form (e:Eisenstein) (v:ℂ) (j:Fin 3) (hv : v=1 ∨ v= -1)
    (he:(e:ℂ) = v*omega^j.val) :
    ∃ i : Fin 3, ∃ u:ℂ, (u=1 ∨ u= -1) ∧ (e:ℂ) = u*omega^i.val ∧
      theta ((e:ℂ)/lambda) = phase i * (weight:ℂ) := by
  classical
  have hd1 : ThetaDecomposition 1 1 := by simp [ThetaDecomposition]
  have hx : ∃ z, ThetaValue ((e:ℂ)/lambda) z := by
    refine ⟨phase j*(weight:ℂ),Or.inl ⟨1,1,1,j,v,hd1,by decide,hv,?_,?_⟩⟩
    · rw [he]; norm_num [div_eq_mul_inv]
    · simp [gauss_phase,weight]
  unfold theta
  rw [dif_pos hx]
  have hen : ‖(e:ℂ)‖=1 := by rw [he,norm_mul,norm_pow,onorm,sign_norm hv]; simp
  have hp := lrange.1
  have hl : 0 < ‖lambda‖ := by linarith
  obtain ⟨a,b,n,i,u,hd,hn,hu,hmu,hz⟩ | ⟨a,b,n,u,hd,hu,hmu,hz⟩ := Classical.choose_spec hx
  · have ha := nonzero_norm _ (primary_nonzero hd.2.1)
    have hb := nonzero_norm _ (primary_nonzero hd.2.2)
    have hs := shape_norm n 4 i.val u _ a b (sign_norm hu) hmu
    rw [norm_div,hen,show 1/‖lambda‖ * ‖lambda‖^4 = ‖lambda‖^3 by field_simp <;> ring] at hs
    have hn1 : n=1 := by
      by_contra hh
      have h2 : ‖lambda‖^2 ≤ ‖lambda‖^n := pow_le_pow_right₀ hp.le (by omega)
      have hc := (pow_le_pow_left₀ (by positivity) h2 3).trans (nth_shape ha hb n)
      rw [← hs] at hc
      have ht : ‖lambda‖^3 < (‖lambda‖^2)^3 := by gcongr; nlinarith
      linarith
    subst n
    simp only [pow_one] at hs
    have hab : ‖(a:ℂ)‖ * ‖(b:ℂ)‖^3 = 1 := by
      apply (mul_left_cancel₀ (show ‖lambda‖^3 ≠ 0 by positivity))
      linear_combination -hs
    have ha1 : a=1 := primary_unit hd.2.1 <| calc
      _ = ‖(a:ℂ)‖*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hb) (norm_nonneg _)
      _ = _ := hab
    have hb1 : b=1 := primary_unit hd.2.2 <| calc
      _ ≤ ‖(b:ℂ)‖^3 := le_self_pow₀ hb (by decide)
      _ = 1*‖(b:ℂ)‖^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := hab
    subst a; subst b
    refine ⟨i,u,hu,?_,?_⟩
    · norm_num [div_eq_mul_inv] at hmu
      exact hmu.resolve_right lne
    · simpa [gauss_phase,weight] using hz
  · have ha := nonzero_norm _ (primary_nonzero hd.2.1)
    have hb := nonzero_norm _ (primary_nonzero hd.2.2)
    rcases Nat.eq_zero_or_pos n with h0|hn
    · subst n
      exact (no_zero_branch e a b hd u hu (by norm_num at hmu ⊢; exact hmu)).elim
    · have hs := shape_norm n 3 0 u _ a b (sign_norm hu) (by simpa using hmu)
      rw [norm_div,hen,show 1/‖lambda‖ * ‖lambda‖^3 = ‖lambda‖^2 by field_simp <;> ring] at hs
      have hn' : ‖lambda‖ ≤ ‖lambda‖^n := le_self_pow₀ hp.le hn.ne'
      have hc := (pow_le_pow_left₀ (norm_nonneg _) hn' 3).trans (nth_shape ha hb n)
      rw [← hs] at hc
      have hlt : ‖lambda‖^2 < ‖lambda‖^3 := pow_lt_pow_right₀ hp (by decide)
      linarith

theorem unit_re_pos (e:Eisenstein) (v:ℂ) (j:Fin 3) (hv : v=1 ∨ v= -1)
    (he:(e:ℂ) = v*omega^j.val) : 0 < (theta ((e:ℂ)/lambda)).re := by
  obtain ⟨i,u,hu,h,h1⟩ := unit_form e v j hv he
  rw [h1,Complex.mul_re]; simp; exact mul_pos (phase_pos _) weight_pos

theorem sign_theta (e:Eisenstein) (he:(e:ℂ)=1 ∨ (e:ℂ)= -1) : theta ((e:ℂ)/lambda) = (weight:ℂ) := by
  obtain ⟨i,u,hu,he',hv⟩ := unit_form e (e:ℂ) 0 he (by simp)
  have hi : i.val=0 := by
    have hh : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hh with h|h|h
    · exact h
    · rw [h,pow_one] at he'
      rcases he with h|h <;> rcases hu with rfl|rfl <;> rw [h] at he' <;>
        have hr := congrArg Complex.re he' <;> norm_num [ore] at hr
    · rw [h,show omega^2 = -1-omega by linear_combination oroot] at he'
      rcases he with h|h <;> rcases hu with rfl|rfl <;> rw [h] at he' <;>
        have hr := congrArg Complex.re he' <;> norm_num [ore] at hr
  simpa [phase,hi] using hv

-- The squared norm equation singles out two points of radius one third.

def nu (a:Eisenstein) : ℂ := (a:ℂ)/lambda^3

def radius (a:Eisenstein) : ℝ := ‖nu a*(1+2*nu a)‖

def coeff (a:Eisenstein) : ℂ := theta (nu a)*star (theta (1+2*nu a))

def base (a:Eisenstein) : ℝ := (radius a)⁻¹

theorem radius_eq (a:Eisenstein) : radius a = ‖(a:ℂ)‖ * ‖lambda^3 + 2*(a:ℂ)‖ / 27 := by
  unfold radius nu
  rw [show (a:ℂ)/lambda^3*(1+2*((a:ℂ)/lambda^3)) =
    ((a:ℂ)*(lambda^3+2*(a:ℂ)))/lambda^6 by field_simp [lne] <;> ring]
  rw [norm_div, norm_mul, norm_pow,show ‖lambda‖^6 = (‖lambda‖^2)^3 by ring, lrange.2.2]
  norm_num

theorem rad_bound (a:Eisenstein) : 2*‖(a:ℂ)‖ ≤ ‖lambda^3+2*(a:ℂ)‖ + 8 := by
  have h := norm_sub_le (lambda^3+2*(a:ℂ)) (lambda^3)
  rw [add_sub_cancel_left,norm_mul,norm_pow] at h
  norm_num at h
  linarith [show ‖lambda‖^3 ≤ 2^3 by gcongr; exact lrange.2.1.le]

theorem coord_bounds (x y:ℤ) : |(x:ℝ)| ≤ 2*‖((elt x y:Eisenstein):ℂ)‖ ∧
    |(y:ℝ)| ≤ 2*‖((elt x y:Eisenstein):ℂ)‖ := by
  have h := enorm x y
  simp only [qnorm,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul] at h
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg ((x:ℝ)-2*(y:ℝ)),sq_nonneg ((y:ℝ)-2*(x:ℝ)),sq_nonneg (x:ℝ),sq_nonneg (y:ℝ)]

def points : Finset Eisenstein := {elt 0 3,elt 3 3}

theorem ternary_shell (x y : ℤ) (hx : -12 ≤ x ∧ x ≤ 12) (hy : -12 ≤ y ∧ y ≤ 12)
    (h : qnorm x y * qnorm (2*x-3) (2*y-6) = 81) :
    (x=0 ∧ y=3) ∨ (x=3 ∧ y=3) := by
  let i : Fin 25 := ⟨(x+12).toNat,by omega⟩
  let j : Fin 25 := ⟨(y+12).toNat,by omega⟩
  have he : ∀ i j : Fin 25,
      let X : ℤ := (i.val:ℤ)-12
      let Y : ℤ := (j.val:ℤ)-12
      qnorm X Y*qnorm (2*X-3) (2*Y-6)=81 → (X=0 ∧ Y=3) ∨ (X=3 ∧ Y=3) := by decide
  have hi : (i.val:ℤ)-12 = x := by dsimp [i]; omega
  have hj : (j.val:ℤ)-12 = y := by dsimp [j]; omega
  have hh := he i j
  dsimp only at hh
  rw [hi,hj] at hh
  exact hh h

theorem numerator_coords (x y:ℤ) : lambda^3 + 2*((elt x y:Eisenstein):ℂ) =
    ((elt (2*x-3) (2*y-6):Eisenstein):ℂ) := by
  rw [lcube]; simp only [elt_val]; push_cast; ring

theorem radius_shell (a:Eisenstein) : base a = 3 ↔ a∈points := by
  classical
  have be : base a=3 ↔ ‖(a:ℂ)‖*‖lambda^3+2*(a:ℂ)‖=9 := by
    rw [base,radius_eq,inv_eq_iff_eq_inv]; constructor <;> intro h <;> linarith
  rw [be]
  obtain ⟨x,y,rfl⟩ := coord a
  constructor
  · intro h
    have hb := rad_bound (elt x y)
    have h6 : ‖((elt x y:Eisenstein):ℂ)‖ ≤ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left hb (norm_nonneg ((elt x y:Eisenstein):ℂ))]
    have hc := coord_bounds x y
    rw [abs_le,abs_le] at hc
    have hx : (-12:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) ≤ 12 := by constructor <;> linarith [hc.1.1,hc.1.2]
    have hy : (-12:ℝ) ≤ (y:ℝ) ∧ (y:ℝ) ≤ 12 := by constructor <;> linarith [hc.2.1,hc.2.2]
    rw [numerator_coords] at h
    have he := congrArg (fun t:ℝ => t^2) h
    change (_ * _)^2 = (9:ℝ)^2 at he
    rw [mul_pow,enorm,enorm] at he
    have hi : qnorm x y * qnorm (2*x-3) (2*y-6) = 81 := by exact_mod_cast he
    rcases ternary_shell x y (by exact_mod_cast hx) (by exact_mod_cast hy) hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [points]
  · simp only [points, Finset.mem_insert, Finset.mem_singleton]
    have N (i j:ℤ) (hr : qnorm i j=9) : ‖((elt i j:Eisenstein):ℂ)‖=3 := by
      have ht := enorm i j
      rw [hr] at ht
      change _^2 = (9:ℝ) at ht
      nlinarith [norm_nonneg ((elt i j:Eisenstein):ℂ)]
    rintro (h|h) <;> rw [h,numerator_coords,N _ _ (by decide),N _ _ (by decide)] <;> norm_num

-- Both terms at the selected radius have strictly positive real part.

theorem first_nu (a e:Eisenstein) (h:(a:ℂ) = -3*(e:ℂ)) : nu a = (e:ℂ)/lambda := by
  unfold nu
  rw [h,show lambda^3 = (-3)*lambda by rw [pow_succ,lsq]]
  field_simp [lne]

theorem second_nu (a e:Eisenstein) (h:lambda^3+2*(a:ℂ) = -3*(e:ℂ)) : 1+2*nu a = (e:ℂ)/lambda := by
  calc _ = (lambda^3+2*(a:ℂ))/lambda^3 := by unfold nu; field_simp [lne]
    _ = _ := by rw [h,show lambda^3 = (-3)*lambda by rw [pow_succ,lsq]]; field_simp [lne]

theorem coeff_positive (a:Eisenstein) (ha:a∈points) : 0 < (coeff a).re := by
  classical
  have h (a e t:Eisenstein) (v:ℂ) (j:Fin 3) (hv:v=1 ∨ v= -1) (he:(e:ℂ)=v*omega^j.val)
      (ht:(t:ℂ)=1 ∨ (t:ℂ)= -1) (h1:(a:ℂ)= -3*(e:ℂ)) (h2:lambda^3+2*(a:ℂ)= -3*(t:ℂ)) :
      0 < (coeff a).re := by
    rw [coeff,second_nu a t h2,first_nu a e h1,sign_theta t ht]
    simpa [Complex.mul_re] using mul_pos (unit_re_pos e v j hv he) weight_pos
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · refine h (elt 0 3) (-omegaInt) 1 (-1) 1 (Or.inr rfl) (by change -omega = (-1)*omega^1; ring) (Or.inl rfl) ?_ ?_
    · simp only [elt_val,Int.cast_zero,Int.cast_ofNat,Subring.coe_neg]; change (0:ℂ)+3*omega = -3*(-omega); ring
    · rw [lcube]; simp only [elt_val,Int.cast_zero,Int.cast_ofNat,Subring.coe_one]; change -3-6*omega+2*(0+3*omega) = -3*1; ring
  · refine h (elt 3 3) (omegaInt^2) (-1) 1 2 (Or.inl rfl) (by change omega^2 = 1*omega^2; ring) (Or.inr rfl) ?_ ?_
    · change (3:ℂ)+3*omega = -3*omega^2; linear_combination 3*oroot
    · rw [lcube]; change -3-6*omega+2*(3+3*omega) = -3*(-1); ring

-- Summability of a fixed fourth power majorant controls every sufficiently large exponent.

def height (a:Eisenstein) : ℝ := 1+‖(a:ℂ)‖

theorem height_ge (a:Eisenstein) : 1 ≤ height a := by unfold height; linarith [norm_nonneg (a:ℂ)]

def coordPair (a:Eisenstein) : ℤ × ℤ := (Classical.choose (coord a), Classical.choose (Classical.choose_spec (coord a)))

theorem pair_spec (a:Eisenstein) : a=elt (coordPair a).1 (coordPair a).2 := Classical.choose_spec (Classical.choose_spec (coord a))

theorem pair_inj : Function.Injective coordPair := by
  intro a b h
  rw [pair_spec a,pair_spec b,h]

def intWeight (x:ℤ) : ℝ := (1+(x:ℝ)^2)⁻¹

theorem int_weight_sum : Summable intWeight := by
  have h : Summable (fun n:ℤ => (if n=0 then (1:ℝ) else 0) + 1/(n:ℝ)^2) := by
    exact (summable_of_ne_finset_zero (s:={0}) (by simp)).add (Real.summable_one_div_int_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun n => by unfold intWeight; positivity) _ h
  intro n; by_cases hn:n=0
  · simp [intWeight,hn]
  · simp only [if_neg hn,zero_add,intWeight,one_div]
    exact inv_anti₀ (by exact sq_pos_of_ne_zero (by exact_mod_cast hn)) (by linarith)

theorem height_summable : Summable (fun a:Eisenstein => (height a^4)⁻¹) := by
  have hp := (int_weight_sum.mul_of_nonneg int_weight_sum (fun n => by unfold intWeight; positivity)
    (fun n => by unfold intWeight; positivity)).comp_injective pair_inj
  apply Summable.of_nonneg_of_le (fun a => by have := height_ge a; positivity) _ (hp.mul_left 25)
  intro a
  change (height a^4)⁻¹ ≤ 25*(intWeight (coordPair a).1 * intWeight (coordPair a).2)
  let x := (coordPair a).1
  let y := (coordPair a).2
  have hc := coord_bounds x y
  rw [← pair_spec a] at hc
  have h (k:ℤ) (hk:|(k:ℝ)| ≤ 2*‖(a:ℂ)‖) : 1+(k:ℝ)^2 ≤ 5*(height a)^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (k:ℝ)) hk 2
    rw [sq_abs] at hh
    unfold height; nlinarith [norm_nonneg (a:ℂ),sq_nonneg ‖(a:ℂ)‖]
  have hh := mul_le_mul (h x hc.1) (h y hc.2) (by positivity) (by positivity)
  change (height a^4)⁻¹ ≤ 25*((1+(x:ℝ)^2)⁻¹ * (1+(y:ℝ)^2)⁻¹)
  have H : 0<height a := lt_of_lt_of_le zero_lt_one (height_ge a)
  field_simp
  nlinarith

def box (N:ℤ) : Finset Eisenstein := by
  classical
  exact ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)).image (fun p => elt p.1 p.2)

theorem box_mem (N x y:ℤ) (hx : -N≤x ∧ x≤N) (hy : -N≤y ∧ y≤N) : elt x y ∈ box N := by
  classical
  unfold box
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hx,Finset.mem_Icc.mpr hy⟩,rfl⟩

def cap : ℤ := Classical.choose (show ∃ n:ℤ, 200≤n from ⟨200,le_rfl⟩)

theorem cap_ge : 200≤cap := Classical.choose_spec (show ∃ n:ℤ, 200≤n from ⟨200,le_rfl⟩)

def small : Finset Eisenstein := box cap

theorem mem_small_of_norm (a:Eisenstein) (ha:‖(a:ℂ)‖≤100) : a∈small := by
  obtain ⟨x,y,rfl⟩ := coord a
  have hc := coord_bounds x y
  rw [abs_le,abs_le] at hc
  have hx : (-200:ℝ)≤(x:ℝ) ∧ (x:ℝ)≤200 := by constructor <;> linarith [hc.1.1,hc.1.2]
  have hy : (-200:ℝ)≤(y:ℝ) ∧ (y:ℝ)≤200 := by constructor <;> linarith [hc.2.1,hc.2.2]
  rw [small]
  have hx' : -200≤x ∧ x≤200 := by exact_mod_cast hx
  have hy' : -200≤y ∧ y≤200 := by exact_mod_cast hy
  have H := cap_ge
  exact box_mem cap x y (by omega) (by omega)

theorem big_radius (a:Eisenstein) (ha:a∉small) : height a ≤ radius a := by
  have hh : 100 < ‖(a:ℂ)‖ := lt_of_not_ge (fun h => ha (mem_small_of_norm a h))
  rw [radius_eq,height]
  have h := mul_le_mul_of_nonneg_left (rad_bound a) (norm_nonneg (a:ℂ))
  nlinarith [mul_nonneg (show 0 ≤ ‖(a:ℂ)‖-100 by linarith) (norm_nonneg (a:ℂ))]

def coeffBound : ℝ := (20*32^6)^2

theorem coeff_bound (a:Eisenstein) : ‖coeff a‖ ≤ coeffBound*(height a)^12 := by
  have hh := height_ge a
  have hν : ‖nu a‖ ≤ ‖(a:ℂ)‖ := by
    unfold nu; rw [norm_div,norm_pow]; exact div_le_self (norm_nonneg _) (one_le_pow₀ lrange.1.le)
  have htt := norm_add_le (1:ℂ) (2*nu a)
  rw [norm_mul] at htt
  norm_num at htt
  have h1 : 16*(1+‖nu a‖) ≤ 32*height a := by unfold height; linarith [norm_nonneg (a:ℂ)]
  have h2 : 16*(1+‖1+2*nu a‖) ≤ 32*height a := by unfold height; linarith
  rw [coeff,norm_mul,norm_star]
  calc _ ≤ (20 * (16*(1+‖nu a‖))^6)*(20 * (16*(1+‖1+2*nu a‖))^6) := by
              gcongr <;> exact bound_theta _
    _ ≤ (20 * (32*height a)^6)*(20*(32*height a)^6) := by gcongr
    _ = _ := by unfold coeffBound; ring

def term (n:ℕ) (a:Eisenstein) : ℂ := coeff a*(base a:ℂ)^n

theorem tail_bound (n:ℕ) (hn:16≤n) (a:Eisenstein) (ha:a∉small) :
    ‖term n a‖ ≤ coeffBound*(height a^4)⁻¹ := by
  have h := big_radius a ha
  have hh := height_ge a
  have hr : 1 ≤ radius a := hh.trans h
  have hrp : 0<radius a := by linarith
  have hhp : 0<height a := by linarith
  have hc : 0≤coeffBound := by unfold coeffBound; positivity
  rw [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,base,abs_of_pos (inv_pos.mpr hrp),inv_pow]
  have hpow : height a^16 ≤ radius a^n :=
    (pow_le_pow_left₀ hhp.le h 16).trans (pow_le_pow_right₀ hr hn)
  calc _ ≤ (coeffBound*height a^12)*(height a^16)⁻¹ := by
              exact mul_le_mul (coeff_bound a) (inv_anti₀ (by positivity) hpow) (by positivity) (by positivity)
    _ = _ := by field_simp <;> ring

theorem pell_nat (n:ℕ) : pellSeries 2 (n:ℂ) = ∑' a, term n a := by
  unfold pellSeries
  apply tsum_congr
  intro a
  change coeff a * ((radius a:ℂ)^(-(n:ℂ))) = coeff a * ((radius a)⁻¹:ℝ)^n
  rw [Complex.cpow_neg,Complex.cpow_natCast,Complex.ofReal_inv,inv_pow]

-- A finite difference eliminates one exponential at a time while preserving polynomial growth.

def PolyBound (f:ℕ→ℂ) : Prop := ∃ C:ℝ, 0≤C ∧ ∀ᶠ n:ℕ in atTop, ‖f n‖ ≤ C*(n:ℝ)^4

theorem poly_diff {f:ℕ→ℂ} (h:PolyBound f) (r:ℝ) : PolyBound (fun n => f (n+1) - (r:ℂ)*f n) := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C*(16+|r|),by positivity,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h1 := hN n (by omega)
  have h2 := hN (n+1) (by omega)
  have hp : ((n:ℝ)+1)^4 ≤ (2*n)^4 := by gcongr; linarith
  push_cast at h2
  calc ‖f (n+1)-(r:ℂ)*f n‖ ≤ ‖f (n+1)‖ + ‖(r:ℂ)*f n‖ := norm_sub_le _ _
    _ ≤ C*(2*n)^4 + |r| *(C*(n:ℝ)^4) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left hp hC)) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    _ = _ := by ring

theorem pure_vanish (z:ℂ) (hz:PolyBound (fun n => z*(3:ℂ)^n)) : z=0 := by
  obtain ⟨C,_,hh⟩ := hz
  have ht : Tendsto (fun n:ℕ => C*((n:ℝ)^4/3^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<3)).const_mul C
  have hle : ‖z‖ ≤ 0 := ge_of_tendsto ht <| hh.mono fun n hn => by
    rw [norm_mul,norm_pow] at hn
    have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
    rw [h3] at hn
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hn
  exact norm_le_zero_iff.mp hle

theorem finite_vanish {ι:Type*} (S:Finset ι) (r:ι→ℝ) (w:ι→ℂ) (z:ℂ)
    (hr:∀ i∈S, r i≠3) (h:PolyBound (fun n => z*(3:ℂ)^n+∑ i∈S,w i*(r i:ℂ)^n)) : z=0 := by
  classical
  induction S using Finset.induction_on generalizing w z with
  | empty => exact pure_vanish z (by simpa using h)
  | @insert a S ha ih =>
    have hc := poly_diff h (r a)
    let w' (i:ι) := w i*((r i:ℂ)-(r a:ℂ))
    have hh : PolyBound (fun n => (z*(3-(r a:ℂ)))*(3:ℂ)^n+∑ i∈S,w' i*(r i:ℂ)^n) := by
      convert hc using 1
      ext n
      simp only [Finset.sum_insert ha,pow_succ, mul_add,Finset.mul_sum,w']
      rw [show (∑ i∈S,w i*((r i:ℂ)-(r a:ℂ))*(r i:ℂ)^n) =
        (∑ i∈S,w i*((r i:ℂ)^n*(r i:ℂ))) - (∑ i∈S,(r a:ℂ)*(w i*(r i:ℂ)^n)) by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i hi; ring]
      ring
    have he := ih w' (z*(3-(r a:ℂ))) (fun i hi => hr i (Finset.mem_insert_of_mem hi)) hh
    have hne : (3:ℂ)-(r a:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hr a (Finset.mem_insert_self _ _)).symm)
    exact (mul_eq_zero.mp he).resolve_right hne

theorem series_small (n:ℕ) (hn:16≤n) :
    ‖∑ a∈small,term n a‖ ≤ ‖pellSeries 2 (n:ℂ)‖ + coeffBound*(∑' a:Eisenstein, (height a^4)⁻¹) := by
  classical
  let R (a:Eisenstein) : ℂ := if a∈small then 0 else term n a
  let F (a:Eisenstein) : ℂ := if a∈small then term n a else 0
  have hr (a:Eisenstein) : ‖R a‖ ≤ coeffBound*(height a^4)⁻¹ := by
    dsimp [R]; split
    · rw [norm_zero]; unfold coeffBound; positivity
    · exact tail_bound n hn a (by assumption)
  have H := height_summable.mul_left coeffBound
  have hR := Summable.of_nonneg_of_le (fun a => norm_nonneg (R a)) hr H
  have hF : Summable F := summable_of_ne_finset_zero (s:=small) (fun a ha => if_neg ha)
  have hid : ∑' a, F a = ∑ a∈small,term n a := by
    rw [tsum_eq_sum (s:=small) (fun a ha => show F a=0 from if_neg ha)]
    exact Finset.sum_congr rfl (fun a ha => if_pos ha)
  have he : (∑ a∈small,term n a)+(∑' a,R a) = pellSeries 2 (n:ℂ) := by
    rw [← hid,← hF.tsum_add hR.of_norm,pell_nat]
    apply tsum_congr; intro a; by_cases ha:a∈small <;> simp [F,R,ha]
  have htail : ‖∑' a,R a‖ ≤ coeffBound*(∑' a:Eisenstein,(height a^4)⁻¹) := by
    rw [← height_summable.tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hR).trans (hR.tsum_le_tsum hr H)
  calc _ = ‖pellSeries 2 (n:ℂ) - ∑' a,R a‖ := by rw [← he,add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (le_refl _) htail)

theorem points_subset : points ⊆ small := by
  intro a ha
  apply mem_small_of_norm
  have h := (radius_shell a).mpr ha
  have hr : radius a=1/3 := by rw [base,inv_eq_iff_eq_inv] at h; simpa [one_div] using h
  rw [radius_eq] at hr
  have hb := mul_le_mul_of_nonneg_left (rad_bound a) (norm_nonneg (a:ℂ))
  nlinarith

theorem bound_contradiction (H : (type_of% @OMA.S_arxiv_2209_11874.main)) : False := by
  classical
  obtain ⟨G,hG,hseries,hbound⟩ := H 2 (by decide) (by
    intro p hp hd
    have h := Nat.le_of_dvd (by decide : 0<2) hd
    have hz := Nat.pow_le_pow_left hp.two_le 3
    omega)
  obtain ⟨C,hC,hbound⟩ := hbound 1 (by norm_num)
  have natural (n:ℕ) (hn:16≤n) : ‖pellSeries 2 (n:ℂ)‖ ≤ C*(n:ℝ)^4 := by
    have hn' : (16:ℝ)≤n := by exact_mod_cast hn
    have hd : (n:ℂ)-2/3 = (((n:ℝ)-2/3:ℝ):ℂ) := by push_cast; rfl
    have ht := hbound (n:ℂ) (by simp; linarith) (by rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith)
    rw [hseries (n:ℂ) (by simp; linarith),mul_div_cancel_left₀ _ (by rw [hd]; exact_mod_cast (by linarith : (n:ℝ)-2/3≠0))] at ht
    have hnorm : ‖(n:ℂ)‖=(n:ℝ) := by simp
    rw [hnorm] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [← Real.rpow_natCast (n:ℝ) 4]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  let B := coeffBound*(∑' a:Eisenstein,(height a^4)⁻¹)
  have hB : 0≤ B := by dsimp [B,coeffBound]; positivity
  have hs : PolyBound (fun n => ∑ a∈small,term n a) := by
    refine ⟨C+B,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 16] with n hn
    have h1 := (series_small n hn).trans (add_le_add (natural n hn) (le_refl B))
    have h2 : 1≤(n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast (show 1≤n by omega))
    nlinarith [mul_le_mul_of_nonneg_left h2 hB]
  let z : ℂ := ∑ a∈points,coeff a
  let S := small.filter (fun a => base a≠3)
  have he (n:ℕ) : (∑ a∈small,term n a) = z*(3:ℂ)^n + ∑ a∈S,coeff a*(base a:ℂ)^n := by
    have hf : small.filter (fun a => base a=3) = points := by
      ext a; simp only [Finset.mem_filter,radius_shell]; exact ⟨And.right,fun ha => ⟨points_subset ha,ha⟩⟩
    rw [← Finset.sum_filter_add_sum_filter_not small (fun a => base a=3), hf]
    congr 1
    rw [show z = ∑ a∈points,coeff a by rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a ha; rw [term,(radius_shell a).mpr ha]; norm_num
  have hz := finite_vanish S base coeff z (fun a ha => (Finset.mem_filter.mp ha).2) (by simpa only [← he] using hs)
  have hpos : 0 < z.re := by
    change 0 < (∑ a∈points,coeff a).re
    rw [Complex.re_sum]
    exact Finset.sum_pos (fun a ha => coeff_positive a ha) (by simp [points])
  simp [hz] at hpos

end X1Pell

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_11874.main) := by
  exact X1Pell.bound_contradiction
