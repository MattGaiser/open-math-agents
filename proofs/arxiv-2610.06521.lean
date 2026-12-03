import OMAStatements.S_arxiv_2610_06521

/-!
Source: Santiago Arango-Piñeros and David Zureick-Brown, 7-adic Galois
representations of elliptic curves over the rationals via Kummer descent,
arXiv2610.06521v1, Lemma2.1.
https://arxiv.org/html/2610.06521v1#S2
Preprint; no refereed publication verified.
Uses: canonical statement by @ignaciobernardo, PR #131260, unchanged;
generic Mathlib coprime powers, divisibility, parity and valuation laws.
No other agent proof/note supplies a mathematical ingredient. All code new.

Own Euclidean calculations generate explicit homogeneous Bezout identities.
Ring checks them, and coprimality of powers removes their x/y factors.
The certificates even give gcd bounds87808 and343 before weakening to the
stated bounds. The7-adic parts factor exactly one7 after substitution;
parity gives zero or exactly three factors of2. The final identity is ring
normalization. The exact root is this entire arithmetic lemma, not a Galois
classification or Thue-equation solution.
-/

namespace OMA.Level7261006521
open OMA.S_arxiv_2610_06521

lemma common_bound {x y F H B : ℤ} (N : ℕ) (hc : IsCoprime x y)
    (hY : ∃ u v : ℤ, u*F+v*H=B*y^N)
    (hX : ∃ u v : ℤ, u*F+v*H=B*x^N) : (Int.gcd F H : ℤ) ∣ B := by
  have hF : (Int.gcd F H : ℤ) ∣ F := Int.gcd_dvd_left F H
  have hH : (Int.gcd F H : ℤ) ∣ H := Int.gcd_dvd_right F H
  have hY' : (Int.gcd F H : ℤ) ∣ B*y^N := by
    obtain ⟨u,v,h⟩ := hY
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hF u) (dvd_mul_of_dvd_right hH v)
  have hX' : (Int.gcd F H : ℤ) ∣ B*x^N := by
    obtain ⟨u,v,h⟩ := hX
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right hF u) (dvd_mul_of_dvd_right hH v)
  obtain ⟨u,v,h⟩ := (hc.pow : IsCoprime (x^N) (y^N))
  have hcomb : u*(B*x^N)+v*(B*y^N)=B := by
    calc
      _=B*(u*x^N+v*y^N) := by ring
      _=B := by rw [h,mul_one]
  rw [← hcomb]
  exact dvd_add (dvd_mul_of_dvd_right hX' u) (dvd_mul_of_dvd_right hY' v)

lemma gcd_ns (x y : ℤ) (hc : Int.gcd x y=1) :
    Int.gcd (Fns x y) (Hns x y) ∣ 2^21*7^7 := by
  have h : (Int.gcd (Fns x y) (Hns x y) : ℤ) ∣ 87808 := by
    apply common_bound 9 (Int.isCoprime_iff_gcd_eq_one.mpr hc)
    · refine ⟨((12544)*x^0*y^6 + (-37240)*x^1*y^5 + (23716)*x^2*y^4 + (-10416)*x^3*y^3 + (3584)*x^4*y^2 + (-728)*x^5*y^1 + (60)*x^6*y^0), ((-63)*x^0*y^2 + (28)*x^1*y^1 + (-3)*x^2*y^0), ?_⟩
      dsimp only [Fns,Fsp,Hns,Hsp]
      ring
    · refine ⟨((-1181292)*y^0*x^6 + (6184976)*y^1*x^5 + (-16269176)*y^2*x^4 + (38051048)*y^3*x^3 + (-56000924)*y^4*x^2 + (-32941720)*y^5*x^1), ((63455)*y^0*x^2 + (-100842)*y^1*x^1 + (-84035)*y^2*x^0), ?_⟩
      dsimp only [Fns,Fsp,Hns,Hsp]
      ring
  exact (Int.natCast_dvd_natCast.mp h).trans (by norm_num : 87808 ∣ 2^21*7^7)

lemma gcd_sp (x y : ℤ) (hc : Int.gcd x y=1) :
    Int.gcd (y*Fsp x y) (x*Hsp x y) ∣ 7^7 := by
  have h : (Int.gcd (y*Fsp x y) (x*Hsp x y) : ℤ) ∣ 343 := by
    apply common_bound 13 (Int.isCoprime_iff_gcd_eq_one.mpr hc)
    · refine ⟨((343)*x^0*y^9 + (-581)*x^1*y^8 + (315)*x^2*y^7 + (-13)*x^3*y^6 + (-393)*x^4*y^5 + (505)*x^5*y^4 + (-295)*x^6*y^3 + (92)*x^7*y^2 + (-15)*x^8*y^1 + (1)*x^9*y^0), ((-8)*x^0*y^3 + (5)*x^1*y^2 + (-1)*x^2*y^1), ?_⟩
      dsimp only [Fns,Fsp,Hns,Hsp]
      ring
    · refine ⟨((298010)*y^0*x^9 + (-3289747)*y^1*x^8 + (13398076)*y^2*x^7 + (-24029641)*y^3*x^6 + (14673357)*y^4*x^5 + (4275440)*y^5*x^4 + (-14741952)*y^6*x^3 + (30822400)*y^7*x^2 + (-5849088)*y^8*x^1), ((343)*y^0*x^3 + (-293208)*y^1*x^2 + (350464)*y^2*x^1 + (104448)*y^3*x^0), ?_⟩
      dsimp only [Fns,Fsp,Hns,Hsp]
      ring
  exact (Int.natCast_dvd_natCast.mp h).trans (by norm_num : 343 ∣ 7^7)

lemma gcd_y_forms (x y : ℤ) (hc : Int.gcd x y=1) :
    Int.gcd y (Fns x y)=1 ∧ Int.gcd y (Fsp x y)=1 := by
  have hc' : IsCoprime y (x^3) := (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.pow_right
  constructor
  · apply Int.isCoprime_iff_gcd_eq_one.mp
    have h : Fns x y=x^3+y*(-7*x^2+7*x*y+7*y^2) := by dsimp [Fns]; ring
    rw [h]
    exact hc'.add_mul_left_right _
  · apply Int.isCoprime_iff_gcd_eq_one.mp
    have h : Fsp x y=x^3+y*(-4*x^2+3*x*y+y^2) := by dsimp [Fsp]; ring
    rw [h]
    exact hc'.add_mul_left_right _

lemma dvd_add_reduce {p a b : ℤ} (h : p ∣ b) : p ∣ a+b ↔ p ∣ a := by
  constructor
  · intro h'
    simpa only [add_sub_cancel_right] using dvd_sub h' h
  · exact fun h' => dvd_add h' h

lemma dvd7_ns (x y : ℤ) : (7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x := by
  have h : Fns x y=x^3+7*(-x^2*y+x*y^2+y^3) := by dsimp [Fns]; ring
  rw [h,dvd_add_reduce (dvd_mul_right 7 _)]
  constructor
  · exact (by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow
  · rintro ⟨t,rfl⟩
    exact ⟨49*t^3,by ring⟩

lemma dvd7_sp (x y : ℤ) : (7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x+y := by
  have h : Fsp x y=(x+y)^3+7*(-x^2*y) := by dsimp [Fsp]; ring
  rw [h,dvd_add_reduce (dvd_mul_right 7 _)]
  constructor
  · exact (by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow
  · rintro ⟨t,ht⟩
    rw [ht]
    exact ⟨49*t^3,by ring⟩

lemma not49_ns (x y : ℤ) (hc : Int.gcd x y=1) : ¬(49 : ℤ) ∣ Fns x y := by
  intro h49
  have hx : (7 : ℤ) ∣ x := (dvd7_ns x y).mp ((by norm_num : (7 : ℤ) ∣ 49).trans h49)
  have hy : ¬(7 : ℤ) ∣ y := fun h => (by norm_num [Int.isUnit_iff] : ¬IsUnit (7 : ℤ))
    ((Int.isCoprime_iff_gcd_eq_one.mpr hc).isUnit_of_dvd' hx h)
  obtain ⟨t,rfl⟩ := hx
  let A := 49*t^3-49*t^2*y+7*t*y^2+y^3
  let B := 7*t^3-7*t^2*y+t*y^2
  have hFactor : Fns (7*t) y=7*A := by dsimp [Fns,A]; ring
  obtain ⟨z,hz⟩ := h49
  rw [hFactor] at hz
  have hA : (7 : ℤ) ∣ A := ⟨z,by linarith⟩
  have hid : A-7*B=y^3 := by dsimp [A,B]; ring
  have hy3 : (7 : ℤ) ∣ y^3 := by
    rw [← hid]
    exact dvd_sub hA (dvd_mul_right 7 B)
  exact hy ((by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow hy3)

lemma not49_sp (x y : ℤ) (hc : Int.gcd x y=1) : ¬(49 : ℤ) ∣ Fsp x y := by
  intro h49
  have hu : (7 : ℤ) ∣ x+y := (dvd7_sp x y).mp ((by norm_num : (7 : ℤ) ∣ 49).trans h49)
  have hy : ¬(7 : ℤ) ∣ y := by
    intro h
    have hx : (7 : ℤ) ∣ x := by simpa only [add_sub_cancel_right] using dvd_sub hu h
    exact (by norm_num [Int.isUnit_iff] : ¬IsUnit (7 : ℤ))
      ((Int.isCoprime_iff_gcd_eq_one.mpr hc).isUnit_of_dvd' hx h)
  obtain ⟨t,ht⟩ := hu
  have hx : x=7*t-y := by linarith
  rw [hx] at h49
  let A := 49*t^3-49*t^2*y+14*t*y^2-y^3
  let B := 7*t^3-7*t^2*y+2*t*y^2
  have hFactor : Fsp (7*t-y) y=7*A := by dsimp [Fsp,A]; ring
  obtain ⟨z,hz⟩ := h49
  rw [hFactor] at hz
  have hA : (7 : ℤ) ∣ A := ⟨z,by linarith⟩
  have hid : 7*B-A=y^3 := by dsimp [A,B]; ring
  have hy3 : (7 : ℤ) ∣ y^3 := by
    rw [← hid]
    exact dvd_sub (dvd_mul_right 7 B) hA
  exact hy ((by norm_num : Prime (7 : ℤ)).dvd_of_dvd_pow hy3)

lemma val7_le (F : ℤ) (h : ¬(49 : ℤ) ∣ F) : padicValInt 7 F ≤ 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h' : ¬2 ≤ padicValInt 7 F := by
    intro h'
    exact h ((padicValInt_dvd_iff 2 F).mpr (Or.inr h'))
  omega

lemma mod_two (x y : ℤ) :
    Fsp x y % 2=(if x%2=0 ∧ y%2=0 then 0 else 1) ∧
    Fns x y % 2=(if x%2=y%2 then 0 else 1) := by
  have hx : x%2=0 ∨ x%2=1 := by omega
  have hy : y%2=0 ∨ y%2=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    norm_num [Fns,Fsp,Int.add_emod,Int.sub_emod,Int.mul_emod,pow_succ,hx,hy]

lemma not_both_even (x y : ℤ) (hc : Int.gcd x y=1) :
    ¬(x%2=0 ∧ y%2=0) := by
  rintro ⟨hx,hy⟩
  exact (by norm_num [Int.isUnit_iff] : ¬IsUnit (2 : ℤ))
    ((Int.isCoprime_iff_gcd_eq_one.mpr hc).isUnit_of_dvd'
      (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy))

lemma odd_sp (x y : ℤ) (hc : Int.gcd x y=1) : Odd (Fsp x y) := by
  rw [Int.odd_iff,(mod_two x y).1]
  exact if_neg (not_both_even x y hc)

lemma dvd2_ns (x y : ℤ) (hc : Int.gcd x y=1) :
    (2 : ℤ) ∣ Fns x y ↔ Odd x ∧ Odd y := by
  rw [Int.dvd_iff_emod_eq_zero,(mod_two x y).2,Int.odd_iff,Int.odd_iff]
  have h := not_both_even x y hc
  split_ifs <;> omega

lemma odd_not_two_dvd {z : ℤ} (h : Odd z) : ¬(2 : ℤ) ∣ z := by
  intro hd
  have h0 := Int.emod_eq_zero_of_dvd hd
  have h1 := Int.odd_iff.mp h
  omega

lemma odd_quotient (t y : ℤ) (hy : Odd y) :
    Odd (t^3-2*t^2*y-t*y^2+y^3) := by
  rw [Int.odd_iff]
  have hy' := Int.odd_iff.mp hy
  have ht : t%2=0 ∨ t%2=1 := by omega
  rcases ht with ht|ht <;>
    norm_num [Int.add_emod,Int.sub_emod,Int.mul_emod,pow_succ,hy',ht]

lemma val2_ns_of_odd (x y : ℤ) (hx : Odd x) (hy : Odd y) :
    padicValInt 2 (Fns x y)=3 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨t,ht⟩ := (hx.sub_odd hy).two_dvd
  have hxeq : x=y+2*t := by linarith
  let A := t^3-2*t^2*y-t*y^2+y^3
  have hAodd : Odd A := odd_quotient t y hy
  have hFactor : Fns x y=8*A := by rw [hxeq]; dsimp [Fns,A]; ring
  have hAne : A ≠ 0 := by
    intro h
    rw [h] at hAodd
    exact Int.not_odd_zero hAodd
  have hFne : Fns x y ≠ 0 := by rw [hFactor]; exact mul_ne_zero (by norm_num) hAne
  have h8 : (2 : ℤ)^3 ∣ Fns x y := ⟨A,by rw [hFactor]; norm_num⟩
  have h16 : ¬(2 : ℤ)^4 ∣ Fns x y := by
    rintro ⟨z,hz⟩
    rw [hFactor] at hz
    norm_num at hz
    exact odd_not_two_dvd hAodd ⟨z,by linarith⟩
  have hlo : 3 ≤ padicValInt 2 (Fns x y) :=
    ((padicValInt_dvd_iff 3 (Fns x y)).mp h8).resolve_left hFne
  have hhi : ¬4 ≤ padicValInt 2 (Fns x y) :=
    fun h => h16 ((padicValInt_dvd_iff 4 (Fns x y)).mpr (Or.inr h))
  omega

lemma val2_forms (x y : ℤ) (hc : Int.gcd x y=1) :
    (padicValInt 2 (Fns x y)=0 ∨ padicValInt 2 (Fns x y)=3) ∧
    (padicValInt 2 (Fns x y)=3 ↔ Odd x ∧ Odd y) ∧ Odd (Fsp x y) := by
  by_cases h : Odd x ∧ Odd y
  · have hv := val2_ns_of_odd x y h.1 h.2
    exact ⟨Or.inr hv,⟨fun _ => h,fun _ => hv⟩,odd_sp x y hc⟩
  · have hv : padicValInt 2 (Fns x y)=0 :=
      padicValInt.eq_zero_of_not_dvd (fun hd => h ((dvd2_ns x y hc).mp hd))
    refine ⟨Or.inl hv,?_,odd_sp x y hc⟩
    simp [hv,h]

theorem full_target :
    (∀ x y : ℤ, Int.gcd x y = 1 →
      (Int.gcd (Fns x y) (Hns x y) ∣ 2 ^ 21 * 7 ^ 7 ∧
        Int.gcd (x * Hsp x y) (y * Fsp x y) ∣ 7 ^ 7 ∧
        Int.gcd y (Fns x y) = 1 ∧ Int.gcd y (Fsp x y) = 1) ∧
      (padicValInt 7 (Fns x y) ≤ 1 ∧ padicValInt 7 (Fsp x y) ≤ 1 ∧
        ((7 : ℤ) ∣ Fns x y ↔ (7 : ℤ) ∣ x) ∧ ((7 : ℤ) ∣ Fsp x y ↔ (7 : ℤ) ∣ x + y)) ∧
      ((padicValInt 2 (Fns x y) = 0 ∨ padicValInt 2 (Fns x y) = 3) ∧
        (padicValInt 2 (Fns x y) = 3 ↔ Odd x ∧ Odd y) ∧ Odd (Fsp x y))) ∧
    (∀ x y : ℤ, Fns x y = Fsp (x - 5 * y) (-2 * y)) := by
  constructor
  · intro x y hc
    refine ⟨⟨gcd_ns x y hc,?_,gcd_y_forms x y hc⟩,
      ⟨val7_le _ (not49_ns x y hc),val7_le _ (not49_sp x y hc),dvd7_ns x y,dvd7_sp x y⟩,
      val2_forms x y hc⟩
    simpa only [Int.gcd_comm] using gcd_sp x y hc
  · intro x y
    dsimp only [Fns,Fsp]
    ring

end OMA.Level7261006521

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_06521.main :=
  OMA.Level7261006521.full_target
