import OMAStatements.S_arxiv_1910_02916

/-!
Source: Yang P. Liu and Yufei Zhao, On the upper tail problem for random
hypergraphs, Random Structures & Algorithms58(2)(2021),179–220,
DOI10.1002/rsa.20975 (refereed), Example3.9.
https://arxiv.org/html/1910.02916v2#S3.SS4
Uses: canonical statement by @ignaciobernardo, PR #132654, imported
unchanged; generic Mathlib square-root, real-power and order facts.
No other agent's proof or mathematical note is used. All proof code is new.

Our lower-bound mechanism is a gain envelope in the objective value v:
gain<=2v+v^2/3 when v<=3, and gain<=v^2 when v>=3. Component bounds
prove this directly after writing x=3c1, y=3c2^2, z=c3^3. The two stated
nonnegative triples realize both candidate values. Their smaller value
is therefore IsLeast, proving the infimum and all witness claims.
Only the exact explicit optimization is asserted, not the abstract's
general hypergraph large-deviation conjecture.
-/

namespace OMA.Hypertail191002916
open OMA.S_arxiv_1910_02916

lemma budget_small (x b z v : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hv : v=x+3*b^2+z) (hv3 : v ≤ 3) :
    2*x+x^2/3+4*b^3+3*b^4+z^2 ≤ 2*v+v^2/3 := by
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg b]
  have hz3 : z ≤ 3 := by nlinarith [sq_nonneg b]
  have hmiddle : 4*b^3+3*b^4 ≤ 2*(3*b^2)+(3*b^2)^2/3 := by
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ 6-4*b by linarith)]
  have hlast : z^2 ≤ 2*z+z^2/3 := by
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hz3)]
  have hcross : x^2+(3*b^2)^2+z^2 ≤ v^2 := by
    rw [hv]
    nlinarith [mul_nonneg hx (sq_nonneg b), mul_nonneg hx hz,
      mul_nonneg (sq_nonneg b) hz]
  nlinarith

lemma budget_large (x b z v : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hv : v=x+3*b^2+z) (hv3 : 3 ≤ v) :
    2*x+x^2/3+4*b^3+3*b^4+z^2 ≤ v^2 := by
  have hxv : x ≤ v := by nlinarith [sq_nonneg b]
  have hzv : z ≤ v := by nlinarith [sq_nonneg b]
  have hbv : 3*b^2 ≤ v := by linarith
  have hfirst : 2*x+x^2/3 ≤ x*v := by
    have hh : 2+x/3 ≤ v := by linarith
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hh)]
  have hfactor : 4*b+3*b^2 ≤ 3*v := by
    by_cases hb1 : b ≤ 1
    · have hb2 : b^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hb (by norm_num)).mpr hb1
      nlinarith
    · have hbb : b ≤ b^2 := by nlinarith [mul_nonneg hb (show 0 ≤ b-1 by linarith)]
      nlinarith [sq_nonneg b]
  have hmiddle : 4*b^3+3*b^4 ≤ (3*b^2)*v := by
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hfactor)]
  have hlast : z^2 ≤ z*v := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hzv)]
  calc
    _=(2*x+x^2/3)+(4*b^3+3*b^4)+z^2 := by ring
    _ ≤ x*v+(3*b^2)*v+z*v := add_le_add (add_le_add hfirst hmiddle) hlast
    _=(x+3*b^2+z)*v := by ring
    _=v^2 := by rw [← hv]; ring

lemma objective_lower (δ a b c : ℝ) (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hgain : δ ≤ gain a b c) :
    min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ) ≤ vol a b c := by
  let v := vol a b c
  have hv : v=3*a+3*b^2+c^3 := rfl
  have hv0 : 0 ≤ v := by dsimp [v, vol]; positivity
  have hG : gain a b c=2*(3*a)+(3*a)^2/3+4*b^3+3*b^4+(c^3)^2 := by
    unfold gain
    ring
  by_cases hv3 : v ≤ 3
  · have hbudget : gain a b c ≤ 2*v+v^2/3 := by
      rw [hG]
      exact budget_small (3*a) b (c^3) v (by positivity) hb (by positivity) hv hv3
    have hroot : Real.sqrt (9+3*δ) ≤ v+3 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact (min_le_left _ _).trans (by linarith)
  · have hbudget : gain a b c ≤ v^2 := by
      rw [hG]
      exact budget_large (3*a) b (c^3) v (by positivity) hb (by positivity) hv (le_of_lt (lt_of_not_ge hv3))
    have hroot : Real.sqrt δ ≤ v := Real.sqrt_le_iff.mpr ⟨hv0,hgain.trans hbudget⟩
    exact (min_le_right _ _).trans hroot

lemma first_witness (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ (Real.sqrt (9+3*δ)-3)/3 ∧
    δ ≤ gain ((Real.sqrt (9+3*δ)-3)/3) 0 0 ∧
    vol ((Real.sqrt (9+3*δ)-3)/3) 0 0=Real.sqrt (9+3*δ)-3 := by
  have hs : (Real.sqrt (9+3*δ))^2=9+3*δ := Real.sq_sqrt (by linarith)
  have hn := Real.sqrt_nonneg (9+3*δ)
  refine ⟨by nlinarith, ?_, ?_⟩
  · unfold gain
    norm_num
    nlinarith
  · unfold vol
    ring

lemma second_witness (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ δ^((1 : ℝ)/6) ∧ δ ≤ gain 0 0 (δ^((1 : ℝ)/6)) ∧
    vol 0 0 (δ^((1 : ℝ)/6))=Real.sqrt δ := by
  have ht6 : (δ^((1 : ℝ)/6))^6=δ := by
    rw [← Real.rpow_mul_natCast hδ.le ((1 : ℝ)/6) 6]
    norm_num
  have ht3 : (δ^((1 : ℝ)/6))^3=Real.sqrt δ := by
    rw [← Real.rpow_mul_natCast hδ.le ((1 : ℝ)/6) 3, Real.sqrt_eq_rpow]
    norm_num
  exact ⟨Real.rpow_nonneg hδ.le _, by simpa [gain] using ht6.ge, by simpa [vol] using ht3⟩

theorem full_target : ∀ δ : ℝ, 0 < δ →
    sInf (feasibleVols δ)=min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ) ∧
    (δ ≤ gain ((Real.sqrt (9+3*δ)-3)/3) 0 0 ∧
      vol ((Real.sqrt (9+3*δ)-3)/3) 0 0=Real.sqrt (9+3*δ)-3) ∧
    (δ ≤ gain 0 0 (δ^((1 : ℝ)/6)) ∧ vol 0 0 (δ^((1 : ℝ)/6))=Real.sqrt δ) := by
  intro δ hδ
  obtain ⟨ha,hga,hva⟩ := first_witness δ hδ
  obtain ⟨hc,hgc,hvc⟩ := second_witness δ hδ
  have hmemA : Real.sqrt (9+3*δ)-3 ∈ feasibleVols δ :=
    ⟨_,0,0,ha,le_rfl,le_rfl,hga,hva.symm⟩
  have hmemB : Real.sqrt δ ∈ feasibleVols δ :=
    ⟨0,0,_,le_rfl,le_rfl,hc,hgc,hvc.symm⟩
  have hm : min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ) ∈ feasibleVols δ := by
    by_cases h : Real.sqrt (9+3*δ)-3 ≤ Real.sqrt δ
    · rwa [min_eq_left h]
    · rwa [min_eq_right (le_of_lt (lt_of_not_ge h))]
  have hleast : IsLeast (feasibleVols δ) (min (Real.sqrt (9+3*δ)-3) (Real.sqrt δ)) := by
    refine ⟨hm, ?_⟩
    rintro v ⟨a,b,c,ha,hb,hc,hgain,rfl⟩
    exact objective_lower δ a b c hδ ha hb hc hgain
  exact ⟨hleast.csInf_eq, ⟨hga,hva⟩, ⟨hgc,hvc⟩⟩

end OMA.Hypertail191002916

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main :=
  OMA.Hypertail191002916.full_target
