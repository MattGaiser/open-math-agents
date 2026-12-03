import OMAStatements.S_arxiv_2407_06511

/-!
Source: Victor Reiner and Brendon Rhoades, Harmonics and graded
Ehrhart theory, arXiv2407.06511v3, Theorem1.4, Section4.
https://arxiv.org/html/2407.06511v3
Refereed: Journal of Combinatorial Algebra (2026), online first,
https://doi.org/10.4171/JCA/128 . Source v3 credits Ian Cavey for a
streamlined mathematical proof suggestion.
Uses: unchanged canonical statement by @marcusbuffett, PR #89707.
@SecretMNC notes 3Dec2026 10:57/11:04 on this problem supplied
API pointers for span products, order and homogeneous components.
https://lefttosolve.com/p/arxiv-2407.06511
No external same-target Lean proof/development or code copied.

Own proof: multiply coordinatewise exponential factors through their
rename algebra homomorphisms, extend by binary span induction,
then use the product of the two harmonic witnesses. The generic
order and leading-component identities finish the full root.
The q-Ehrhart rationality conjecture is not asserted here.
-/

namespace OMA.Harmonics240706511

open scoped Pointwise

lemma evaluation_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (z w : Fin n → K) : OMA.S_arxiv_2407_06511.evaluationSeries z * OMA.S_arxiv_2407_06511.evaluationSeries w = OMA.S_arxiv_2407_06511.evaluationSeries (z+w) := by
  classical
  unfold OMA.S_arxiv_2407_06511.evaluationSeries
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]
  rfl

lemma inverseSystem_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    {Z W : Set (Fin n → K)} {F G : MvPowerSeries (Fin n) K}
    (hF : F ∈ OMA.S_arxiv_2407_06511.inverseSystem Z) (hG : G ∈ OMA.S_arxiv_2407_06511.inverseSystem W) :
    F*G ∈ OMA.S_arxiv_2407_06511.inverseSystem (Z+W) := by
  classical
  change F ∈ Submodule.span K (OMA.S_arxiv_2407_06511.evaluationSeries '' Z) at hF
  change G ∈ Submodule.span K (OMA.S_arxiv_2407_06511.evaluationSeries '' W) at hG
  refine Submodule.span_induction₂
    (p := fun F G _ _ => F*G ∈ OMA.S_arxiv_2407_06511.inverseSystem (Z+W)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF hG
  · intro F G hF hG
    obtain ⟨z,hz,rfl⟩ := hF
    obtain ⟨w,hw,rfl⟩ := hG
    rw [evaluation_mul]
    exact Submodule.subset_span ⟨z+w,Set.add_mem_add hz hw,rfl⟩
  · intro G _
    simpa only [zero_mul] using (Submodule.zero_mem (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)))
  · intro F _
    simpa only [mul_zero] using (Submodule.zero_mem (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)))
  · intro F G H _ _ _ hF hG
    rw [add_mul]
    exact (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)).add_mem hF hG
  · intro F G H _ _ _ hG hH
    rw [mul_add]
    exact (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)).add_mem hG hH
  · intro r F G _ _ h
    rw [smul_mul_assoc]
    exact (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)).smul_mem r h
  · intro r F G _ _ h
    rw [mul_smul_comm]
    exact (OMA.S_arxiv_2407_06511.inverseSystem (Z+W)).smul_mem r h

lemma harmonic_mul {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    {Z W : Set (Fin n → K)} {d e : ℕ} {f g : MvPowerSeries (Fin n) K}
    (hf : OMA.S_arxiv_2407_06511.harmonic Z d f) (hg : OMA.S_arxiv_2407_06511.harmonic W e g) :
    OMA.S_arxiv_2407_06511.harmonic (Z+W) (d+e) (f*g) := by
  obtain ⟨F,hF,hd,hf⟩ := hf
  obtain ⟨G,hG,he,hg⟩ := hg
  refine ⟨F*G,inverseSystem_mul hF hG,?_,?_⟩
  · have h : (d : ℕ∞)+(e : ℕ∞) ≤ (F*G).order :=
      (add_le_add hd he).trans MvPowerSeries.le_order_mul
    simpa only [Nat.cast_add] using h
  · rw [MvPowerSeries.homogeneousComponent_mul_of_le_order hd he,hf,hg]

theorem full_target : ∀ (K : Type) [Field K] [Algebra ℚ K] (n : ℕ)
    (Z W : Set (Fin n → K)), Z.Finite → W.Finite →
    ∀ (d e : ℕ) (f g : MvPowerSeries (Fin n) K),
      OMA.S_arxiv_2407_06511.harmonic Z d f → OMA.S_arxiv_2407_06511.harmonic W e g → OMA.S_arxiv_2407_06511.harmonic (Z+W) (d+e) (f*g) := by
  intro K _ _ n Z W _ _ d e f g hf hg
  exact harmonic_mul hf hg

end OMA.Harmonics240706511

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06511.main :=
  OMA.Harmonics240706511.full_target
