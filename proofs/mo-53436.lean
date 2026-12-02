import OMAStatements.S_mo_53436

/-!
Whole positive-density rearrangement criterion for Igor Rivin MO53436.
Credit: AndrewG179 for the registered statement and the fixed-rank hypothesis.
Our proof counts an injective family of diagonal sums below the half-cutoffs,
then applies the input ratio limits. It establishes constant-factor growth.
-/
open Filter
open scoped Topology
noncomputable section
namespace Rearrange53436
open OMA.S_mo_53436

lemma upper (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A : ℝ → ℕ) (L : ℝ) :
    sumCount a b σ A L ≤ A L := by
  classical
  unfold sumCount
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

lemma lower (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (A B : ℝ → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hbpos : ∀ i,0<b i)
    (hA : ∀ L i, a i<L ↔ i<A L) (hB : ∀ L i, b i<L ↔ i<B L) (L : ℝ) :
    (hits σ (min (A (L/2)) (B (L/2)))).card ≤ sumCount a b σ A L := by
  classical
  let n := min (A (L/2)) (B (L/2))
  let φ : ℕ → ℝ := fun i => a i+b (σ i)
  let T := (Finset.range (A L)).filter (fun i => φ i<L)
  have hdiag : StrictMono fun i => a i+b i := by
    intro i j hij
    exact add_lt_add (ha hij) (hb hij)
  have hs : hits σ n ⊆ T := by
    intro i hi
    obtain ⟨hin, hfix⟩ := Finset.mem_filter.mp hi
    have hn : i<n := Finset.mem_range.mp hin
    have hia : a i<L/2 := (hA _ _).mpr (hn.trans_le (min_le_left _ _))
    have hib : b i<L/2 := (hB _ _).mpr (hn.trans_le (min_le_right _ _))
    have hsum : φ i<L := by dsimp [φ];rw[hfix];linarith
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ((hA L i).mp ?_),hsum⟩
    have hbp := hbpos (σ i)
    dsimp [φ] at hsum
    linarith
  have hinj : Set.InjOn φ (hits σ n) := by
    intro i hi j hj heq
    have hfi := (Finset.mem_filter.mp hi).2
    have hfj := (Finset.mem_filter.mp hj).2
    apply hdiag.injective
    simpa only [φ,hfi,hfj] using heq
  change (hits σ n).card ≤ (T.image φ).card
  calc
    (hits σ n).card = ((hits σ n).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (T.image φ).card := Finset.card_le_card (Finset.image_subset_image hs)

lemma ratio_bounds (A : ℝ → ℕ) (α : ℝ)
    (h : Tendsto (fun L => (A L:ℝ)/L^α) atTop (𝓝 1)) :
    ∀ᶠ L : ℝ in atTop, L^α/2 ≤ (A L:ℝ) ∧ (A L:ℝ) ≤ 2*L^α := by
  have he := h.eventually (Ioo_mem_nhds (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<2))
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with L hL hp
  have hr : 0<L^α := Real.rpow_pos_of_pos hp α
  have hlo := (lt_div_iff₀ hr).mp hL.1
  have hhi := (div_lt_iff₀ hr).mp hL.2
  constructor <;> linarith

lemma growth (A B C : ℝ → ℕ) (α : ℝ) (d : ℕ) (hd : 0<d)
    (hA : Tendsto (fun L => (A L:ℝ)/L^α) atTop (𝓝 1))
    (hB : Tendsto (fun L => (B L:ℝ)/L^α) atTop (𝓝 1))
    (hupper : ∀ L,C L≤A L)
    (hlower : ∀ L,min (A (L/2)) (B (L/2)) ≤ d*C L) :
    ∃ c D : ℝ, 0<c ∧ 0<D ∧ ∀ᶠ L : ℝ in atTop,
      c*L^α ≤ (C L:ℝ) ∧ (C L:ℝ) ≤ D*L^α := by
  let c : ℝ := 1/(2*(d:ℝ)*(2:ℝ)^α)
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  have hpow : 0<(2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) α
  refine ⟨c,2,by dsimp[c];positivity,by norm_num,?_⟩
  have hhalf : Tendsto (fun L : ℝ => L/2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id
  filter_upwards [hhalf.eventually (ratio_bounds A α hA),
    hhalf.eventually (ratio_bounds B α hB), ratio_bounds A α hA,
    eventually_gt_atTop (0:ℝ)] with L hAh hBh hAL hL
  constructor
  · have hmin : (L/2)^α/2 ≤ (min (A (L/2)) (B (L/2)):ℕ) := by
      rw [Nat.cast_min]
      exact le_min hAh.1 hBh.1
    have hden : ((min (A (L/2)) (B (L/2)) : ℕ):ℝ) ≤ (d:ℝ)*(C L:ℝ) := by
      exact_mod_cast hlower L
    have heq : (L/2)^α/2 = (d:ℝ)*(c*L^α) := by
      rw [Real.div_rpow (le_of_lt hL) (by norm_num)]
      dsimp [c]
      field_simp
      <;> ring
    rw [heq] at hmin
    exact (mul_le_mul_iff_right₀ hdr).mp (hmin.trans hden)
  · have hu : (C L:ℝ) ≤ (A L:ℝ) := by exact_mod_cast hupper L
    exact hu.trans hAL.2

end Rearrange53436

theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α hα ha hb hapos hbpos hA hB hlimA hlimB hd
  obtain ⟨d,hd,hdensity⟩ := hd
  apply Rearrange53436.growth A B (OMA.S_mo_53436.sumCount a b σ A) α d hd hlimA hlimB
  · exact Rearrange53436.upper a b σ A
  · intro L
    exact (hdensity _).trans (Nat.mul_le_mul_left d
      (Rearrange53436.lower a b σ A B ha hb hbpos hA hB L))
