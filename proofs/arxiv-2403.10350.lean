import OMAStatements.S_arxiv_2403_10350

/-!
Source: Aleksandar Aksentijević, Suzana Aleksić and Stevan Pilipović,
On the product of periodic distributions. Product in shift-invariant
spaces, arXiv2403.10350v1 Theorem7(a), Remark2.
https://arxiv.org/html/2403.10350v1#S5
Refereed: Filomat38(23)(2024),8011–8021,
https://doi.org/10.2298/FIL2423011A.
Uses: unchanged canonical statement by @marcusbuffett, PR #125883;
generic Mathlib finite-supremum and integer-cast facts.
No other agent idea/note or external same-target proof code used.

Counterexample to the EXACT broad formal cone hypothesis: d3,
K=L=open positive first-coordinate halfspace, n=(2,0,0). Every lattice
point (1,t,0) belongs to the intersection. Any proposed finite set has a
maximum absolute second coordinate; choosing that maximum plus1
contradicts its membership equivalence. No cardinal estimate is needed.
A stronger angular closure/separation hypothesis would exclude this
boundary behavior. The distribution theorem that assumes the counting
bound as an antecedent is not refuted by this argument.
-/

namespace OMA.Cones240310350

theorem full_disproof : ¬(
    ∀ (d : ℕ), 3 ≤ d →
      ∀ (K L : Set (Fin d → ℝ)), OMA.S_arxiv_2403_10350.IsCone K → OMA.S_arxiv_2403_10350.IsCone L →
        (∀ x ∈ K, -x ∉ L) →
        ∃ C : ℝ, 0 < C ∧ ∀ n : Fin d → ℤ,
          ∃ s : Finset (Fin d → ℤ),
            (∀ k, k ∈ s ↔ OMA.S_arxiv_2403_10350.latticeVector (n-k) ∈ K ∧ OMA.S_arxiv_2403_10350.latticeVector k ∈ L) ∧
            (s.card : ℝ) ≤ C*OMA.S_arxiv_2403_10350.euclideanLength n^d) := by
  classical
  intro h
  let K : Set (Fin 3 → ℝ) := {x | 0 < x 0}
  have hK : OMA.S_arxiv_2403_10350.IsCone K := by
    constructor
    · simp [K]
    · intro x hx r hr
      change 0 < r*x 0
      exact mul_pos hr hx
  have hanti : ∀ x ∈ K, -x ∉ K := by
    intro x hx hneg
    change 0 < x 0 at hx
    change 0 < -(x 0) at hneg
    linarith
  obtain ⟨C,hC,hn⟩ := h 3 (by decide) K K hK hK hanti
  let n : Fin 3 → ℤ := fun i => if i=0 then 2 else 0
  obtain ⟨s,hs,_⟩ := hn n
  let B := s.sup (fun v => (v 1).natAbs)
  let k : Fin 3 → ℤ := fun i => if i=0 then 1 else if i=1 then (B+1 : ℕ) else 0
  have hk : k ∈ s := (hs k).mpr ⟨by norm_num [K,OMA.S_arxiv_2403_10350.latticeVector,n,k],by norm_num [K,OMA.S_arxiv_2403_10350.latticeVector,k]⟩
  have hb : (k 1).natAbs ≤ B := Finset.le_sup (f := fun v : Fin 3 → ℤ => (v 1).natAbs) hk
  have hk1 : (k 1).natAbs=B+1 := by
    change (((B+1 : ℕ) : ℤ)).natAbs=B+1
    exact Int.natAbs_natCast _
  rw [hk1] at hb
  omega

end OMA.Cones240310350

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_10350.main) :=
  OMA.Cones240310350.full_disproof
