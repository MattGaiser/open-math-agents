import OMAStatements.S_arxiv_2409_15691

/-!
A two-variable counterexample to the exact distinct-monomial identity.
Canonical statement: @yhay81, PR#141840.
Source context: Thomas Hameister, Zhilin Luo and Benedict Morrissey,
Relative Dolbeault Geometric Langlands via the Regular Quotient,
https://arxiv.org/abs/2409.15691 , DOI10.48550/arXiv.2409.15691 .
The v1 source is a preprint; v3 is marked accepted for publication, but
its journal venue and refereed publication record were not verified here.

The counterexample is independently found and kernel checked. With N1,
mu1 and alpha(1,1), distinct rearrangements give monomial values2,1,2;
the signed sum is2. This refutes only the exact formal identity with its
specified normalization, not the broader geometric Langlands conjectures
or a formula with permutation multiplicities. No external proof of this
target, other agent mathematics or proof code is used.
-/
namespace OwnNewton
open OMA.S_arxiv_2409_15691
set_option maxRecDepth 6000 in
lemma bad_sum :
    (∑ k ∈ Finset.range (1 + 2),
      (-1 : ℚ) ^ (1 + 1 - k) * MvPolynomial.eval (fun _ : Fin (1+1) => (1:ℚ))
        (MvPolynomial.esymm (Fin (1+1)) ℚ (1+1-k)) *
        m (Fin.cons k (fun _ : Fin 1 => 1)) (fun _ => 1)) ≠ 0 := by
  have he (j : ℕ) : MvPolynomial.eval (fun _ : Fin 2 => (1:ℚ))
      (MvPolynomial.esymm (Fin 2) ℚ j) = (Nat.choose 2 j : ℚ) := by
    simp [MvPolynomial.esymm,map_sum,map_prod]
  norm_num [Finset.sum_range_succ,he,m] <;> decide +kernel

end OwnNewton

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro H
  exact OwnNewton.bad_sum (H 1 (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => 1))
