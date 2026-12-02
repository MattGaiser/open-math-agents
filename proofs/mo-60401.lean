import OMAStatements.S_mo_60401

namespace D8LC
open OMA.S_mo_60401
lemma xr (p : Prop) : Xor p False = p := by simp [Xor]
lemma xc (p q : Prop) : Xor (Xor p q) q = p := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [Xor]
lemma xl (p q : Prop) : Xor p (Xor q p) = q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [Xor]
lemma xx (p q : Prop) : Xor p (Xor p q) = q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [Xor]
lemma xa (p q r : Prop) : Xor (Xor p q) r = Xor p (Xor q r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all [Xor]
lemma xlc (p q r : Prop) : Xor p (Xor q r) = Xor q (Xor p r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all [Xor]

set_option maxHeartbeats 2000000 in
lemma involutive {n : ℕ} (i : Fin n) (G : SimpleGraph (Fin n)) : lc i (lc i G) = G := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y; simp [lc]
  by_cases hxi : x=i
  · subst x; simp [lc, G.adj_comm, hxy, xr, xc, xl]
  by_cases hyi : y=i
  · subst y; simp [lc, G.adj_comm, hxy, xr, xc, xl]
  simp [lc, hxy, hxi, hyi, G.adj_comm, xr, xc, xl]
set_option maxHeartbeats 2000000 in
lemma commute {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (hij : ¬ G.Adj i j) :
    lc i (lc j G) = lc j (lc i G) := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y; simp [lc]
  by_cases hi : i=j
  · subst j; rfl
  by_cases hxi : x=i <;> by_cases hxj : x=j <;>
    by_cases hyi : y=i <;> by_cases hyj : y=j <;>
    simp_all [lc, G.adj_comm, ne_comm, xr, xc, xl, xx, xa, xlc, xor_comm, and_comm]
set_option maxHeartbeats 4000000 in
lemma braid {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (hij : G.Adj i j) :
    lc i (lc j (lc i G)) = lc j (lc i (lc j G)) := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y; simp [lc]
  have hi : i ≠ j := G.ne_of_adj hij
  by_cases hxi : x=i <;> by_cases hxj : x=j <;>
    by_cases hyi : y=i <;> by_cases hyj : y=j <;>
    simp_all [lc, G.adj_comm, ne_comm, xr, xc, xl, xx, xa, xlc, xor_comm, and_comm]
lemma pair_two {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (hij : ¬ G.Adj i j) :
    (lc i ∘ lc j)^[2] G = G := by
  change lc i (lc j (lc i (lc j G))) = G
  rw [commute i j G hij, involutive, involutive]
lemma pair_three {n : ℕ} (i j : Fin n) (G : SimpleGraph (Fin n)) (hij : G.Adj i j) :
    (lc i ∘ lc j)^[3] G = G := by
  change lc i (lc j (lc i (lc j (lc i (lc j G))))) = G
  rw [← braid i j G hij, involutive, involutive, involutive]
lemma whole : ∀ n : ℕ, ∀ i j : Fin n, ∃ m ∈ ({2,3,6} : Finset ℕ),
    ∀ G : SimpleGraph (Fin n), (lc i ∘ lc j)^[m] G = G := by
  intro n i j
  refine ⟨6, by decide, ?_⟩
  intro G
  by_cases h : G.Adj i j
  · have hh := pair_three i j G h
    rw [show 6 = 3+3 by rfl, Function.iterate_add_apply, hh, hh]
  · have hh := pair_two i j G h
    rw [show 6 = 2+(2+2) by rfl, Function.iterate_add_apply,
      Function.iterate_add_apply, hh, hh, hh]
end D8LC

theorem OMA.solution : type_of% @OMA.S_mo_60401.main := D8LC.whole
