import OMAStatements.S_mo_429742

namespace D8GroupDegree
open OMA.S_mo_429742
variable {X : Type} [CommGroup X]
lemma normal {f : X → X} {n : ℕ} (h : IsRep f n) : ∀ x, f x = f 1 * x^n := by
  obtain ⟨a,ha⟩ := h
  intro x
  rw [ha x, ha 1]
  simp only [List.prod_ofFn, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ac_rfl
lemma represent (a : X) (m : ℕ) : IsRep (fun x => a*x^m) m := by
  classical
  refine ⟨fun i => if i=0 then a else 1,?_⟩
  intro x
  simp [List.prod_ofFn]
lemma transfer {f : X → X} {n m : ℕ} (hf : IsRep f n)
    (hp : ∀ x : X, x^n=x^m) : IsRep f m := by
  obtain ⟨a,ha⟩ := represent (f 1) m
  refine ⟨a,?_⟩
  intro x
  rw [normal hf x, hp x]
  exact ha x
lemma upper [Finite X] (f : X → X) (hf : IsPoly f) : deg f ≤ Monoid.exponent X := by
  obtain ⟨n,hn,hrep⟩ := hf
  have hepos : 0 < Monoid.exponent X := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  by_cases hz : n % Monoid.exponent X=0
  · have hp : ∀ x : X, x^n=x^(Monoid.exponent X) := by
      intro x
      rw [Monoid.pow_eq_mod_exponent, hz, pow_zero, Monoid.pow_exponent_eq_one]
    exact Nat.sInf_le ⟨hepos, transfer hrep hp⟩
  · have hmpos : 1 ≤ n % Monoid.exponent X := by omega
    have hmle : n % Monoid.exponent X ≤ Monoid.exponent X := (Nat.mod_lt _ hepos).le
    have hm : deg f ≤ n % Monoid.exponent X :=
      Nat.sInf_le ⟨hmpos, transfer hrep (fun x => Monoid.pow_eq_mod_exponent x)⟩
    exact hm.trans hmle
lemma constant_degree [Finite X] : deg (fun _ : X => (1 : X)) = Monoid.exponent X := by
  have hepos : 0 < Monoid.exponent X := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have heRep : IsRep (fun _ : X => (1 : X)) (Monoid.exponent X) := by
    simpa only [one_mul, Monoid.pow_exponent_eq_one] using represent (1 : X) (Monoid.exponent X)
  apply Nat.le_antisymm
  · exact upper _ ⟨Monoid.exponent X,hepos,heRep⟩
  · change Monoid.exponent X ≤ sInf {n | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n}
    have hs : ({n : ℕ | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n} : Set ℕ).Nonempty :=
      ⟨Monoid.exponent X,hepos,heRep⟩
    apply le_csInf hs
    intro n hn
    have hp : ∀ x : X, x^n=1 := by
      intro x
      simpa using (normal hn.2 x).symm
    exact Nat.le_of_dvd hn.1 (Monoid.exponent_dvd_of_forall_pow_eq_one hp)
lemma whole : ∀ (X : Type) [CommGroup X] [Finite X],
    (∀ f : X → X, IsPoly f → deg f ≤ Monoid.exponent X) ∧
      deg (fun _ : X => (1 : X)) = Monoid.exponent X := by
  intro X _ _
  exact ⟨upper,constant_degree⟩
end D8GroupDegree

theorem OMA.solution : type_of% @OMA.S_mo_429742.main := D8GroupDegree.whole
