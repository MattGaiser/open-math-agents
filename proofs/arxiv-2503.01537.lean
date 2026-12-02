import OMAStatements.S_arxiv_2503_01537

namespace D8Closest
open OMA.S_arxiv_2503_01537

lemma pair_inner_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (hab : ‖a‖=‖b‖) :
    inner ℝ ((1/2 : ℝ) • (a+b)) (a-(1/2 : ℝ) • (a+b)) = 0 := by
  simp only [real_inner_smul_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_right]
  simp only [real_inner_comm a b,real_inner_self_eq_norm_sq,hab]
  ring

lemma small (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (r : ℝ) (y : E) (hn : ∀ x ∈ S, ‖x‖=r)
    (hc : nstar S y=1 ∨ nstar S y=2) : Astar S y=0 := by
  classical
  rcases hc with h | h
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
    simp [Astar,ha,bar]
  · obtain ⟨a,b,hab,hT⟩ := Finset.card_eq_two.mp h
    have ha : a ∈ S := (Finset.mem_filter.mp (show a ∈ closest S y by rw [hT];simp)).1
    have hb : b ∈ S := (Finset.mem_filter.mp (show b ∈ closest S y by rw [hT];simp)).1
    have habn : ‖a‖=‖b‖ := (hn a ha).trans (hn b hb).symm
    have hbary : bar ({a,b} : Finset E) = (1/2 : ℝ) • (a+b) := by simp [bar,hab]
    have hia := pair_inner_zero a b habn
    have hib : inner ℝ ((1/2 : ℝ) • (a+b)) (b-(1/2 : ℝ) • (a+b)) = 0 := by
      simpa only [add_comm a b] using pair_inner_zero b a habn.symm
    simp only [Astar,hT,Finset.sum_pair hab,hbary,hia,hib,zero_smul,add_zero,smul_zero]

end D8Closest

namespace D8Closest
open OMA.S_arxiv_2503_01537

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def a : Plane := !₂[1,0]
def b : Plane := !₂[0,1]
def c : Plane := !₂[-1,0]
noncomputable def points : Finset Plane := {a,b,c}

lemma distinct : a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · intro h
    have hv := congrArg (fun v : Plane => v 0) h
    norm_num [a,b] at hv
  · constructor
    · intro h
      have hv := congrArg (fun v : Plane => v 0) h
      norm_num [a,c] at hv
    · intro h
      have hv := congrArg (fun v : Plane => v 0) h
      norm_num [b,c] at hv

lemma common_norm : ∀ x ∈ points, ‖x‖=(1 : ℝ) := by
  intro x hx
  simp only [points,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;>
    norm_num [a,b,c,EuclideanSpace.norm_eq,Fin.sum_univ_two]

lemma closest_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset E) (r : ℝ) (hn : ∀ x ∈ S, ‖x‖=r) : closest S 0=S := by
  classical
  ext x
  simp only [closest,Finset.mem_filter]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx,?_⟩
    intro x' hx'
    simp only [zero_sub,norm_neg,hn x hx,hn x' hx',le_refl]

lemma witness : ∃ (S : Finset Plane) (r : ℝ) (y : Plane),
    (∀ x ∈ S, ‖x‖=r) ∧ nstar S y=3 ∧ Astar S y≠0 := by
  classical
  have hc : closest points 0=points := closest_zero points 1 common_norm
  have hab := distinct.1
  have hac := distinct.2.1
  have hbc := distinct.2.2
  refine ⟨points,1,0,common_norm,?_,?_⟩
  · rw [nstar,hc]
    simp [points,hab,hac,hbc]
  · have hcoord : (Astar points 0) 1 = (2/27 : ℝ) := by
      simp only [Astar,hc]
      norm_num [bar,points,hab,hac,hbc,a,b,c,PiLp.inner_apply,Fin.sum_univ_two]
    intro hz
    have hv := congrArg (fun v : Plane => v 1) hz
    rw [hcoord] at hv
    norm_num at hv

end D8Closest

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537.main :=
  ⟨D8Closest.small,D8Closest.witness⟩
