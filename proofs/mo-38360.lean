import OMAStatements.S_mo_38360

namespace D8KroneckerMass
open Matrix OMA.S_mo_38360

lemma tensor_mul (d : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tensorPower d A*tensorPower d B=tensorPower d (A*B) := by
  ext x y
  simp only [tensorPower,Matrix.mul_apply]
  simp_rw [←Finset.prod_mul_distrib]
  simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 2))
    (fun (i : Fin d) (j : Fin 2) => A (x i) j*B j (y i)))

lemma tensor_one (d : ℕ) : tensorPower d (1 : Matrix (Fin 2) (Fin 2) ℚ)=1 := by
  classical
  ext x y
  simp only [tensorPower,Matrix.one_apply]
  by_cases h : x=y
  · subst x
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, x i≠y i := not_forall.mp (fun he => h (funext he))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma base_right (k : Fin 3) : base k*inverse k=1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [base,inverse,Matrix.mul_apply,Fin.sum_univ_two]

lemma base_left (k : Fin 3) : inverse k*base k=1 := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [base,inverse,Matrix.mul_apply,Fin.sum_univ_two]

lemma tensor_right (d : ℕ) (k : Fin 3) :
    tensorPower d (base k)*tensorPower d (inverse k)=1 := by
  rw [tensor_mul,base_right,tensor_one]

lemma tensor_left (d : ℕ) (k : Fin 3) :
    tensorPower d (inverse k)*tensorPower d (base k)=1 := by
  rw [tensor_mul,base_left,tensor_one]

lemma counts_injective (d : ℕ) : Function.Injective (rationalCounts (d := d)) := by
  intro v w h
  funext i
  have hi := congrFun h i
  change (v i : ℚ)=(w i : ℚ) at hi
  exact_mod_cast hi

lemma fiber_sum {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (f : ι → κ) (hf : Function.Injective f)
    (w : ι → ℚ) (z : κ) :
    (∑ v ∈ s,if f v=z then w v else 0)=
      if h : ∃ v ∈ s,f v=z then w h.choose else 0 := by
  classical
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem h.choose h.choose_spec.1]
    · simp [h.choose_spec.2]
    · intro b hb hne
      have hbz : f b≠z := fun hbz => hne (hf (hbz.trans h.choose_spec.2.symm))
      simp [hbz]
  · apply Finset.sum_eq_zero
    intro v hv
    have hvz : f v≠z := fun hvz => h ⟨v,hv,hvz⟩
    simp [hvz]

lemma inverse_condition (d : ℕ) (k : Fin 3) (v : Word d → ℕ) (y : Word d → ℚ) :
    tensorPower d (base k)*ᵥ rationalCounts v=y ↔
      rationalCounts v=tensorPower d (inverse k)*ᵥ y := by
  constructor
  · intro h
    rw [←h,Matrix.mulVec_mulVec,tensor_left,Matrix.one_mulVec]
  · intro h
    rw [h,Matrix.mulVec_mulVec,tensor_right,Matrix.one_mulVec]

lemma original_mass_fiber (d n : ℕ) (z : Word d → ℚ) :
    (∑ v ∈ histograms d n,if rationalCounts (d := d) v=z then weight (d := d) n v else 0)=
      originalMass d n z := by
  classical
  unfold originalMass
  exact @fiber_sum (Word d → ℕ) (Word d → ℚ) inferInstance inferInstance (histograms d n)
    (@rationalCounts d) (counts_injective d) (@weight d n) z

lemma whole (d n : ℕ) (k : Fin 3) (y : Word d → ℚ) :
    transformedMass d n (base k) y =
      originalMass d n (tensorPower d (inverse k)*ᵥ y) := by
  classical
  calc
    transformedMass d n (base k) y =
        ∑ v ∈ histograms d n,
          if rationalCounts v=tensorPower d (inverse k)*ᵥ y then weight n v else 0 := by
      unfold transformedMass
      apply Finset.sum_congr rfl
      intro v hv
      simp only [inverse_condition d k v y]
    _ = originalMass d n (tensorPower d (inverse k)*ᵥ y) :=
      original_mass_fiber d n (tensorPower d (inverse k)*ᵥ y)

end D8KroneckerMass

theorem OMA.solution : type_of% @OMA.S_mo_38360.main := D8KroneckerMass.whole
