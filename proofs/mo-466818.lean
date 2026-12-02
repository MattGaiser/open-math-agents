import OMAStatements.S_mo_466818
namespace D8TriangleAb
open OMA.S_mo_466818
lemma images_trivial {A : Type*} [CommMonoid A] (x y : A)
    (hx2 : x^2=1) (hy3 : y^3=1) (hxy7 : (x*y)^7=1) : x=1 ∧ y=1 := by
  have hx6 : x^6=1 := by
    calc x^6=(x^2)^3 := by rw [← pow_mul]
         _=1 := by rw [hx2,one_pow]
  have hy6 : y^6=1 := by
    calc y^6=(y^3)^2 := by rw [← pow_mul]
         _=1 := by rw [hy3,one_pow]
  have hxy6 : (x*y)^6=1 := by rw [mul_pow,hx6,hy6,one_mul]
  have hxy : x*y=1 := by
    rw [show (7 : ℕ)=6+1 from rfl,pow_succ,hxy6,one_mul] at hxy7
    exact hxy7
  have hx3 : x^3=1 := by
    have h := congrArg (fun z : A => z^3) hxy
    simpa only [mul_pow,hy3,mul_one,one_pow] using h
  have hx : x=1 := by
    rw [show (3 : ℕ)=2+1 from rfl,pow_succ,hx2,one_mul] at hx3
    exact hx3
  exact ⟨hx,by simpa only [hx,one_mul] using hxy⟩
lemma whole : ∀ (A : Type) [CommGroup A] (f : Triangle237 →* A),f=1 := by
  intro A _ f
  let x := f (PresentedGroup.of (rels := rels) (0 : Fin 2))
  let y := f (PresentedGroup.of (rels := rels) (1 : Fin 2))
  have hx2 : x^2=1 := by
    have h := congrArg f (PresentedGroup.one_of_mem
      (show FreeGroup.of (0 : Fin 2)^2 ∈ rels by simp [rels]))
    simpa only [x,y,PresentedGroup.of,map_pow,map_one] using h
  have hy3 : y^3=1 := by
    have h := congrArg f (PresentedGroup.one_of_mem
      (show FreeGroup.of (1 : Fin 2)^3 ∈ rels by simp [rels]))
    simpa only [x,y,PresentedGroup.of,map_pow,map_one] using h
  have hxy7 : (x*y)^7=1 := by
    have h := congrArg f (PresentedGroup.one_of_mem
      (show (FreeGroup.of (0 : Fin 2)*FreeGroup.of (1 : Fin 2))^7 ∈ rels by simp [rels]))
    simpa only [x,y,PresentedGroup.of,map_pow,map_mul,map_one] using h
  obtain ⟨hx,hy⟩ := images_trivial x y hx2 hy3 hxy7
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
end D8TriangleAb

theorem OMA.solution : type_of% @OMA.S_mo_466818.main := D8TriangleAb.whole
