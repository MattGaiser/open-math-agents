import OMAStatements.S_mo_450256

namespace D8Constructors
abbrev State (m : ℕ) := Fin m → ℕ

def push {m : ℕ} (a : Fin m → ℕ) (v : Fin m) (i : Fin (a v)) (x : State m) : State m :=
  Function.update x v (a v*x v+i.val)

lemma push_unique {m : ℕ} (a : Fin m → ℕ) (ha : ∀ v,0<a v) (v : Fin m)
    (i j : Fin (a v)) (x y : State m) (h : push a v i x=push a v j y) : i=j ∧ x=y := by
  have he : a v*x v+i.val=a v*y v+j.val := by simpa [push] using congrFun h v
  have hi : i.val=j.val := by
    have hh := congrArg (fun n : ℕ => n % a v) he
    simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh
  have hij : i=j := Fin.ext hi
  subst j
  have hv : x v=y v := Nat.eq_of_mul_eq_mul_left (ha v) (Nat.add_right_cancel he)
  refine ⟨rfl,?_⟩
  funext t
  by_cases ht : t=v
  · subst t;exact hv
  · simpa [push,ht] using congrFun h t

lemma reconstruction {m : ℕ} (a : Fin m → ℕ) (ha : ∀ v,0<a v) (v : Fin m) (x : State m) :
    ∃ (i : Fin (a v)) (y : State m),push a v i y=x := by
  refine ⟨⟨x v%a v,Nat.mod_lt _ (ha v)⟩,Function.update x v (x v/a v),?_⟩
  funext t
  by_cases ht : t=v
  · subst t
    simp only [push,Function.update_self]
    have h := Nat.mod_add_div (x v) (a v)
    omega
  · simp [push,ht]

lemma push_commute {m : ℕ} (a : Fin m → ℕ) (v w : Fin m) (hvw : v ≠ w)
    (i : Fin (a v)) (j : Fin (a w)) (x : State m) :
    push a v i (push a w j x)=push a w j (push a v i x) := by
  simp [push,Function.update_comm,hvw,Ne.symm hvw]

lemma square {m : ℕ} (a : Fin m → ℕ) (v w : Fin m) (hvw : v ≠ w)
    (i : Fin (a v)) (j : Fin (a w)) (x y : State m)
    (h : push a v i x=push a w j y) :
    ∃ z : State m,push a w j z=x ∧ push a v i z=y := by
  let z := Function.update x w (y w)
  refine ⟨z,?_,?_⟩
  · funext t
    by_cases ht : t=w
    · subst t
      simpa [push,z,hvw,Ne.symm hvw] using (congrFun h w).symm
    · simp [push,z,ht]
  · funext t
    by_cases htv : t=v
    · subst t
      simpa [push,z,hvw,Ne.symm hvw] using congrFun h v
    · by_cases htw : t=w
      · subst t
        simp [push,z,hvw,Ne.symm hvw]
      · simpa [push,z,htv,htw] using congrFun h t

def C {m : ℕ} (a : Fin m → ℕ) (v : Fin m) (i : Fin (a v)) : SetRel (State m) (State m) :=
  {p | p.2=push a v i p.1}
def D {m : ℕ} (a : Fin m → ℕ) (v : Fin m) (i : Fin (a v)) : SetRel (State m) (State m) :=
  {p | p.1=push a v i p.2}

lemma whole (m : ℕ) (a : Fin m → ℕ) (ha : ∀ v,0<a v) :
    ∃ (C D : (v : Fin m) → Fin (a v) → SetRel (State m) (State m)),
      (∀ v i j,i ≠ j → (C v i).comp (D v j)=∅) ∧
      (∀ v i,(C v i).comp (D v i)=SetRel.id) ∧
      (∀ v,(⋃ i,(D v i).comp (C v i))=SetRel.id) ∧
      ∀ v w,v ≠ w → ∀ i j,(C v i).comp (D w j)=(D w j).comp (C v i) := by
  refine ⟨C a,D a,?_,?_,?_,?_⟩
  · intro v i j hij
    ext ⟨x,y⟩
    change (∃ z,z=push a v i x ∧ z=push a v j y) ↔ False
    constructor
    · rintro ⟨z,hx,hy⟩
      exact hij (push_unique a ha v i j x y (hx.symm.trans hy)).1
    · exact False.elim
  · intro v i
    ext ⟨x,y⟩
    change (∃ z,z=push a v i x ∧ z=push a v i y) ↔ x=y
    constructor
    · rintro ⟨z,hx,hy⟩
      exact (push_unique a ha v i i x y (hx.symm.trans hy)).2
    · intro h
      subst y
      exact ⟨push a v i x,rfl,rfl⟩
  · intro v
    ext ⟨x,y⟩
    simp only [Set.mem_iUnion]
    change (∃ i,∃ z,x=push a v i z ∧ y=push a v i z) ↔ x=y
    constructor
    · rintro ⟨i,z,hx,hy⟩
      exact hx.trans hy.symm
    · intro h
      subst y
      obtain ⟨i,z,hz⟩ := reconstruction a ha v x
      exact ⟨i,z,hz.symm,hz.symm⟩
  · intro v w hvw i j
    ext ⟨x,y⟩
    change (∃ z,z=push a v i x ∧ z=push a w j y) ↔
      (∃ z,x=push a w j z ∧ y=push a v i z)
    constructor
    · rintro ⟨z,hx,hy⟩
      obtain ⟨t,htx,hty⟩ := square a v w hvw i j x y (hx.symm.trans hy)
      exact ⟨t,htx.symm,hty.symm⟩
    · rintro ⟨z,hx,hy⟩
      refine ⟨push a v i x,rfl,?_⟩
      rw [hx,hy,push_commute a v w hvw]

end D8Constructors
theorem OMA.solution : type_of% @OMA.S_mo_450256.main := D8Constructors.whole
