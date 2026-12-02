import OMAStatements.S_arxiv_2512_24346

namespace D8Composition
abbrev First (m : ℕ) := Σ i : Fin (m+1),Composition (m-i.val)
def join (m : ℕ) (p : First m) : Composition (m+1) where
  blocks := (p.1.val+1)::p.2.blocks
  blocks_pos := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    · exact p.2.blocks_pos ha
  blocks_sum := by
    simp only [List.sum_cons,p.2.blocks_sum]
    have hi := p.1.isLt
    omega
def split (m : ℕ) : Composition (m+1) → First m
  | ⟨[],hp,hs⟩ => by simp at hs
  | ⟨0::l,hp,hs⟩ => False.elim (Nat.lt_irrefl 0 (hp (by simp)))
  | ⟨(k+1)::l,hp,hs⟩ =>
      ⟨⟨k,by simp only [List.sum_cons] at hs;omega⟩,
        ⟨l,(fun ha => hp (List.mem_cons_of_mem _ ha)),by
          change l.sum=m-k
          simp only [List.sum_cons] at hs
          omega⟩⟩
lemma join_split (m : ℕ) (c : Composition (m+1)) : join m (split m c)=c := by
  rcases c with ⟨blocks,hp,hs⟩
  cases blocks with
  | nil => simp at hs
  | cons k l =>
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 (hp (by simp)))
      | succ k => rfl
lemma split_join (m : ℕ) (p : First m) : split m (join m p)=p := by
  rcases p with ⟨⟨i,hi⟩,⟨blocks,hp,hs⟩⟩
  rfl
def firstEquiv (m : ℕ) : Composition (m+1) ≃ First m where
  toFun := split m
  invFun := join m
  left_inv := join_split m
  right_inv := split_join m

def weight {m : ℕ} (c : Composition m) : ℚ :=
  (-1:ℚ)^(m-c.length)/((c.blocks.map Nat.factorial).prod:ℚ)
lemma weight_join (m : ℕ) (i : Fin (m+1)) (c : Composition (m-i.val)) :
    weight (join m ⟨i,c⟩)=((-1:ℚ)^i.val/((i.val+1).factorial:ℚ))*weight c := by
  have he : m+1-(c.length+1)=i.val+(m-i.val-c.length) := by
    have hlen := c.length_le
    have hi := i.isLt
    omega
  simp only [weight,join,Composition.length,List.length_cons,List.map_cons,List.prod_cons,Nat.cast_mul]
  rw [he,pow_add,div_mul_div_comm]
lemma sum_rec (m : ℕ) : (∑ c : Composition (m+1),weight c)=
    ∑ i : Fin (m+1),((-1:ℚ)^i.val/((i.val+1).factorial:ℚ))*
      ∑ c : Composition (m-i.val),weight c := by
  calc
    (∑ c : Composition (m+1),weight c)=∑ p : First m,weight (join m p) :=
      ((firstEquiv m).symm.sum_comp weight).symm
    _=_ := by simp only [Fintype.sum_sigma,weight_join,Finset.mul_sum]
lemma sum_zero : (∑ c : Composition 0,weight c)=1 := by
  have hw (c : Composition 0) : weight c=1 := by
    have he : c.blocks=[] := c.blocks_eq_nil.mpr rfl
    simp [weight,Composition.length,he]
  simp [hw,composition_card]
end D8Composition

namespace D8Composition
lemma alt_choose (m : ℕ) : (∑ i : Fin (m+1),(-1:ℚ)^i.val*((m+1).choose (i.val+1):ℚ))=1 := by
  have hh : (∑ j : Fin (m+2),(-1:ℚ)^j.val*((m+1).choose j.val:ℚ))=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (-1:ℚ)^j*((m+1).choose j:ℚ)) (m+2)]
    simpa using (add_pow (-1:ℚ) 1 (m+1)).symm
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.val_zero,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    Fin.val_succ,pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib] at hh
  linarith
lemma factorial_coeff (m : ℕ) (i : Fin (m+1)) :
    ((-1:ℚ)^i.val/((i.val+1).factorial:ℚ))*(1/((m-i.val).factorial:ℚ))=
      (1/((m+1).factorial:ℚ))*((-1:ℚ)^i.val*((m+1).choose (i.val+1):ℚ)) := by
  have hi : i.val+1 ≤ m+1 := by have hh := i.isLt;omega
  have he : m+1-(i.val+1)=m-i.val := by omega
  have h0 : ((m+1).factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : ((i.val+1).factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((m-i.val).factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℚ hi,he]
  field_simp
end D8Composition

namespace D8Composition
lemma all_sum (m : ℕ) : (∑ c : Composition m,weight c)=1/(m.factorial:ℚ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simpa using sum_zero
      | succ m =>
          rw [sum_rec]
          calc
            (∑ i : Fin (m+1),((-1:ℚ)^i.val/((i.val+1).factorial:ℚ))*
              ∑ c : Composition (m-i.val),weight c)=
                ∑ i : Fin (m+1),((-1:ℚ)^i.val/((i.val+1).factorial:ℚ))*
                  (1/((m-i.val).factorial:ℚ)) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [ih (m-i.val) (by omega)]
            _=∑ i : Fin (m+1),(1/((m+1).factorial:ℚ))*
                ((-1:ℚ)^i.val*((m+1).choose (i.val+1):ℚ)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  exact factorial_coeff m i
            _=(1/((m+1).factorial:ℚ))*(∑ i : Fin (m+1),
                (-1:ℚ)^i.val*((m+1).choose (i.val+1):ℚ)) := by rw [Finset.mul_sum]
            _=1/((m+1).factorial:ℚ) := by rw [alt_choose,mul_one]
lemma whole : ∀ m : ℕ,1 ≤ m →
    (∑ c : Composition m,(-1:ℚ)^(m-c.length)/((c.blocks.map Nat.factorial).prod:ℚ))=
      1/(m.factorial:ℚ) := by
  intro m hm
  exact all_sum m
end D8Composition

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346.main := D8Composition.whole
