import OMAStatements.S_mo_194409

namespace D8UnityNorms

lemma pow_reduce {w : ℂ} {v : ℕ} (hw : w^v=1) (k : ℕ) : w^k=w^(k%v) := by
  calc
    _ = w^(k%v+v*(k/v)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,hw];simp

lemma star_root {w : ℂ} {v : ℕ} (hw : w^v=1) (hv : 0 < v) : star w=w^(v-1) := by
  have hn : ‖w‖=1 := Complex.norm_eq_one_of_pow_eq_one hw (by omega)
  have hz : w ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hw
    norm_num at hw
  apply mul_left_cancel₀ hz
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
  norm_num only [one_pow,Complex.ofReal_one]
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ v)]
  exact hw.symm

lemma norm_sq_of_product (p : ℂ) (n : ℕ) (h : p*star p=(n : ℂ)) : ‖p‖^2=(n : ℝ) := by
  have hr := congrArg Complex.re h
  simpa [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow] using hr

lemma seven (w : ℂ) (hw : w^7=1) : ∃ n : ℕ, ‖w^3+w+1‖^2=(n : ℝ) := by
  by_cases h1 : w=1
  · subst w
    exact ⟨9,by norm_num⟩
  · refine ⟨2,?_⟩
    apply norm_sq_of_product
    have hc : star w=w^6 := star_root hw (by decide)
    have hp : star (w^3+w+1)=w^4+w^6+1 := by
      simp only [star_add,star_pow,star_one,hc,← pow_mul]
      rw [pow_reduce hw 18]
    have hm : (w-1)*(1+w+w^2+w^3+w^4+w^5+w^6)=0 := by
      calc
        _ = w^7-1 := by ring
        _ = 0 := by rw [hw];ring
    have hs := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h1)
    rw [hp]
    linear_combination (w^3-w^2+2*w-1)*hs

lemma thirteen (w : ℂ) (hw : w^13=1) : ∃ n : ℕ, ‖w^6+w^5+w^2+1‖^2=(n : ℝ) := by
  by_cases h1 : w=1
  · subst w
    exact ⟨16,by norm_num⟩
  · refine ⟨3,?_⟩
    apply norm_sq_of_product
    have hc : star w=w^12 := star_root hw (by decide)
    have hp : star (w^6+w^5+w^2+1)=w^7+w^8+w^11+1 := by
      simp only [star_add,star_pow,star_one,hc,← pow_mul]
      rw [pow_reduce hw 72,pow_reduce hw 60,pow_reduce hw 24]
    have hm : (w-1)*(1+w+w^2+w^3+w^4+w^5+w^6+w^7+w^8+w^9+w^10+w^11+w^12)=0 := by
      calc
        _ = w^13-1 := by ring
        _ = 0 := by rw [hw];ring
    have hs := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr h1)
    rw [hp]
    linear_combination (w^5 - w^3 + w^2 + 2*w - 2*1)*hs

end D8UnityNorms

theorem OMA.solution : type_of% @OMA.S_mo_194409.main :=
  ⟨D8UnityNorms.seven, D8UnityNorms.thirteen⟩
