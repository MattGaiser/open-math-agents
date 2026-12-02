import OMAStatements.S_mo_440240

namespace OMA.S_mo_440240

theorem whole : ∀ (f g : ℝ → ℝ) (x f1 f2 g1 g2 : ℝ),
    HasDerivAt f f1 x → HasDerivAt (deriv f) f2 x →
    HasDerivAt g g1 x → HasDerivAt (deriv g) g2 x →
    HasDerivAt (fun t => f t * deriv g t - g t * deriv f t)
      (f x * g2 - g x * f2) x := by
  intro f g x f1 f2 g1 g2 hf hf2 hg hg2
  have h := (hf.mul hg2).sub (hg.mul hf2)
  rw [hf.deriv, hg.deriv] at h
  have he : f1 * g1 + f x * g2 - (g1 * f1 + g x * f2) = f x * g2 - g x * f2 := by ring
  rw [he] at h
  exact h

end OMA.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := OMA.S_mo_440240.whole
