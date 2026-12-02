import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Real Set
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N instN p P ε a f φ v b hε hae hφ hv hgt
  classical
  have ha : 0 < a := (exp_pos (-p)).trans_le hae
  cases b with
  | false =>
    change exp (-P) < (𝔼 z, (1 - (1 + ε)) * v z) at hgt
    have hnonpos : (𝔼 z, (1 - (1 + ε)) * v z) ≤ 0 := by
      calc
        (𝔼 z, (1 - (1 + ε)) * v z) ≤ 𝔼 _z : (ZMod N), (0 : ℝ) :=
          Finset.expect_le_expect (fun z _ =>
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (hv z))
        _ = 0 := by simp
    exact False.elim ((not_lt_of_ge hnonpos) ((exp_pos (-P)).trans hgt))
  | true =>
    let g : (ZMod N) → ℝ := fun z => ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z
    have hpoint (z : (ZMod N)) : a * g z ≤ (f z - (1 + ε) * a) * (φ z * v z) := by
      have hnonneg : 0 ≤ a * ε * (1 - φ z) * v z :=
        mul_nonneg (mul_nonneg (mul_nonneg ha.le hε) (sub_nonneg.mpr (hφ z).2)) (hv z)
      calc
        a * g z = (f z - (1 + ε) * a) * (φ z * v z) -
            a * ε * (1 - φ z) * v z := by
          dsimp [g]
          field_simp [ha.ne']
          <;> ring
        _ ≤ _ := sub_le_self _ hnonneg
    have hmean : a * (𝔼 z, g z) ≤ 𝔼 z, (f z - (1 + ε) * a) * (φ z * v z) := by
      calc
        a * (𝔼 z, g z) = 𝔼 z, a * g z := Finset.mul_expect Finset.univ g a
        _ ≤ _ := Finset.expect_le_expect (fun z _ => hpoint z)
    calc
      exp (-(p + P)) = exp (-p) * exp (-P) := by rw [← exp_add]; congr 1 <;> ring
      _ ≤ a * exp (-P) := mul_le_mul_of_nonneg_right hae (exp_pos (-P)).le
      _ ≤ a * (𝔼 z, g z) := mul_le_mul_of_nonneg_left hgt.le ha.le
      _ ≤ _ := hmean

