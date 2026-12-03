import OMAStatements.S_mo_79355

open OMA.S_mo_79355

namespace D7Quadratic

def fastResCount (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card

def fastNonresCount (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q ≠ 1)).card

lemma square_iff (q m : ℕ) (hp : q.Prime) (hm : 0 < m) (hmq : m < q) :
    IsSquare (m : ZMod q) ↔ m ^ (q / 2) % q = 1 := by
  letI : Fact q.Prime := ⟨hp⟩
  have hm0 : (m : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff m q).mp h
    have hle := Nat.le_of_dvd hm hd
    omega
  rw [ZMod.euler_criterion q hm0]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp.one_lt] using
    ZMod.natCast_eq_natCast_iff' (m ^ (q / 2)) 1 q

lemma res_eq (q : ℕ) (hp : q.Prime) : resCount q = fastResCount q := by
  classical
  unfold resCount fastResCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m hm
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  by_cases h : 3 * m < q
  · have hmq : m < q := by omega
    simp only [h, true_and, square_iff q m hp hm0 hmq]
  · simp only [h, false_and]

lemma nonres_eq (q : ℕ) (hp : q.Prime) : nonresCount q = fastNonresCount q := by
  classical
  unfold nonresCount fastNonresCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m hm
  have hm0 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
  by_cases h : 3 * m < q
  · have hmq : m < q := by omega
    simp only [h, true_and, square_iff q m hp hm0 hmq]
  · simp only [h, false_and]

def test (q : ℕ) : Bool :=
  decide (q.Prime → q % 4 = 3 → 3 < q → fastNonresCount q < fastResCount q)

def batch (b : ℕ) : Bool := (List.range 50).all (fun i => test (50 * b + i))

def checked0 : batch 0 = true := by decide +kernel

def checked1 : batch 1 = true := by decide +kernel

def checked2 : batch 2 = true := by decide +kernel

def checked3 : batch 3 = true := by decide +kernel

def checked4 : batch 4 = true := by decide +kernel

def checked5 : batch 5 = true := by decide +kernel

def checked6 : batch 6 = true := by decide +kernel

def checked7 : batch 7 = true := by decide +kernel

def checked8 : batch 8 = true := by decide +kernel

def checked9 : batch 9 = true := by decide +kernel

lemma batch_all (b : ℕ) (hb : b < 10) : batch b = true := by
  interval_cases b
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9

theorem whole (q : ℕ) (hp : q.Prime) (hq : q % 4 = 3) (hgt : 3 < q) (hlt : q < 500) :
    nonresCount q < resCount q := by
  rw [nonres_eq q hp, res_eq q hp]
  have hb : q / 50 < 10 := by omega
  have hi : q % 50 < 50 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (batch_all (q / 50) hb) (q % 50) (List.mem_range.mpr hi)
  have heq : 50 * (q / 50) + q % 50 = q := by omega
  change test (50 * (q / 50) + q % 50) = true at h
  rw [heq] at h
  exact of_decide_eq_true h hp hq hgt

end D7Quadratic

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := D7Quadratic.whole
