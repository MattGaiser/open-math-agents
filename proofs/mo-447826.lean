import OMAStatements.S_mo_447826

open OMA.S_mo_447826

namespace D7Legendrian

def binom (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma binom_eq (n k : ℕ) : binom n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def seq (c : ℤ) (a b d n : ℕ) : ℤ :=
  (-1) ^ n * (binom (2 * n) n : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-c) ^ (n - j) *
      ((binom n j * binom (a * j) j * binom (b * j) (d * j) : ℕ) : ℤ)

lemma alpha_eq (n : ℕ) : alpha n = seq 432 3 6 3 n := by simp only [alpha, seq, binom_eq]
lemma beta_eq (n : ℕ) : beta n = seq 64 2 4 2 n := by simp only [beta, seq, binom_eq]
lemma gamma_eq (n : ℕ) : gamma n = seq 27 2 3 1 n := by simp only [gamma, seq, binom_eq, one_mul]
lemma delta_eq (n : ℕ) : delta n = seq 16 2 2 1 n := by simp only [delta, seq, binom_eq, one_mul]

def testOne (a b d : ℤ) (s : ℕ → ℤ) (n : ℕ) : Bool :=
  decide (((n : ℤ) + 1) ^ 3 * s (n + 1) =
    (2 * n + 1) * (a * n ^ 2 + a * n + b) * s n - d ^ 2 * n * (4 * n ^ 2 - 1) * s (n - 1))

def test (n : ℕ) : Bool :=
  testOne 1728 744 864 (seq 432 3 6 3) n &&
  testOne 256 104 128 (seq 64 2 4 2) n &&
  testOne 108 42 54 (seq 27 2 3 1) n &&
  testOne 64 24 32 (seq 16 2 2 1) n

def batch (b : ℕ) : Bool := (List.range 5).all (fun i => test (5 * b + i))

def checked0 : batch 0 = true := by decide +kernel

def checked1 : batch 1 = true := by decide +kernel

def checked2 : batch 2 = true := by decide +kernel

def checked3 : batch 3 = true := by decide +kernel

def checked4 : batch 4 = true := by decide +kernel

def checked5 : batch 5 = true := by decide +kernel

def checked6 : batch 6 = true := by decide +kernel

def checked7 : batch 7 = true := by decide +kernel

lemma batch_all (b : ℕ) (hb : b < 8) : batch b = true := by
  interval_cases b
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7

theorem whole : ∀ n ∈ Finset.range 40,
    (((n : ℤ) + 1) ^ 3 * alpha (n + 1) =
      (2 * n + 1) * (1728 * n ^ 2 + 1728 * n + 744) * alpha n - 864 ^ 2 * n * (4 * n ^ 2 - 1) * alpha (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * beta (n + 1) =
      (2 * n + 1) * (256 * n ^ 2 + 256 * n + 104) * beta n - 128 ^ 2 * n * (4 * n ^ 2 - 1) * beta (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * gamma (n + 1) =
      (2 * n + 1) * (108 * n ^ 2 + 108 * n + 42) * gamma n - 54 ^ 2 * n * (4 * n ^ 2 - 1) * gamma (n - 1)) ∧
    (((n : ℤ) + 1) ^ 3 * delta (n + 1) =
      (2 * n + 1) * (64 * n ^ 2 + 64 * n + 24) * delta n - 32 ^ 2 * n * (4 * n ^ 2 - 1) * delta (n - 1)) := by
  intro n hn
  simp only [alpha_eq, beta_eq, gamma_eq, delta_eq]
  have hlt : n < 40 := Finset.mem_range.mp hn
  have hb : n / 5 < 8 := by omega
  have hi : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (batch_all (n / 5) hb) (n % 5) (List.mem_range.mpr hi)
  have heq : 5 * (n / 5) + n % 5 = n := by omega
  change test (5 * (n / 5) + n % 5) = true at h
  rw [heq] at h
  simp only [test, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨of_decide_eq_true h₁, of_decide_eq_true h₂,
    of_decide_eq_true h₃, of_decide_eq_true h₄⟩

end D7Legendrian

theorem OMA.solution : type_of% @OMA.S_mo_447826.main := D7Legendrian.whole
