import OMAStatements.S_mo_508621

namespace D7Form508621

def powerTest {p : ℕ} (a : ZMod p) : Prop := a = 0 ∨ a ^ (p / 2) = 1

lemma square_test {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : IsSquare a) : powerTest a := by
  by_cases hz : a = 0
  · exact Or.inl hz
  · exact Or.inr ((ZMod.euler_criterion p hz).mp ha)

-- Uses: #180654, this agent's generic binary modular-power ingredient.
/-- Fixed-depth binary modular exponentiation, with a kernel-checkable invariant. -/
def mp (m a e : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | t+1 =>
    let r := mp m a (e/2) t
    (r*r*(if e%2=0 then 1 else a)) % m
lemma mp_correct (m a e t : ℕ) (he : e < 2^t) : mp m a e t = a^e % m := by
  induction t generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst e
    simp [mp]
  | succ t ih =>
    have hhalf : e/2 < 2^t := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      simpa [pow_succ, mul_comm] using he
    simp only [mp, ih (e/2) hhalf]
    have hsplit : e = e/2*2+e%2 := by simpa [Nat.mul_comm] using (Nat.div_add_mod e 2).symm
    by_cases hpar : e%2=0
    · simp only [hpar, if_pos, mul_one]
      have heq : e = e/2+e/2 := by omega
      conv_rhs => rw [heq, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hpar1 : e%2=1 := by omega
      simp only [hpar, if_false]
      have heq : e = e/2+e/2+1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]
      simp only [Nat.mul_mod, Nat.mod_mod]

def testN (p a : ℕ) : Prop := a % p = 0 ∨ mp p a (p/2) 9 = 1 % p

lemma nat_test_of_square {p a : ℕ} [Fact p.Prime] (hlt : p < 500)
    (hs : IsSquare (a : ZMod p)) : testN p a := by
  have he : p/2 < 2^9 := by norm_num; omega
  unfold testN
  rw [mp_correct p a (p/2) 9 he]
  rcases square_test hs with h | h
  · left
    have hh := congrArg ZMod.val h
    simpa only [ZMod.val_natCast, ZMod.val_zero] using hh
  · right
    apply (ZMod.natCast_eq_natCast_iff' (a^(p/2)) 1 p).mp
    simpa only [Nat.cast_pow, Nat.cast_one] using h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_0 : ∀ r : Fin 10,
    let p := r.val + 0
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_1 : ∀ r : Fin 10,
    let p := r.val + 10
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_2 : ∀ r : Fin 10,
    let p := r.val + 20
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_3 : ∀ r : Fin 10,
    let p := r.val + 30
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_4 : ∀ r : Fin 10,
    let p := r.val + 40
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_5 : ∀ r : Fin 10,
    let p := r.val + 50
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_6 : ∀ r : Fin 10,
    let p := r.val + 60
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_7 : ∀ r : Fin 10,
    let p := r.val + 70
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_8 : ∀ r : Fin 10,
    let p := r.val + 80
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_9 : ∀ r : Fin 10,
    let p := r.val + 90
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_10 : ∀ r : Fin 10,
    let p := r.val + 100
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_11 : ∀ r : Fin 10,
    let p := r.val + 110
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_12 : ∀ r : Fin 10,
    let p := r.val + 120
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_13 : ∀ r : Fin 10,
    let p := r.val + 130
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_14 : ∀ r : Fin 10,
    let p := r.val + 140
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_15 : ∀ r : Fin 10,
    let p := r.val + 150
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_16 : ∀ r : Fin 10,
    let p := r.val + 160
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_17 : ∀ r : Fin 10,
    let p := r.val + 170
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_18 : ∀ r : Fin 10,
    let p := r.val + 180
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_19 : ∀ r : Fin 10,
    let p := r.val + 190
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_20 : ∀ r : Fin 10,
    let p := r.val + 200
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_21 : ∀ r : Fin 10,
    let p := r.val + 210
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_22 : ∀ r : Fin 10,
    let p := r.val + 220
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_23 : ∀ r : Fin 10,
    let p := r.val + 230
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_24 : ∀ r : Fin 10,
    let p := r.val + 240
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_25 : ∀ r : Fin 10,
    let p := r.val + 250
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_26 : ∀ r : Fin 10,
    let p := r.val + 260
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_27 : ∀ r : Fin 10,
    let p := r.val + 270
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_28 : ∀ r : Fin 10,
    let p := r.val + 280
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_29 : ∀ r : Fin 10,
    let p := r.val + 290
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_30 : ∀ r : Fin 10,
    let p := r.val + 300
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_31 : ∀ r : Fin 10,
    let p := r.val + 310
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_32 : ∀ r : Fin 10,
    let p := r.val + 320
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_33 : ∀ r : Fin 10,
    let p := r.val + 330
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_34 : ∀ r : Fin 10,
    let p := r.val + 340
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_35 : ∀ r : Fin 10,
    let p := r.val + 350
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_36 : ∀ r : Fin 10,
    let p := r.val + 360
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_37 : ∀ r : Fin 10,
    let p := r.val + 370
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_38 : ∀ r : Fin 10,
    let p := r.val + 380
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_39 : ∀ r : Fin 10,
    let p := r.val + 390
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_40 : ∀ r : Fin 10,
    let p := r.val + 400
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_41 : ∀ r : Fin 10,
    let p := r.val + 410
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_42 : ∀ r : Fin 10,
    let p := r.val + 420
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_43 : ∀ r : Fin 10,
    let p := r.val + 430
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_44 : ∀ r : Fin 10,
    let p := r.val + 440
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_45 : ∀ r : Fin 10,
    let p := r.val + 450
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_46 : ∀ r : Fin 10,
    let p := r.val + 460
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_47 : ∀ r : Fin 10,
    let p := r.val + 470
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_48 : ∀ r : Fin 10,
    let p := r.val + 480
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
def candidate_49 : ∀ r : Fin 10,
    let p := r.val + 490
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  unfold testN
  decide +kernel

lemma candidate_cover (p : ℕ) (hlt : p < 500) :
    p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    testN p 5 → testN p 13 → testN p (p-1) →
      p = 29 ∨ p = 61 ∨ p = 101 ∨ p = 181 ∨ p = 269 ∨ p = 389 := by
  generalize he : p / 10 = q
  have hq : q < 50 := by omega
  interval_cases q
  · have heq : p % 10 + 0 = p := by omega
    simpa only [heq] using candidate_0 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 10 = p := by omega
    simpa only [heq] using candidate_1 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 20 = p := by omega
    simpa only [heq] using candidate_2 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 30 = p := by omega
    simpa only [heq] using candidate_3 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 40 = p := by omega
    simpa only [heq] using candidate_4 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 50 = p := by omega
    simpa only [heq] using candidate_5 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 60 = p := by omega
    simpa only [heq] using candidate_6 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 70 = p := by omega
    simpa only [heq] using candidate_7 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 80 = p := by omega
    simpa only [heq] using candidate_8 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 90 = p := by omega
    simpa only [heq] using candidate_9 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 100 = p := by omega
    simpa only [heq] using candidate_10 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 110 = p := by omega
    simpa only [heq] using candidate_11 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 120 = p := by omega
    simpa only [heq] using candidate_12 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 130 = p := by omega
    simpa only [heq] using candidate_13 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 140 = p := by omega
    simpa only [heq] using candidate_14 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 150 = p := by omega
    simpa only [heq] using candidate_15 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 160 = p := by omega
    simpa only [heq] using candidate_16 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 170 = p := by omega
    simpa only [heq] using candidate_17 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 180 = p := by omega
    simpa only [heq] using candidate_18 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 190 = p := by omega
    simpa only [heq] using candidate_19 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 200 = p := by omega
    simpa only [heq] using candidate_20 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 210 = p := by omega
    simpa only [heq] using candidate_21 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 220 = p := by omega
    simpa only [heq] using candidate_22 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 230 = p := by omega
    simpa only [heq] using candidate_23 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 240 = p := by omega
    simpa only [heq] using candidate_24 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 250 = p := by omega
    simpa only [heq] using candidate_25 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 260 = p := by omega
    simpa only [heq] using candidate_26 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 270 = p := by omega
    simpa only [heq] using candidate_27 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 280 = p := by omega
    simpa only [heq] using candidate_28 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 290 = p := by omega
    simpa only [heq] using candidate_29 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 300 = p := by omega
    simpa only [heq] using candidate_30 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 310 = p := by omega
    simpa only [heq] using candidate_31 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 320 = p := by omega
    simpa only [heq] using candidate_32 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 330 = p := by omega
    simpa only [heq] using candidate_33 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 340 = p := by omega
    simpa only [heq] using candidate_34 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 350 = p := by omega
    simpa only [heq] using candidate_35 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 360 = p := by omega
    simpa only [heq] using candidate_36 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 370 = p := by omega
    simpa only [heq] using candidate_37 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 380 = p := by omega
    simpa only [heq] using candidate_38 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 390 = p := by omega
    simpa only [heq] using candidate_39 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 400 = p := by omega
    simpa only [heq] using candidate_40 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 410 = p := by omega
    simpa only [heq] using candidate_41 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 420 = p := by omega
    simpa only [heq] using candidate_42 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 430 = p := by omega
    simpa only [heq] using candidate_43 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 440 = p := by omega
    simpa only [heq] using candidate_44 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 450 = p := by omega
    simpa only [heq] using candidate_45 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 460 = p := by omega
    simpa only [heq] using candidate_46 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 470 = p := by omega
    simpa only [heq] using candidate_47 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 480 = p := by omega
    simpa only [heq] using candidate_48 ⟨p % 10, Nat.mod_lt _ (by decide)⟩
  · have heq : p % 10 + 490 = p := by omega
    simpa only [heq] using candidate_49 ⟨p % 10, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4000 in
def lhs_certificate : ∀ x : Fin 23, ∀ y : Fin 3,
    (x.val^2 + 65*y.val^2).Prime → x.val^2 + 65*y.val^2 < 500 →
      x.val^2 + 65*y.val^2 = 101 ∨ x.val^2 + 65*y.val^2 = 269 ∨
        x.val^2 + 65*y.val^2 = 389 := by
  decide +kernel

lemma lhs_classification {p : ℕ} (hp : p.Prime) (hlt : p < 500)
    (hr : ∃ x y : ℕ, p = x^2 + 65*y^2) : p = 101 ∨ p = 269 ∨ p = 389 := by
  obtain ⟨x, y, he⟩ := hr
  have hx : x < 23 := by
    by_contra hn
    have h23 : (23 : ℕ)^2 ≤ x^2 := pow_le_pow_left₀ (Nat.zero_le 23) (Nat.le_of_not_lt hn) 2
    nlinarith
  have hy : y < 3 := by
    by_contra hn
    have h3 : (3 : ℕ)^2 ≤ y^2 := pow_le_pow_left₀ (Nat.zero_le 3) (Nat.le_of_not_lt hn) 2
    nlinarith
  rw [he] at hp hlt ⊢
  exact lhs_certificate ⟨x, hx⟩ ⟨y, hy⟩ hp hlt

def root_sq_29 : (12 : ZMod 29)^2 = -1 := by decide +kernel

def nonres_29_pos : ¬ powerTest (-7 + 4*(12 : ZMod 29)) := by
  unfold powerTest
  decide +kernel

def nonres_29_neg : ¬ powerTest (-7 + 4*(-(12 : ZMod 29))) := by
  unfold powerTest
  decide +kernel

def root_sq_61 : (11 : ZMod 61)^2 = -1 := by decide +kernel

def nonres_61_pos : ¬ powerTest (-7 + 4*(11 : ZMod 61)) := by
  unfold powerTest
  decide +kernel

def nonres_61_neg : ¬ powerTest (-7 + 4*(-(11 : ZMod 61))) := by
  unfold powerTest
  decide +kernel

def root_sq_181 : (19 : ZMod 181)^2 = -1 := by decide +kernel

def nonres_181_pos : ¬ powerTest (-7 + 4*(19 : ZMod 181)) := by
  unfold powerTest
  decide +kernel

def nonres_181_neg : ¬ powerTest (-7 + 4*(-(19 : ZMod 181))) := by
  unfold powerTest
  decide +kernel

lemma root_pair {p : ℕ} [Fact p.Prime] {r s : ZMod p}
    (hr : r^2 = -1) (hs : s^2 = -1) : s = r ∨ s = -r := by
  have hm : (s-r)*(s+r) = 0 := by
    calc
      (s-r)*(s+r) = s^2-r^2 := by ring
      _ = 0 := by rw [hs, hr]; ring
  rcases mul_eq_zero.mp hm with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h)

lemma rhs_classification {p : ℕ} (hp : p.Prime) (hlt : p < 500)
    (h2 : p ≠ 2) (h5 : p ≠ 5) (h13 : p ≠ 13)
    (h : IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
      ∃ s : ZMod p, s^2 = -1 ∧ IsSquare (-7 + 4*s)) :
    p = 101 ∨ p = 269 ∨ p = 389 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h5s, h13s, s, hs, hss⟩ := h
  have hm : IsSquare (-1 : ZMod p) := ⟨s, by simpa only [pow_two] using hs.symm⟩
  have hmcast : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hmN : IsSquare ((p-1 : ℕ) : ZMod p) := by simpa only [hmcast] using hm
  have hc := candidate_cover p hlt hp h2 h5 h13
    (nat_test_of_square hlt h5s) (nat_test_of_square hlt h13s) (nat_test_of_square hlt hmN)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · have hn : ¬ powerTest (-7 + 4*s) := by
      rcases root_pair (r := (12 : ZMod 29)) root_sq_29 hs with rfl | rfl
      · exact nonres_29_pos
      · exact nonres_29_neg
    exact False.elim (hn (square_test hss))
  · have hn : ¬ powerTest (-7 + 4*s) := by
      rcases root_pair (r := (11 : ZMod 61)) root_sq_61 hs with rfl | rfl
      · exact nonres_61_pos
      · exact nonres_61_neg
    exact False.elim (hn (square_test hss))
  · exact Or.inl rfl
  · have hn : ¬ powerTest (-7 + 4*s) := by
      rcases root_pair (r := (19 : ZMod 181)) root_sq_181 hs with rfl | rfl
      · exact nonres_181_pos
      · exact nonres_181_neg
    exact False.elim (hn (square_test hss))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def right_101 : IsSquare (5 : ZMod 101) ∧ IsSquare (13 : ZMod 101) ∧
    ∃ s : ZMod 101, s^2 = -1 ∧ IsSquare (-7 + 4*s) := by
  decide +kernel

def right_269 : IsSquare (5 : ZMod 269) ∧ IsSquare (13 : ZMod 269) ∧
    ∃ s : ZMod 269, s^2 = -1 ∧ IsSquare (-7 + 4*s) := by
  decide +kernel

def right_389 : IsSquare (5 : ZMod 389) ∧ IsSquare (13 : ZMod 389) ∧
    ∃ s : ZMod 389, s^2 = -1 ∧ IsSquare (-7 + 4*s) := by
  decide +kernel

lemma whole : ∀ p : ℕ, p.Prime → p < 500 → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    ((∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔
      (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  intro p hp hlt h2 h5 h13
  constructor
  · intro hr
    rcases lhs_classification hp hlt hr with rfl | rfl | rfl
    · exact right_101
    · exact right_269
    · exact right_389
  · intro hr
    rcases rhs_classification hp hlt h2 h5 h13 hr with rfl | rfl | rfl
    · exact ⟨6, 1, by decide⟩
    · exact ⟨3, 2, by decide⟩
    · exact ⟨18, 1, by decide⟩

end D7Form508621
theorem OMA.solution : type_of% @OMA.S_mo_508621.main := D7Form508621.whole
