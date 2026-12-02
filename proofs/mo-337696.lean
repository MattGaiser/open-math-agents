import OMAStatements.S_mo_337696
namespace OMA.Agoh337696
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
def sig (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, d
def residue (n e : ℕ) : ℕ := (∑ k ∈ Finset.Icc 1 (n-1), mp n k e 11) % n
lemma residue_correct (n e : ℕ) (he : e < 2^11) :
    residue n e = (∑ k ∈ Finset.Icc 1 (n-1), k^e) % n := by
  calc
    _ = (∑ k ∈ Finset.Icc 1 (n-1), k^e % n) % n := by
      unfold residue
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      exact mp_correct n k e 11 he
    _ = _ := (Finset.sum_nat_mod (Finset.Icc 1 (n-1)) n (fun k => k^e)).symm
def good (n : ℕ) : Prop := Nat.Prime n ∨
  (sig n-2 < 2^11 ∧ residue n (sig n-2) ≠ n-1)
lemma join_good {lo mid hi : ℕ}
    (h1 : ∀ n ∈ Finset.Icc lo mid, good n)
    (h2 : ∀ n ∈ Finset.Icc (mid+1) hi, good n) :
    ∀ n ∈ Finset.Icc lo hi, good n := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hl, hh⟩
  by_cases hm : n ≤ mid
  · exact h1 n (Finset.mem_Icc.mpr ⟨hl, hm⟩)
  · exact h2 n (Finset.mem_Icc.mpr ⟨by omega, hh⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert2 : ∀ n ∈ Finset.Icc 2 11, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert12 : ∀ n ∈ Finset.Icc 12 21, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert22 : ∀ n ∈ Finset.Icc 22 31, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert32 : ∀ n ∈ Finset.Icc 32 41, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert42 : ∀ n ∈ Finset.Icc 42 51, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert52 : ∀ n ∈ Finset.Icc 52 61, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert62 : ∀ n ∈ Finset.Icc 62 71, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert72 : ∀ n ∈ Finset.Icc 72 81, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert82 : ∀ n ∈ Finset.Icc 82 91, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert92 : ∀ n ∈ Finset.Icc 92 101, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert102 : ∀ n ∈ Finset.Icc 102 111, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert112 : ∀ n ∈ Finset.Icc 112 121, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert122 : ∀ n ∈ Finset.Icc 122 131, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert132 : ∀ n ∈ Finset.Icc 132 141, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert142 : ∀ n ∈ Finset.Icc 142 151, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert152 : ∀ n ∈ Finset.Icc 152 161, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert162 : ∀ n ∈ Finset.Icc 162 171, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert172 : ∀ n ∈ Finset.Icc 172 181, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert182 : ∀ n ∈ Finset.Icc 182 191, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert192 : ∀ n ∈ Finset.Icc 192 201, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert202 : ∀ n ∈ Finset.Icc 202 211, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert212 : ∀ n ∈ Finset.Icc 212 221, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert222 : ∀ n ∈ Finset.Icc 222 231, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert232 : ∀ n ∈ Finset.Icc 232 241, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert242 : ∀ n ∈ Finset.Icc 242 251, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert252 : ∀ n ∈ Finset.Icc 252 261, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert262 : ∀ n ∈ Finset.Icc 262 271, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert272 : ∀ n ∈ Finset.Icc 272 281, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert282 : ∀ n ∈ Finset.Icc 282 291, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert292 : ∀ n ∈ Finset.Icc 292 301, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert302 : ∀ n ∈ Finset.Icc 302 311, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert312 : ∀ n ∈ Finset.Icc 312 321, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert322 : ∀ n ∈ Finset.Icc 322 331, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert332 : ∀ n ∈ Finset.Icc 332 341, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert342 : ∀ n ∈ Finset.Icc 342 351, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert352 : ∀ n ∈ Finset.Icc 352 361, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert362 : ∀ n ∈ Finset.Icc 362 371, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert372 : ∀ n ∈ Finset.Icc 372 381, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert382 : ∀ n ∈ Finset.Icc 382 391, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert392 : ∀ n ∈ Finset.Icc 392 401, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert402 : ∀ n ∈ Finset.Icc 402 411, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert412 : ∀ n ∈ Finset.Icc 412 421, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert422 : ∀ n ∈ Finset.Icc 422 431, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert432 : ∀ n ∈ Finset.Icc 432 441, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert442 : ∀ n ∈ Finset.Icc 442 451, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert452 : ∀ n ∈ Finset.Icc 452 461, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert462 : ∀ n ∈ Finset.Icc 462 471, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert472 : ∀ n ∈ Finset.Icc 472 481, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert482 : ∀ n ∈ Finset.Icc 482 491, good n := by
  unfold good
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
def cert492 : ∀ n ∈ Finset.Icc 492 500, good n := by
  unfold good
  decide +kernel
def join12to31 : ∀ n ∈ Finset.Icc 12 31, good n :=
  @join_good 12 21 31 cert12 cert22
def join2to31 : ∀ n ∈ Finset.Icc 2 31, good n :=
  @join_good 2 11 31 cert2 join12to31
def join42to61 : ∀ n ∈ Finset.Icc 42 61, good n :=
  @join_good 42 51 61 cert42 cert52
def join32to61 : ∀ n ∈ Finset.Icc 32 61, good n :=
  @join_good 32 41 61 cert32 join42to61
def join2to61 : ∀ n ∈ Finset.Icc 2 61, good n :=
  @join_good 2 31 61 join2to31 join32to61
def join72to91 : ∀ n ∈ Finset.Icc 72 91, good n :=
  @join_good 72 81 91 cert72 cert82
def join62to91 : ∀ n ∈ Finset.Icc 62 91, good n :=
  @join_good 62 71 91 cert62 join72to91
def join102to121 : ∀ n ∈ Finset.Icc 102 121, good n :=
  @join_good 102 111 121 cert102 cert112
def join92to121 : ∀ n ∈ Finset.Icc 92 121, good n :=
  @join_good 92 101 121 cert92 join102to121
def join62to121 : ∀ n ∈ Finset.Icc 62 121, good n :=
  @join_good 62 91 121 join62to91 join92to121
def join2to121 : ∀ n ∈ Finset.Icc 2 121, good n :=
  @join_good 2 61 121 join2to61 join62to121
def join132to151 : ∀ n ∈ Finset.Icc 132 151, good n :=
  @join_good 132 141 151 cert132 cert142
def join122to151 : ∀ n ∈ Finset.Icc 122 151, good n :=
  @join_good 122 131 151 cert122 join132to151
def join162to181 : ∀ n ∈ Finset.Icc 162 181, good n :=
  @join_good 162 171 181 cert162 cert172
def join152to181 : ∀ n ∈ Finset.Icc 152 181, good n :=
  @join_good 152 161 181 cert152 join162to181
def join122to181 : ∀ n ∈ Finset.Icc 122 181, good n :=
  @join_good 122 151 181 join122to151 join152to181
def join192to211 : ∀ n ∈ Finset.Icc 192 211, good n :=
  @join_good 192 201 211 cert192 cert202
def join182to211 : ∀ n ∈ Finset.Icc 182 211, good n :=
  @join_good 182 191 211 cert182 join192to211
def join212to231 : ∀ n ∈ Finset.Icc 212 231, good n :=
  @join_good 212 221 231 cert212 cert222
def join232to251 : ∀ n ∈ Finset.Icc 232 251, good n :=
  @join_good 232 241 251 cert232 cert242
def join212to251 : ∀ n ∈ Finset.Icc 212 251, good n :=
  @join_good 212 231 251 join212to231 join232to251
def join182to251 : ∀ n ∈ Finset.Icc 182 251, good n :=
  @join_good 182 211 251 join182to211 join212to251
def join122to251 : ∀ n ∈ Finset.Icc 122 251, good n :=
  @join_good 122 181 251 join122to181 join182to251
def join2to251 : ∀ n ∈ Finset.Icc 2 251, good n :=
  @join_good 2 121 251 join2to121 join122to251
def join262to281 : ∀ n ∈ Finset.Icc 262 281, good n :=
  @join_good 262 271 281 cert262 cert272
def join252to281 : ∀ n ∈ Finset.Icc 252 281, good n :=
  @join_good 252 261 281 cert252 join262to281
def join292to311 : ∀ n ∈ Finset.Icc 292 311, good n :=
  @join_good 292 301 311 cert292 cert302
def join282to311 : ∀ n ∈ Finset.Icc 282 311, good n :=
  @join_good 282 291 311 cert282 join292to311
def join252to311 : ∀ n ∈ Finset.Icc 252 311, good n :=
  @join_good 252 281 311 join252to281 join282to311
def join322to341 : ∀ n ∈ Finset.Icc 322 341, good n :=
  @join_good 322 331 341 cert322 cert332
def join312to341 : ∀ n ∈ Finset.Icc 312 341, good n :=
  @join_good 312 321 341 cert312 join322to341
def join352to371 : ∀ n ∈ Finset.Icc 352 371, good n :=
  @join_good 352 361 371 cert352 cert362
def join342to371 : ∀ n ∈ Finset.Icc 342 371, good n :=
  @join_good 342 351 371 cert342 join352to371
def join312to371 : ∀ n ∈ Finset.Icc 312 371, good n :=
  @join_good 312 341 371 join312to341 join342to371
def join252to371 : ∀ n ∈ Finset.Icc 252 371, good n :=
  @join_good 252 311 371 join252to311 join312to371
def join382to401 : ∀ n ∈ Finset.Icc 382 401, good n :=
  @join_good 382 391 401 cert382 cert392
def join372to401 : ∀ n ∈ Finset.Icc 372 401, good n :=
  @join_good 372 381 401 cert372 join382to401
def join412to431 : ∀ n ∈ Finset.Icc 412 431, good n :=
  @join_good 412 421 431 cert412 cert422
def join402to431 : ∀ n ∈ Finset.Icc 402 431, good n :=
  @join_good 402 411 431 cert402 join412to431
def join372to431 : ∀ n ∈ Finset.Icc 372 431, good n :=
  @join_good 372 401 431 join372to401 join402to431
def join442to461 : ∀ n ∈ Finset.Icc 442 461, good n :=
  @join_good 442 451 461 cert442 cert452
def join432to461 : ∀ n ∈ Finset.Icc 432 461, good n :=
  @join_good 432 441 461 cert432 join442to461
def join462to481 : ∀ n ∈ Finset.Icc 462 481, good n :=
  @join_good 462 471 481 cert462 cert472
def join482to500 : ∀ n ∈ Finset.Icc 482 500, good n :=
  @join_good 482 491 500 cert482 cert492
def join462to500 : ∀ n ∈ Finset.Icc 462 500, good n :=
  @join_good 462 481 500 join462to481 join482to500
def join432to500 : ∀ n ∈ Finset.Icc 432 500, good n :=
  @join_good 432 461 500 join432to461 join462to500
def join372to500 : ∀ n ∈ Finset.Icc 372 500, good n :=
  @join_good 372 431 500 join372to431 join432to500
def join252to500 : ∀ n ∈ Finset.Icc 252 500, good n :=
  @join_good 252 371 500 join252to371 join372to500
def join2to500 : ∀ n ∈ Finset.Icc 2 500, good n :=
  @join_good 2 251 500 join2to251 join252to500
lemma whole : ∀ n ∈ Finset.Icc 2 500,
    (∑ k ∈ Finset.Icc 1 (n-1), k^(sig n-2)) % n = n-1 → Nat.Prime n := by
  intro n hn hc
  rcases join2to500 n hn with hp | ⟨he, hr⟩
  · exact hp
  · exact False.elim (hr ((residue_correct n (sig n-2) he).trans hc))
end OMA.Agoh337696

theorem OMA.solution : type_of% @OMA.S_mo_337696.main := by
  exact OMA.Agoh337696.whole
