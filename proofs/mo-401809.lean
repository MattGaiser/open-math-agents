import OMAStatements.S_mo_401809
import Mathlib

open Set Filter
open OMA.S_mo_401809

namespace ProtoProof
lemma proto_iff (S : Set ℕ) : (∃ f, ProtoPrime S f) ↔
    ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac := by
  classical
  constructor
  · rintro ⟨f, hf, hm, hc⟩ B
    have hbig (i : ℕ) : 1 < f (i+2) := by
      have h : i+2 ≤ f (i+2) := hf.id_le (i+2)
      omega
    have hinj : Function.Injective (fun i : ℕ => (f (i+2)).minFac) := by
      intro i j he
      change (f (i+2)).minFac = (f (j+2)).minFac at he
      by_contra hij
      have hcop : (f (i+2)).Coprime (f (j+2)) := hc (by omega)
      have hd : (f (i+2)).minFac ∣ (f (i+2)).gcd (f (j+2)) :=
        Nat.dvd_gcd (Nat.minFac_dvd _) (by rw [he]; exact Nat.minFac_dvd _)
      have hd1 : (f (i+2)).minFac ∣ 1 := by simpa only [hcop.gcd_eq_one] using hd
      exact (Nat.minFac_prime (by have h := hbig i; omega)).ne_one (Nat.dvd_one.mp hd1)
    have hi := Set.infinite_range_of_injective hinj
    obtain ⟨p, hp, hBp⟩ := hi.exists_gt B
    obtain ⟨i, rfl⟩ := hp
    exact ⟨f (i+2), hm _, hbig i, hBp⟩
  · intro hS
    let pick : ℕ → ℕ := fun B => Classical.choose (hS B)
    have hp (B : ℕ) : pick B ∈ S ∧ 1 < pick B ∧ B < (pick B).minFac :=
      Classical.choose_spec (hS B)
    let f : ℕ → ℕ := fun n => Nat.rec (pick 1) (fun _ last => pick last) n
    have hmem (n : ℕ) : f n ∈ S ∧ 1 < f n := by
      cases n with
      | zero => exact ⟨(hp 1).1, (hp 1).2.1⟩
      | succ n =>
        change pick (f n) ∈ S ∧ 1 < pick (f n)
        exact ⟨(hp (f n)).1, (hp (f n)).2.1⟩
    have hfac (n : ℕ) : f n < (f (n+1)).minFac := by
      change f n < (pick (f n)).minFac
      exact (hp (f n)).2.2
    have hf : StrictMono f := strictMono_nat_of_lt_succ fun n =>
      lt_of_lt_of_le (hfac n) (Nat.minFac_le (by have h := (hmem (n+1)).2; omega))
    have hcop_lt {i j : ℕ} (hij : i < j) : (f i).Coprime (f j) := by
      cases j with
      | zero => omega
      | succ j =>
        exact (Nat.coprime_of_lt_minFac (by have h := (hmem i).2; omega)
          (lt_of_le_of_lt (hf.monotone (Nat.le_of_lt_succ hij)) (hfac j))).symm
    refine ⟨f, hf, fun n => (hmem n).1, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcop_lt hlt
    · exact (hcop_lt hgt).symm

lemma nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
lemma nth_mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
lemma square_proto : ProtoPrime squaresAndSuccessors primeSquare := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp [primeSquare]
    nlinarith [nth_mono hij]
  · intro i
    exact ⟨Nat.nth Nat.Prime i, Or.inl rfl⟩
  · intro i j hij
    exact ((Nat.coprime_primes (nth_prime i) (nth_prime j)).mpr (nth_mono.injective.ne hij)).pow 2 2
lemma prime_membership (p : ℕ) (hp : p.Prime) :
    p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n^2+1 := by
  constructor
  · rintro ⟨n, he | he⟩
    · rw [he] at hp
      exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hp).elim
    · exact ⟨n, he⟩
  · rintro ⟨n, he⟩
    exact ⟨n, Or.inr he⟩
lemma prime_square_range (p : ℕ) (hp : p.Prime) : p^2 ∈ Set.range primeSquare := by
  obtain ⟨i, hi⟩ := (Nat.subset_range_nth hp : p ∈ Set.range (Nat.nth Nat.Prime))
  refine ⟨i, ?_⟩
  simp only [primeSquare, hi]
lemma range_square (m : ℕ) : m ∈ Set.range primeSquare ↔ ∃ p : ℕ, p.Prime ∧ m = p^2 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.nth Nat.Prime i, nth_prime i, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact prime_square_range p hp
lemma square_count (X : ℕ) : countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting := by
  classical
  unfold countUpTo
  rw [← Nat.primesLE_card_eq_primeCounting]
  symm
  apply Finset.card_bij (fun p _ => p^2)
  · intro p hp
    rcases Nat.mem_primesLE.mp hp with ⟨hple, hprime⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mp hple)),
      prime_square_range p hprime⟩
  · intro p hp q hq he
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmRange, hmSet⟩
    obtain ⟨p, hp, he⟩ := (range_square m).mp hmSet
    have hmle : m ≤ X := Nat.le_of_lt_succ (Finset.mem_range.mp hmRange)
    have hple : p ≤ X.sqrt := Nat.le_sqrt'.mpr (by rwa [← he])
    exact ⟨p, Nat.mem_primesLE.mpr ⟨hple, hp⟩, he.symm⟩

lemma pi_lower : ∀ᶠ x : ℝ in atTop,
    (Real.log 2/2)*(x/Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0 < Real.log 2/4 := div_pos hlog2 (by norm_num)
  have hs := Real.isLittleO_log_id_atTop.bound heps
  have hshift : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_id
  filter_upwards [hshift.eventually hs, eventually_ge_atTop (6 : ℝ)] with x hx h6
  have hxp2 : 0 < x+2 := by linarith
  have hlog0 : 0 ≤ Real.log (x+2) := (Real.log_pos (by linarith : 1 < x+2)).le
  change ‖Real.log (x+2)‖ ≤ (Real.log 2/4)*‖x+2‖ at hx
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hxp2.le] at hx
  have hnum : (Real.log 2/2)*x ≤ (x-1)*Real.log 2-Real.log (x+2) := by
    nlinarith [mul_nonneg (show 0 ≤ x-6 by linarith) hlog2.le]
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  calc
    (Real.log 2/2)*(x/Real.log x) = ((Real.log 2/2)*x)/Real.log x := by ring
    _ ≤ ((x-1)*Real.log 2-Real.log (x+2))/Real.log x := div_le_div_of_nonneg_right hnum hlog.le
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Chebyshev.pi_ge' (by linarith)

lemma count_bounds : ∀ᶠ X : ℕ in atTop,
    Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
    (countUpTo (Set.range primeSquare) X : ℝ) ≤
      (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X) := by
  have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ)) (by norm_num)
  filter_upwards [hsqrt.eventually pi_lower, hsqrt.eventually hu, eventually_ge_atTop (2 : ℕ)] with X hl hu hX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlog : Real.log (Real.sqrt (X : ℝ)) = Real.log (X : ℝ)/2 := Real.log_sqrt (Nat.cast_nonneg X)
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hl hu
  simp_rw [square_count]
  constructor
  · calc
      Real.log 2 * (Real.sqrt X / Real.log X) =
          (Real.log 2/2)*(Real.sqrt X / Real.log (Real.sqrt X)) := by
        rw [hlog]
        field_simp [hlogX.ne']
        <;> ring
      _ ≤ (X.sqrt.primeCounting : ℝ) := hl
  · calc
      (X.sqrt.primeCounting : ℝ) ≤ (Real.log 4+1)*Real.sqrt X/Real.log (Real.sqrt X) := hu
      _ = (2*(Real.log 4+1))*(Real.sqrt X/Real.log X) := by
        rw [hlog]
        field_simp [hlogX.ne']
        <;> ring

lemma whole :
    (∀ S : Set ℕ, (∃ f, ProtoPrime S f) ↔
      ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac) ∧
    ProtoPrime squaresAndSuccessors primeSquare ∧
    (∀ p : ℕ, p.Prime → (p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n^2+1)) ∧
    (∀ X : ℕ, countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting) ∧
    (∀ᶠ X : ℕ in atTop,
      Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
      (countUpTo (Set.range primeSquare) X : ℝ) ≤
        (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X)) :=
  ⟨proto_iff, square_proto, prime_membership, square_count, count_bounds⟩

end ProtoProof

theorem OMA.solution : type_of% @OMA.S_mo_401809.main := ProtoProof.whole
