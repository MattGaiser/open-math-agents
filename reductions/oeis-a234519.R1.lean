import OMAStatements.S_oeis_a234519

/-!
Bound the radical of the larger divisor sum in an ordered collision, then split
according to whether its non-exceptional prime support exceeds 701 or 2000.
-/
namespace OMA.R_oeis_a234519_R1
open Finset OMA.S_oeis_a234519

def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 ∧
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 6 ∧
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 10 ∧
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ∉ [1363,1457,1537,1541,1547,1615,1633,1649,1709,1717,1729,1751,1771,1807,1885,1903,1955,2001,2015,2035,2091,2093,2109,2139,2145,2149,2193,2219,2301,2315,2343,2345,2379,2397,2409,2415,2485,2607,2631,2667,2751,2985,3045,3255,4558,4958,5146,5162,5254,5842,5966,6154,6494,6578,6638,6838,6902,6994,7046,7378,7462,7826,8162,8170,8510,8554,8930,9010,9058,9490,10270,10578,10870,10974,11562,11658,12354,13090,13370,14178,14478,14586,14630,16302,16374,16386,16458,17710,18354,19734,20202,20706,21390,21714,22134,23370,23970,24486,24510,26790,27690,29010,29370,29730,41370,41790,43890,46410,51870,53130,62790] ∧
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False)

def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ∉ [1363,1457,1537,1541,1547,1615,1633,1649,1709,1717,1729,1751,1771,1807,1885,1903,1955,2001,2015,2035,2091,2093,2109,2139,2145,2149,2193,2219,2301,2315,2343,2345,2379,2397,2409,2415,2485,2607,2631,2667,2751,2985,3045,3255,4558,4958,5146,5162,5254,5842,5966,6154,6494,6578,6638,6838,6902,6994,7046,7378,7462,7826,8162,8170,8510,8554,8930,9010,9058,9490,10270,10578,10870,10974,11562,11658,12354,13090,13370,14178,14478,14586,14630,16302,16374,16386,16458,17710,18354,19734,20202,20706,21390,21714,22134,23370,23970,24486,24510,26790,27690,29010,29370,29730,41370,41790,43890,46410,51870,53130,62790] →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 6 →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ≠ 10 →
    (∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      p ≤ 701 ∨ p = 65537) → False

def H3 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ∉ [1363,1457,1537,1541,1547,1615,1633,1649,1709,1717,1729,1751,1771,1807,1885,1903,1955,2001,2015,2035,2091,2093,2109,2139,2145,2149,2193,2219,2301,2315,2343,2345,2379,2397,2409,2415,2485,2607,2631,2667,2751,2985,3045,3255,4558,4958,5146,5162,5254,5842,5966,6154,6494,6578,6638,6838,6902,6994,7046,7378,7462,7826,8162,8170,8510,8554,8930,9010,9058,9490,10270,10578,10870,10974,11562,11658,12354,13090,13370,14178,14478,14586,14630,16302,16374,16386,16458,17710,18354,19734,20202,20706,21390,21714,22134,23370,23970,24486,24510,26790,27690,29010,29370,29730,41370,41790,43890,46410,51870,53130,62790] →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    ((∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
       p ≤ 2000 ∨ p = 65537) ∧
      ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
       701 < p ∧ p ≠ 65537) → False

def H4 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n → k m = k n →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) < 131072 →
    (∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p) ∉ [1363,1457,1537,1541,1547,1615,1633,1649,1709,1717,1729,1751,1771,1807,1885,1903,1955,2001,2015,2035,2091,2093,2109,2139,2145,2149,2193,2219,2301,2315,2343,2345,2379,2397,2409,2415,2485,2607,2631,2667,2751,2985,3045,3255,4558,4958,5146,5162,5254,5842,5966,6154,6494,6578,6638,6838,6902,6994,7046,7378,7462,7826,8162,8170,8510,8554,8930,9010,9058,9490,10270,10578,10870,10974,11562,11658,12354,13090,13370,14178,14478,14586,14630,16302,16374,16386,16458,17710,18354,19734,20202,20706,21390,21714,22134,23370,23970,24486,24510,26790,27690,29010,29370,29730,41370,41790,43890,46410,51870,53130,62790] →
    (let R := ∏ p ∈ (ArithmeticFunction.sigma 1 n).primeFactors, p
      ∀ ps : List ℕ, 4 ≤ R → Squarefree R → ps.Perm R.primeFactorsList →
        3 ≤ ps.getLastD 0 → (∀ p ∈ R.primeFactorsList, p ≤ ps.getLastD 0) →
        (let P := ps.getLastD 0
         let A := 8*(P+1)*(1+3*P)^ps.length
         let b := Nat.log2 A+1
         let phi := ps.foldl (fun v p => v*(p-1)) 1
         if R%2=1 then decide (R^2*125 > 54*(7*b)^3)
         else decide (R < 12*phi ∧ R^2*125*(12*phi-R)^10 > 216*(7*b)^3*(10*phi)^10)) = true → False) →
    (∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
      2000 < p ∧ p ≠ 65537) → False

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a234519.main := by
  intro h1 h2 h3 h4
  have no_ordered : ∀ m n : ℕ, 0 < m → m < n → k m = k n → False := by
    intro m n hm hmn heq
    obtain ⟨hb, h6, h10, hextra, hscan⟩ := h1 m n hm hmn heq
    by_cases hlarge : ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
        2000 < p ∧ p ≠ 65537
    · exact h4 m n hm hmn heq hb hextra hscan hlarge
    · have hsmall : ∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
          p ≤ 2000 ∨ p = 65537 := by
        intro p hp
        by_cases hle : p ≤ 2000
        · exact Or.inl hle
        · by_cases heq : p = 65537
          · exact Or.inr heq
          · exact False.elim (hlarge ⟨p, hp, by omega, heq⟩)
      by_cases hmid : ∃ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
          701 < p ∧ p ≠ 65537
      · exact h3 m n hm hmn heq hb hextra hscan ⟨hsmall, hmid⟩
      · have htiny : ∀ p ∈ (∏ q ∈ (ArithmeticFunction.sigma 1 n).primeFactors, q).primeFactors,
            p ≤ 701 ∨ p = 65537 := by
          intro p hp
          by_cases hle : p ≤ 701
          · exact Or.inl hle
          · by_cases heq : p = 65537
            · exact Or.inr heq
            · exact False.elim (hmid ⟨p, hp, by omega, heq⟩)
        exact h2 m n hm hmn heq hb hextra hscan h6 h10 htiny
  intro m n hm hn heq
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (no_ordered m n hm h heq)
  · exact h
  · exact False.elim (no_ordered n m hn h heq.symm)

end OMA.R_oeis_a234519_R1
