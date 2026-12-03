import OMAStatements.S_mo_511709

universe u

open Polynomial Module
open scoped IntermediateField
namespace D8Special

def TwoSpecial (K : Type u) [Field K] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
    ∃ n : ℕ, Module.finrank K L = 2 ^ n

lemma irreducible_odd_linear {K : Type u} [Field K] (hK : TwoSpecial K)
    {P : K[X]} (hP : Irreducible P) (ho : Odd P.natDegree) : P.natDegree = 1 := by
  letI : Fact (Irreducible P) := ⟨hP⟩
  letI : FiniteDimensional K (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hP.ne_zero).basis
  obtain ⟨n, hn⟩ := hK (AdjoinRoot P)
  have hd : Module.finrank K (AdjoinRoot P) = P.natDegree :=
    finrank_quotient_span_eq_natDegree
  rw [hd] at hn
  cases n with
  | zero => simpa using hn
  | succ n =>
    rw [hn, pow_succ, Nat.odd_iff] at ho
    omega

lemma odd_roots {K : Type u} [Field K] (hK : TwoSpecial K)
    (P : K[X]) (ho : Odd P.natDegree) : ∃ x : K, P.IsRoot x := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simpa using ho
  | unit P hP =>
    rw [Polynomial.natDegree_eq_zero_of_isUnit hP] at ho
    simpa using ho
  | mul A I ha hi ih =>
    have hd := Polynomial.natDegree_mul hi.ne_zero ha
    by_cases hio : Odd I.natDegree
    · have hi1 := irreducible_odd_linear hK hi hio
      obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hi.ne_zero, hi1]; rfl)
      exact ⟨x, by simpa only [Polynomial.IsRoot, Polynomial.eval_mul, hx.eq_zero, zero_mul]⟩
    · have hao : Odd A.natDegree := by
        rw [hd, Nat.odd_iff] at ho
        rw [Nat.odd_iff] at hio ⊢
        omega
      obtain ⟨x, hx⟩ := ih hao
      exact ⟨x, by simpa only [Polynomial.IsRoot, Polynomial.eval_mul, hx.eq_zero, mul_zero]⟩

lemma all_power_roots {K : Type u} [Field K] [PerfectRing K 2]
    (hodd : ∀ P : K[X], Odd P.natDegree → ∃ x : K, P.IsRoot x)
    (n : ℕ) (hn : n ≠ 0) (a : K) : ∃ x : K, x ^ n = a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      have hk0 : k ≠ 0 := by omega
      have hkn : k < n := by omega
      obtain ⟨b, hb⟩ := ih k hkn hk0 a
      obtain ⟨x, hx⟩ := (PerfectRing.bijective_frobenius (R := K) (p := 2)).2 b
      refine ⟨x, ?_⟩
      have hnk : n = 2 * k := by omega
      change x ^ 2 = b at hx
      rw [hnk, pow_mul, hx, hb]
    · obtain ⟨x, hx⟩ := hodd (X ^ n - C a) (by simpa using ho)
      exact ⟨x, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hx)⟩

noncomputable def unitsRootable {K : Type u} [Field K] [PerfectRing K 2]
    (hodd : ∀ P : K[X], Odd P.natDegree → ∃ x : K, P.IsRoot x) : RootableBy Kˣ ℕ :=
  rootableByOfPowLeftSurj Kˣ ℕ (by
    intro n hn a
    obtain ⟨x, hx⟩ := all_power_roots hodd n hn (a : K)
    have hx0 : x ≠ 0 := by
      intro h
      have hz : (0 : K) = (a : K) := by simpa [h, hn] using hx
      exact a.ne_zero hz.symm
    refine ⟨Units.mk0 x hx0, ?_⟩
    apply Units.ext
    simpa using hx)

lemma twoSpecial_finite {K : Type u} [Field K] (hK : TwoSpecial K)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] : TwoSpecial L := by
  intro M _ _ _
  letI : Algebra K M := (algebraMap L M).comp (algebraMap K L) |>.toAlgebra
  letI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  letI : FiniteDimensional K M := FiniteDimensional.trans K L M
  obtain ⟨n, hn⟩ := hK M
  have hd : Module.finrank L M ∣ 2 ^ n := by
    rw [← hn, ← Module.finrank_mul_finrank K L M]
    exact dvd_mul_left _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩


section MaximalAvoid
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]

lemma maximal_avoiding (a : Ω) (ha : a ∉ (⊥ : IntermediateField F Ω)) :
    ∃ K : IntermediateField F Ω, Maximal (fun K => a ∉ K) K := by
  classical
  obtain ⟨K, _, hK⟩ := zorn_le_nonempty₀
    {K : IntermediateField F Ω | a ∉ K} (by
      intro c hc hchain y hy
      letI : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
      intro hac
      have hsup : (↑(sSup c : IntermediateField F Ω) : Set Ω) =
          ⋃ K : c, (K.val : Set Ω) := by
        rw [sSup_eq_iSup']
        exact IntermediateField.coe_iSup_of_directed hchain.directedOn.directed_val
      rw [← SetLike.mem_coe, hsup, Set.mem_iUnion] at hac
      obtain ⟨⟨L, hL⟩, haL⟩ := hac
      exact hc hL haL) ⊥ ha
  exact ⟨K, hK⟩

lemma maximal_extension_bot {a : Ω} {K : IntermediateField F Ω}
    (hK : Maximal (fun K => a ∉ K) K) (E : IntermediateField K Ω)
    (haE : a ∉ E) : E = ⊥ := by
  have hle : K ≤ E.restrictScalars F := by
    intro x hx
    exact E.algebraMap_mem ⟨x, hx⟩
  have hback : E.restrictScalars F ≤ K := hK.2 haE hle
  apply le_antisymm ?_ bot_le
  intro x hx
  exact IntermediateField.mem_bot.mpr ⟨⟨x, hback hx⟩, rfl⟩

lemma maximal_perfect {a : Ω} {K : IntermediateField F Ω}
    (hK : Maximal (fun K => a ∉ K) K) (hsep : IsSeparable F a)
    [PerfectField Ω] : PerfectField K := by
  have haP : a ∉ perfectClosure K Ω := by
    intro hx
    have hi : a ∈ separableClosure K Ω ⊓ perfectClosure K Ω :=
      ⟨mem_separableClosure_iff.mpr (hsep.tower_top K), hx⟩
    rw [separableClosure_inf_perfectClosure] at hi
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hi
    exact hK.prop (hr ▸ r.property)
  exact perfectField_of_perfectClosure_eq_bot K Ω
    (maximal_extension_bot hK _ haP)

lemma quadratic_degree {a : Ω} (haI : IsIntegral F a)
    (hdegree : (minpoly F a).natDegree = 2) (K : IntermediateField F Ω)
    (haK : a ∉ K) : (minpoly K a).natDegree = 2 := by
  have hI : IsIntegral K a := haI.tower_top
  have hlow : 2 ≤ (minpoly K a).natDegree :=
    (minpoly.two_le_natDegree_iff hI).mpr (by
      rintro ⟨x, hx⟩
      exact haK (hx ▸ x.property))
  have hhigh : (minpoly K a).natDegree ≤ 2 := by
    calc
      _ ≤ ((minpoly F a).map (algebraMap F K)).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F K a)
          (Polynomial.map_ne_zero (minpoly.ne_zero haI))
      _ = 2 := by simpa only [Polynomial.natDegree_map] using hdegree
  omega

lemma maximal_odd_field_bot {a : Ω} {K : IntermediateField F Ω}
    (hK : Maximal (fun K => a ∉ K) K) (haI : IsIntegral F a)
    (hdegree : (minpoly F a).natDegree = 2) (E : IntermediateField K Ω)
    [FiniteDimensional K E] (ho : Odd (Module.finrank K E)) : E = ⊥ := by
  apply maximal_extension_bot hK E
  intro haE
  let z : E := ⟨a, haE⟩
  have hz : IsIntegral K z := IsIntegral.of_finite K z
  have hmin : (minpoly K z).natDegree = 2 := by
    rw [← minpoly.algHom_eq E.val E.val.injective z]
    exact quadratic_degree haI hdegree K hK.prop
  have hd : 2 ∣ Module.finrank K E := by
    haveI : Module.Free K (K⟮z⟯) := Module.Free.of_divisionRing _ _
    haveI : Module.Free (K⟮z⟯) E := Module.Free.of_divisionRing _ _
    rw [← hmin, ← IntermediateField.adjoin.finrank hz]
    exact Module.finrank_dvd_finrank_right K (K⟮z⟯) E
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
end MaximalAvoid

section FromMaximal
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
variable {a : Ω} {K : IntermediateField F Ω}

lemma maximal_odd_extension_one (hK : Maximal (fun K => a ∉ K) K)
    (haI : IsIntegral F a) (hdegree : (minpoly F a).natDegree = 2)
    (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (ho : Odd (Module.finrank K L)) : Module.finrank K L = 1 := by
  classical
  haveI : Module.IsTorsionFree K L := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree K Ω := DivisionSemiring.to_moduleIsTorsionFree
  let f : L →ₐ[K] Ω := IsAlgClosed.lift
  let E : IntermediateField K Ω := f.fieldRange
  let e : L ≃ₐ[K] E := f.equivFieldRange
  letI : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have hd : Module.finrank K L = Module.finrank K E := e.toLinearEquiv.finrank_eq
  have hE : E = ⊥ := maximal_odd_field_bot hK haI hdegree E (hd ▸ ho)
  rw [hd, hE]
  simp

end FromMaximal

lemma galois_two_power {K : Type u} [Field K]
    (hodd : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Odd (Module.finrank K L) → Module.finrank K L = 1)
    (N : Type u) [Field N] [Algebra K N] [FiniteDimensional K N] [IsGalois K N] :
    ∃ n : ℕ, Module.finrank K N = 2 ^ n := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Gal(N/K) := Classical.arbitrary _
  let E : IntermediateField K N := IntermediateField.fixedField (P : Subgroup Gal(N/K))
  have hindex : Module.finrank K E = (P : Subgroup Gal(N/K)).index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
  have ho : Odd (Module.finrank K E) := by
    rw [hindex, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp (hodd E ho)
  have hP : (P : Subgroup Gal(N/K)) = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField (P : Subgroup Gal(N/K))]
    change E.fixingSubgroup = ⊤
    rw [hE, IntermediateField.fixingSubgroup_bot]
  obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
  refine ⟨n, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank K N]
  simpa only [hP, Subgroup.card_top] using hn

lemma no_odd_implies_twoSpecial {K : Type u} [Field K] [PerfectField K]
    (hodd : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      Odd (Module.finrank K L) → Module.finrank K L = 1) : TwoSpecial K := by
  intro L _ _ _
  let Ω := AlgebraicClosure L
  letI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  let N := IntermediateField.normalClosure K L Ω
  obtain ⟨n, hn⟩ := galois_two_power hodd N
  have hd : Module.finrank K L ∣ 2 ^ n := by
    rw [← hn]
    exact Module.finrank_dvd_finrank_right K L N
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨r, hr⟩

section RatBase
variable (B : Type u) [Field B] [CharP B 2]

lemma ratfunc_quad_no_root (hB : ∀ c : B, c = 0 ∨ c = 1) (r : RatFunc B) : r ^ 2 + r + 1 ≠ 0 := by
  intro hr
  have hi : IsIntegral B[X] r := by
    refine ⟨(X ^ 2 + X + 1 : B[X][X]), ?_, ?_⟩
    · monicity!
    · simpa using hr
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hi
  have he : p ^ 2 + p + 1 = 0 := by
    apply RatFunc.algebraMap_injective B
    simpa only [map_add, map_pow, map_one, map_zero, hp] using hr
  have he' : p ^ 2 = -p - 1 := by linear_combination he
  have hdeg : 2 * p.natDegree ≤ p.natDegree := by
    calc
      _ = (p ^ 2).natDegree := (Polynomial.natDegree_pow p 2).symm
      _ = (-p - 1).natDegree := congrArg Polynomial.natDegree he'
      _ ≤ max (-p).natDegree (1 : B[X]).natDegree := Polynomial.natDegree_sub_le _ _
      _ = p.natDegree := by simp
  have hd : p.natDegree = 0 := by omega
  have hpc : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  rcases hB (p.coeff 0) with hc | hc
  · have hzero : p = 0 := by simpa only [hc, C_0] using hpc
    simpa only [hzero, zero_pow (by decide : 2 ≠ 0), zero_add, one_ne_zero] using he
  · have hone : p = 1 := by simpa only [hc, C_1] using hpc
    simpa only [hone, one_pow, CharTwo.add_self_eq_zero, zero_add, one_ne_zero] using he

lemma ratfunc_quadratic_irreducible (hB : ∀ c : B, c = 0 ∨ c = 1) :
    Irreducible (X ^ 2 + X + 1 : (RatFunc B)[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X ^ 2 + X + 1 : (RatFunc B)[X]).natDegree = 2 := by compute_degree!
    simp [hd]
  · intro r hr
    exact ratfunc_quad_no_root B hB r (by simpa [Polynomial.IsRoot] using hr)

lemma ratfunc_quadratic_separable :
    (X ^ 2 + X + 1 : (RatFunc B)[X]).Separable := by
  rw [Polynomial.separable_def]
  have hd : Polynomial.derivative (X ^ 2 + X + 1 : (RatFunc B)[X]) = 1 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add,
      Polynomial.derivative_sq, CharTwo.two_eq_zero (R := RatFunc B)]
    simp
  rw [hd]
  exact isCoprime_one_right

lemma ratfunc_quadratic_element (hB : ∀ c : B, c = 0 ∨ c = 1) :
    ∃ a : AlgebraicClosure (RatFunc B),
      IsIntegral (RatFunc B) a ∧ IsSeparable (RatFunc B) a ∧
      (minpoly (RatFunc B) a).natDegree = 2 ∧
      a ∉ (⊥ : IntermediateField (RatFunc B) (AlgebraicClosure (RatFunc B))) := by
  let P : (RatFunc B)[X] := X ^ 2 + X + 1
  have hP : P.Monic := by dsimp [P]; monicity!
  have hd : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hirr : Irreducible P := ratfunc_quadratic_irreducible B hB
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc B)) P
    (by rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd]; norm_num)
  have hm : P = minpoly (RatFunc B) a := minpoly.eq_of_irreducible_of_monic hirr ha hP
  have hi : IsIntegral (RatFunc B) a := ⟨P, hP, ha⟩
  refine ⟨a, hi, ?_, ?_, ?_⟩
  · change (minpoly (RatFunc B) a).Separable
    rw [← hm]
    exact ratfunc_quadratic_separable B
  · rwa [← hm]
  · intro hb
    have hmin := (minpoly.natDegree_eq_one_iff.mpr (IntermediateField.mem_bot.mp hb))
    rw [← hm, hd] at hmin
    omega
end RatBase

lemma ratfunc_power_ne_one (B : Type u) [Field B] {n : ℕ} (hn : 0 < n) :
    (RatFunc.X : RatFunc B) ^ n ≠ 1 := by
  intro he
  have hpoly : (X ^ n - 1 : B[X]) ≠ 0 := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    have hx : (X ^ n - 1 : B[X]).natDegree = n :=
      Polynomial.natDegree_X_pow_sub_C (r := 1)
    rw [hx, Polynomial.natDegree_zero] at hd
    omega
  exact RatFunc.transcendental_X (K := B)
    ⟨X ^ n - 1, hpoly, by simpa using sub_eq_zero.mpr he⟩

lemma algebraic_finite_power (B L : Type u) [Field B] [Finite B] [Field L]
    [Algebra B L] [Algebra.IsAlgebraic B L] (x : L) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  classical
  let E := B⟮x⟯
  letI : FiniteDimensional B E :=
    IntermediateField.adjoin.finiteDimensional ((Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  letI : Finite E := Module.finite_of_finite B
  let z : E := ⟨x, IntermediateField.mem_adjoin_simple_self B x⟩
  have hz : z ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite (Units.mk0 z hz)).exists_pow_eq_one
  refine ⟨n, hn, ?_⟩
  exact congrArg (fun a : Eˣ => ((a : E) : L)) he

lemma ratfunc_extension_not_algebraic_finite {B : Type u} [Field B]
    {L : Type u} [Field L] [Algebra (RatFunc B) L] :
    ¬ OMA.S_mo_511709.AlgebraicOverFiniteField L := by
  rintro ⟨E, hE, hfin, hAlg, hAlgebraic⟩
  letI := hE
  letI := hfin
  letI := hAlg
  letI := hAlgebraic
  let t : L := algebraMap (RatFunc B) L RatFunc.X
  have ht : t ≠ 0 := by
    intro h
    apply RatFunc.X_ne_zero (K := B)
    apply (algebraMap (RatFunc B) L).injective
    simpa only [map_zero] using h
  obtain ⟨n, hn, he⟩ := algebraic_finite_power E L t ht
  have hpow : (RatFunc.X : RatFunc B) ^ n = 1 := by
    apply (algebraMap (RatFunc B) L).injective
    simpa only [map_pow, map_one] using he
  exact ratfunc_power_ne_one B hn hpow

lemma char_two_not_real_closed (K : Type u) [Field K] [CharP K 2] : ¬ IsRealClosed K := by
  intro h
  letI := h
  exact IsSemireal.one_add_ne_zero (IsSumSq.one (R := K)) (CharTwo.add_self_eq_zero 1)

lemma condition_one (K : Type u) [Field K] [CharP K 2] [PerfectField K]
    (hK : TwoSpecial K) : OMA.S_mo_511709.DivisibleModuloTorsion K := by
  intro L _ _ _
  letI : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  letI : PerfectField L := Algebra.IsAlgebraic.perfectField K (L := L)
  letI : RootableBy Lˣ ℕ := unitsRootable (odd_roots (twoSpecial_finite hK L))
  exact ⟨inferInstance⟩

lemma whole_counterexample :
    ∃ (K : Type u) (hK : Field K), letI := hK;
      OMA.S_mo_511709.DivisibleModuloTorsion K ∧ ¬ OMA.S_mo_511709.ListedClass K := by
  classical
  let B := ULift.{u} (ZMod 2)
  have hB : ∀ c : B, c = 0 ∨ c = 1 := by
    have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    intro c
    rcases hz c.down with h | h
    · exact Or.inl (ULift.ext _ _ h)
    · exact Or.inr (ULift.ext _ _ h)
  let F := RatFunc B
  let Ω := AlgebraicClosure F
  obtain ⟨a, haI, haS, hadeg, hab⟩ := ratfunc_quadratic_element B hB
  obtain ⟨K, hK⟩ := maximal_avoiding a hab
  letI : PerfectField K := maximal_perfect hK haS
  have hs : TwoSpecial K := no_odd_implies_twoSpecial
    (maximal_odd_extension_one hK haI hadeg)
  refine ⟨K, inferInstance, condition_one K hs, ?_⟩
  rintro (hclosed | hreal | halg)
  · letI := hclosed
    obtain ⟨x, hx⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Ω)).2 a
    exact hK.prop (hx ▸ x.property)
  · exact char_two_not_real_closed K hreal
  · exact ratfunc_extension_not_algebraic_finite (B := B) halg

end D8Special

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511709.main) := by
  intro h
  obtain ⟨K, hK, hdiv, hnot⟩ := D8Special.whole_counterexample
  letI := hK
  exact hnot ((h K).2.mp hdiv)
