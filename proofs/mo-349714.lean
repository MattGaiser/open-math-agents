import OMAStatements.S_mo_349714
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace D8Residual

universe d8r

variable (G : Type d8r) [Group G]

def residual : Subgroup G where
  carrier := {x | ∀ (K : Type d8r) (g : Group K),
    letI := g
    Finite K → Group.IsNilpotent K → ∀ f : G →* K, f x = 1}
  one_mem' := by
    intro K g
    letI := g
    intro hfin hnil f
    exact f.map_one
  mul_mem' := by
    intro x y hx hy K g
    letI := g
    intro hfin hnil f
    rw [f.map_mul, hx K g hfin hnil f, hy K g hfin hnil f, one_mul]
  inv_mem' := by
    intro x hx K g
    letI := g
    intro hfin hnil f
    rw [f.map_inv, hx K g hfin hnil f, inv_one]

variable {G}

lemma residual_map {H : Type d8r} [Group H] (f : G →* H) {x : G} (hx : x ∈ residual G) :
    f x ∈ residual H := by
  intro K g
  letI := g
  intro hfin hnil q
  exact hx K g hfin hnil (q.comp f)

def chain (G : Type d8r) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 => (residual (chain G k)).map (chain G k).subtype

lemma successor_le (k : ℕ) : chain G (k + 1) ≤ chain G k := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  exact y.property

lemma mem_successor (k : ℕ) (x : chain G k) :
    (x : G) ∈ chain G (k + 1) ↔ x ∈ residual (chain G k) := by
  constructor
  · intro hx
    obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp hx
    have hyx : y = x := Subtype.ext heq
    simpa only [hyx] using hy
  · intro hx
    exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩

lemma chain_map {H : Type d8r} [Group H] (f : G →* H) :
    ∀ k, ∀ x ∈ chain G k, f x ∈ chain H k := by
  intro k
  induction k with
  | zero => intro x hx; trivial
  | succ k ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      let fC : chain G k →* chain H k :=
        { toFun := fun z => ⟨f z, ih z z.property⟩
          map_one' := by ext; simp
          map_mul' := by intro z w; ext; simp }
      exact Subgroup.mem_map.mpr ⟨fC y, residual_map fC hy, rfl⟩

lemma chain_characteristic (k : ℕ) : (chain G k).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  exact chain_map e.toMonoidHom k x hx

lemma subgroup_successor (k : ℕ) :
    (chain G (k + 1)).subgroupOf (chain G k) = residual (chain G k) := by
  ext x
  exact mem_successor k x

lemma residual_characteristic : (residual G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  exact residual_map e.toMonoidHom hx

lemma residual_normal : (residual G).Normal := by
  letI := residual_characteristic (G := G)
  infer_instance

lemma residual_factor (k : ℕ) :
    OMA.S_mo_349714.ResiduallyFiniteNilpotentFactor (chain G k) (chain G (k + 1)) := by
  refine ⟨successor_le k, ?_, ?_⟩
  · rw [subgroup_successor]
    exact residual_normal
  · intro a ha
    have hna : a ∉ residual (chain G k) := by
      intro h
      exact ha ((mem_successor k a).mpr h)
    change ¬ (∀ (K : Type d8r) (g : Group K), letI := g
      Finite K → Group.IsNilpotent K → ∀ f : chain G k →* K, f a = 1) at hna
    push_neg at hna
    obtain ⟨K, g, hfin, hnil, f, hne⟩ := hna
    refine ⟨K, g, hfin, hnil, f, ?_, hne⟩
    intro x hx
    change f x = 1
    rw [subgroup_successor] at hx
    exact hx K g hfin hnil f

lemma chain_into_series {Q : Type d8r} [Group Q] (f : G →* Q)
    (h : ℕ) (D : ℕ → Subgroup Q) (h0 : D 0 = ⊤)
    (hstep : ∀ i < h, OMA.S_mo_349714.FiniteNilpotentFactor (D i) (D (i + 1))) :
    ∀ i, i ≤ h → ∀ x ∈ chain G i, f x ∈ D i := by
  intro i
  induction i with
  | zero => intro hi x hx; rw [h0]; trivial
  | succ i ih =>
      intro hi x hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      rcases hstep i (by omega) with ⟨hle, hN, hprops⟩
      letI := hN
      letI := hprops.1
      letI := hprops.2
      let q : chain G i →* D i :=
        { toFun := fun z => ⟨f z, ih (by omega) z z.property⟩
          map_one' := by ext; simp
          map_mul' := by intro z w; ext; simp }
      let K := D i ⧸ (D (i + 1)).subgroupOf (D i)
      let phi : chain G i →* K := (QuotientGroup.mk' ((D (i + 1)).subgroupOf (D i))).comp q
      have heq : phi y = 1 := hy K inferInstance inferInstance inferInstance phi
      exact (QuotientGroup.eq_one_iff (q y)).mp heq

lemma chain_last (h : ℕ) (hr : OMA.S_mo_349714.ResiduallyFiniteSolvable G)
    (hq : ∀ (N : Subgroup G) (hN : N.Normal), letI := hN
      Finite (G ⧸ N) → IsSolvable (G ⧸ N) ∧ OMA.S_mo_349714.HasFittingSeries (G ⧸ N) h) :
    chain G h = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 1
  by_contra hne
  obtain ⟨N, hN, hprops⟩ := hr x hne
  letI := hN
  letI := hprops.1
  obtain ⟨D, h0, hh, hnormal, hstep⟩ := (hq N hN hprops.1).2
  have hmem := chain_into_series (QuotientGroup.mk' N) h D h0 hstep h (le_refl h) x hx
  rw [hh] at hmem
  have heq : (x : G ⧸ N) = 1 := Subgroup.mem_bot.mp hmem
  exact hprops.2.2 ((QuotientGroup.eq_one_iff x).mp heq)

lemma whole : ∀ (G : Type d8r) [Group G] (h : ℕ), 0 < h →
    OMA.S_mo_349714.ResiduallyFiniteSolvable G →
    (∀ (N : Subgroup G) (normal : N.Normal), letI := normal
      Finite (G ⧸ N) → IsSolvable (G ⧸ N) ∧ OMA.S_mo_349714.HasFittingSeries (G ⧸ N) h) →
    ∃ C : ℕ → Subgroup G, C 0 = ⊤ ∧ C h = ⊥ ∧
      (∀ i ≤ h, (C i).Characteristic) ∧
      ∀ i < h, OMA.S_mo_349714.ResiduallyFiniteNilpotentFactor (C i) (C (i + 1)) := by
  intro G hG h hh hr hq
  exact ⟨chain G, rfl, chain_last h hr hq, fun i hi => chain_characteristic i,
    fun i hi => residual_factor i⟩

end D8Residual


theorem OMA.solution : type_of% @OMA.S_mo_349714.main := by
  exact D8Residual.whole
