import OMAReductions.R_arxiv_2101_03537_R2

/-!
Permutation tests for the sparse ordered forest problem.
Credit: @bravehon8690 (R2 and matching idea, notes 2428725, 2428916),
@SirMacke (leaf lemma from R3, PR #367753).
-/
namespace OMA.R_arxiv_2101_03537_R2_H2_R1
open Finset OMA.S_arxiv_2101_03537
open scoped Classical BigOperators

/-- A nonempty finite set of vertices of a forest has a vertex with at most one neighbour in it. -/
lemma exists_leaf {V : Type*} [Fintype V] (H : SimpleGraph V) (hacy : H.IsAcyclic)
    (Q : Finset V) (hQ : Q.Nonempty) :
    ∃ l ∈ Q, ∀ u ∈ Q, ∀ v ∈ Q, H.Adj l u → H.Adj l v → u = v := by
  classical
  obtain ⟨q, hq⟩ := hQ
  let G0 := H.induce (Q : Set V)
  have hG0 : G0.IsAcyclic := hacy.induce _
  let C := G0.connectedComponentMk ⟨q, hq⟩
  have hT : C.toSimpleGraph.IsTree := ⟨C.connected_toSimpleGraph, hG0.induce C.supp⟩
  -- neighbours inside `Q` of a vertex of `C` belong to `C`
  have mem : ∀ (l : C) (u : V) (hu : u ∈ Q), H.Adj l.1.1 u → (⟨u, hu⟩ : (Q : Set V)) ∈ C.supp := by
    intro l u hu h
    have h1 : G0.Adj l.1 ⟨u, hu⟩ := h
    have h2 : G0.connectedComponentMk l.1 = C := l.2
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← h2]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h1).symm
  rcases subsingleton_or_nontrivial C with hs | hn
  · refine ⟨q, hq, fun u hu v hv h1 _ => ?_⟩
    have := hs.elim ⟨⟨q, hq⟩, rfl⟩ ⟨⟨u, hu⟩, mem ⟨⟨q, hq⟩, rfl⟩ u hu h1⟩
    exact absurd (congrArg (fun x : C => x.1.1) this) h1.ne
  · obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, _, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    refine ⟨l.1.1, l.1.2, fun u hu v hv h1 h2 => ?_⟩
    have e1 := hw ⟨⟨u, hu⟩, mem l u hu h1⟩ h1
    have e2 := hw ⟨⟨v, hv⟩, mem l v hv h2⟩ h2
    exact congrArg (fun x : C => x.1.1) (e1.trans e2.symm)
/-- Local matching step. Proved unconditionally below. -/
def H1 : Prop :=
  ∀ d r w : ℕ, 0 < r → (2*d+1)*r ≤ w →
    ∀ M : Fin w → Fin w → Prop,
      (∀ X Y : Finset (Fin w), r ≤ X.card → r ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, M x y) →
      ∃ P : Fin d → Equiv.Perm (Fin w), (∀ x, Function.Injective fun i => P i x) ∧
        ∀ i, (univ.filter fun x => ¬M x (P i x)).card ≤ (2*d+1)*r

/-- Remaining local construction. No forest or pattern avoidance assumption.
The two incident links have independent random indices but arbitrarily
coupled input labels. The density assumption is needed on every large box. -/
def H2 : Prop :=
  ∀ a b k : ℕ,
    let V := Fin a ⊕ Fin b
    let δ : ℚ := 1 / ((a:ℚ)+b+1)^2
    ∃ d K L : ℕ, k+2 ≤ d ∧ 2 ≤ K ∧ 0 < L ∧
    ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
      0 < t → L*t ≤ S.card → L*t ≤ T.card →
      (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
      (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
      (∀ X ⊆ S, ∀ Y ⊆ T, t ≤ X.card → t ≤ Y.card →
        ∃ (x : Fin d ↪ Fin m) (y : Fin d ↪ Fin n), (∀ i, x i ∈ X) ∧ (∀ j, y j ∈ Y) ∧
          δ < (𝔼 i, 𝔼 j, if G (x i) (y j) then (1:ℚ) else 0)) →
      ∃ (w h : ℕ) (r : Fin a → Fin w → Fin m) (s : Fin b → Fin w → Fin n)
        (Q : V → V → Bool → Fin h → Equiv.Perm (Fin w)),
        t ≤ w ∧ d ≤ h ∧ (∀ i, Function.Injective (r i)) ∧ (∀ j, Function.Injective (s j)) ∧
        (∀ u v, u ≠ v → ∀ c x, Function.Injective fun i => Q u v c i x) ∧
        (∀ i j, i < j → ∀ x y, r i x < r j y) ∧ (∀ i j, i < j → ∀ x y, s i x < s j y) ∧
        ∀ B : Bigraph a b,
        let P := fun u v => Q u v (decide ((underlyingGraph B).Adj u v))
        let f := Sum.elim (fun i x => Sum.inl (r i x) : Fin a → Fin w → Fin m ⊕ Fin n)
          (fun j x => Sum.inr (s j x))
        let E := fun u v x y => if (underlyingGraph B).Adj u v ↔
          (underlyingGraph G).Adj (f u x) (f v y) then (0:ℚ) else 1
        (∀ u v, u ≠ v → ∀ i, P v u i = (P u v i).symm) ∧
        (∀ u v, u ≠ v → (𝔼 i, 𝔼 x, E u v (P u v i x) x) ≤ δ) ∧
        (∀ u v, u ≠ v → ¬(underlyingGraph B).Adj u v → ∀ z q,
          z ≠ u → z ≠ v → q ≠ u → q ≠ v → ∀ σ τ : Equiv.Perm (Fin w),
          (𝔼 i, 𝔼 j, 𝔼 x, E u v (P u z i (σ x)) (P v q j (τ x))) ≤ δ)


section Averaging
variable {V I D : Type} [Fintype V] [Fintype I] [Fintype D] [Nonempty D]

lemma prod_mean {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← expect_product, univ_product_univ]

/- The endpoints have an extra invariant for arbitrary payoffs. It preserves
the freedom to average on the other side of a future nonedge. -/
set_option maxHeartbeats 900000 in
lemma ensemble (H : SimpleGraph V) (ha : H.IsAcyclic)
    (P : V → V → D → Equiv.Perm I) (E : V → V → I → I → ℚ) (δ : ℚ)
    (rev : ∀ u v, u ≠ v → ∀ d, P v u d = (P u v d).symm)
    (sym : ∀ u v x y, E u v x y = E v u y x)
    (one : ∀ u v, u ≠ v → (𝔼 d, 𝔼 x, E u v (P u v d x) x) ≤ δ)
    (two : ∀ u v, u ≠ v → ¬H.Adj u v → ∀ z w, z ≠ u → z ≠ v → w ≠ u → w ≠ v →
      ∀ σ τ : Equiv.Perm I, (𝔼 d, 𝔼 e, 𝔼 x, E u v (P u z d (σ x)) (P v w e (τ x))) ≤ δ)
    (Q : Finset V) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (f : A → V → Equiv.Perm I),
      ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v →
        (𝔼 a, 𝔼 x, E u v (f a u x) (f a v x)) ≤ δ ∧
        ∀ (F : I → I → ℚ) (c : ℚ),
          (∀ z ∈ Q, z ≠ u → ∀ σ τ : Equiv.Perm I,
            (𝔼 d, 𝔼 x, F (P u z d (σ x)) (τ x)) ≤ c) →
          (𝔼 a, 𝔼 x, F (f a u x) (f a v x)) ≤ c := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases hsmall : Q.card ≤ 1
    · exact ⟨Unit, inferInstance, inferInstance, fun _ _ => Equiv.refl _,
        fun _ hu _ hv h => (h (card_le_one.mp hsmall _ hu _ hv)).elim⟩
    obtain ⟨l,hl,leaf⟩ := exists_leaf H ha Q (card_pos.mp (by omega))
    let R := Q.erase l
    have pick : ∃ p ∈ R, ∀ v ∈ R, v ≠ p → ¬H.Adj l v := by
      by_cases h : ∃ p ∈ R, H.Adj l p
      · obtain ⟨p,hp,h⟩ := h
        exact ⟨p,hp,fun v hv hne he => hne (leaf v (mem_erase.mp hv).2 p
          (mem_erase.mp hp).2 he h)⟩
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < R.card by
        unfold R; rw [card_erase_of_mem hl]; omega)
      exact ⟨p,hp,fun v hv _ he => h ⟨v,hv,he⟩⟩
    obtain ⟨p,hp,other⟩ := pick
    have pl := (mem_erase.mp hp).1
    have sub : R ⊆ Q := erase_subset _ _
    obtain ⟨A,ia,na,f,hf⟩ := ih R (erase_ssubset hl)
    let g (b : D × A) (u : V) := if u = l then (f b.2 p).trans (P l p b.1) else f b.2 u
    have old (u) (hu : u ∈ R) (d : D) (a : A) : g (d,a) u = f a u := by
      simp [g, (mem_erase.mp hu).1]
    have new (d : D) (a : A) (x : I) : g (d,a) l x = P l p d (f a p x) := by simp [g]
    have loss (v) (hv : v ∈ R) :
        (𝔼 b, 𝔼 x, E l v (g b l x) (g b v x)) ≤ δ := by
      rw [prod_mean]
      simp only [new, old v hv]
      by_cases h : v = p
      · subst v
        rw [expect_comm]
        refine expect_le univ_nonempty fun a _ => le_trans ?_ (one l p pl.symm)
        apply expect_le_expect
        intro d _
        exact le_of_eq (Fintype.expect_equiv (f a p) _ _ fun _ => rfl)
      rw [expect_comm]
      simp_rw [expect_comm (univ : Finset D) (univ : Finset I)]
      simp_rw [sym l v]
      refine (hf v hv p hp h).2 (fun t y => 𝔼 d, E v l t (P l p d y)) δ ?_
      intro z hz zn σ τ
      simp_rw [expect_comm (univ : Finset I) (univ : Finset D)]
      exact two v l (mem_erase.mp hv).1 (fun e => other v hv h e.symm)
        z p zn (mem_erase.mp hz).1 (Ne.symm h) pl σ τ
    refine ⟨D × A, inferInstance, inferInstance, g, ?_⟩
    intro u hu v hv hne
    constructor
    · by_cases ul : u = l
      · subst u
        exact loss v (mem_erase.mpr ⟨hne.symm,hv⟩)
      by_cases vl : v = l
      · subst v
        simp_rw [sym u l]
        exact loss u (mem_erase.mpr ⟨ul,hu⟩)
      have ur : u ∈ R := mem_erase.mpr ⟨ul,hu⟩
      have vr : v ∈ R := mem_erase.mpr ⟨vl,hv⟩
      rw [prod_mean]
      simp only [old u ur, old v vr, Fintype.expect_const]
      exact (hf u ur v vr hne).1
    intro F c bound
    rw [prod_mean]
    by_cases ul : u = l
    · subst u
      have vr : v ∈ R := mem_erase.mpr ⟨hne.symm,hv⟩
      simp only [new, old v vr]
      rw [expect_comm]
      exact expect_le univ_nonempty fun a _ => bound p (sub hp) pl _ _
    have ur : u ∈ R := mem_erase.mpr ⟨ul,hu⟩
    simp only [old u ur]
    by_cases vl : v = l
    · subst v
      simp only [new]
      by_cases up : u = p
      · subst u
        rw [expect_comm]
        refine expect_le univ_nonempty fun a _ => le_trans ?_
          (bound l hl pl.symm (Equiv.refl _) (Equiv.refl _))
        apply expect_le_expect
        intro d _
        apply le_of_eq
        apply Fintype.expect_equiv ((f a p).trans (P l p d))
        intro x
        simp [rev l p pl.symm]
      refine expect_le univ_nonempty fun d _ =>
        (hf u ur p hp up).2 (fun x y => F x (P l p d y)) c ?_
      intro z hz zn σ τ
      exact bound z (sub hz) zn σ (τ.trans (P l p d))
    have vr : v ∈ R := mem_erase.mpr ⟨vl,hv⟩
    simp only [old v vr, Fintype.expect_const]
    exact (hf u ur v vr hne).2 F c (fun z hz => bound z (sub hz))

variable [Nonempty I]

lemma exact_labels (H : SimpleGraph V) (ha : H.IsAcyclic)
    (P : V → V → D → Equiv.Perm I) (E : V → V → I → I → ℚ) (δ : ℚ)
    (pos : 0 ≤ δ) (sm : (Fintype.card V : ℚ) * (Fintype.card V * δ) < 1)
    (diag : ∀ u x, E u u x x = 0)
    (bits : ∀ u v x y, E u v x y = 0 ∨ E u v x y = 1)
    (rev : ∀ u v, u ≠ v → ∀ d, P v u d = (P u v d).symm)
    (sym : ∀ u v x y, E u v x y = E v u y x)
    (one : ∀ u v, u ≠ v → (𝔼 d, 𝔼 x, E u v (P u v d x) x) ≤ δ)
    (two : ∀ u v, u ≠ v → ¬H.Adj u v → ∀ z w, z ≠ u → z ≠ v → w ≠ u → w ≠ v →
      ∀ σ τ : Equiv.Perm I, (𝔼 d, 𝔼 e, 𝔼 x, E u v (P u z d (σ x)) (P v w e (τ x))) ≤ δ) :
    ∃ f : V → I, ∀ u v, E u v (f u) (f v) = 0 := by
  obtain ⟨A,ia,na,f,hf⟩ := ensemble H ha P E δ rev sym one two univ
  have h : (𝔼 a, 𝔼 x, ∑ u, ∑ v, E u v (f a u x) (f a v x)) < 1 := by
    simp_rw [expect_sum_comm]
    apply lt_of_le_of_lt _ sm
    have ub : (∑ _ : V, ∑ _ : V, δ) = (Fintype.card V : ℚ) * (Fintype.card V * δ) := by simp
    rw [← ub]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases e : u = v
    · subst v
      simpa only [diag, expect_const_zero] using pos
    exact (hf u (mem_univ u) v (mem_univ v) e).1
  obtain ⟨a,_,ha'⟩ := exists_lt_of_expect_lt univ_nonempty h
  obtain ⟨x,_,hx⟩ := exists_lt_of_expect_lt univ_nonempty ha'
  let g := fun u => f a u x
  have nn (u v) : 0 ≤ E u v (g u) (g v) := by rcases bits u v (g u) (g v) with e|e <;> simp [e]
  refine ⟨g, fun u v => (bits _ _ _ _).resolve_right ?_⟩
  intro h1
  apply (not_le_of_gt hx)
  rw [← h1]
  exact (single_le_sum (fun w _ => nn u w) (mem_univ v)).trans
    (single_le_sum (fun z _ => sum_nonneg fun w _ => nn z w) (mem_univ u))

end Averaging


/-- Previous permutations rule out at most 2k partners per swap. -/
lemma blockers {w k : ℕ} (P : Fin k → Equiv.Perm (Fin w))
    (f : Equiv.Perm (Fin w)) (A : Finset (Fin w)) :
    ∃ B : Finset (Fin w), B.card ≤ A.card * (2*k) ∧
      ∀ x ∈ A, ∀ y ∉ B, ∀ i, f y ≠ P i x ∧ f x ≠ P i y := by
  let C x := (univ.image fun i => f.symm (P i x)) ∪ (univ.image fun i => (P i).symm (f x))
  refine ⟨A.biUnion C, card_biUnion_le.trans ?_, ?_⟩
  · have h (x) : (C x).card ≤ 2*k := by
      unfold C
      refine (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
    exact (sum_le_sum (fun x (_ : x ∈ A) => h x)).trans (by simp)
  · intro x hx y hy i
    constructor
    · intro e
      exact hy (mem_biUnion.mpr ⟨x,hx,mem_union_left _ (mem_image.mpr
        ⟨i,mem_univ _,by rw [← e, Equiv.symm_apply_apply]⟩)⟩)
    · intro e
      exact hy (mem_biUnion.mpr ⟨x,hx,mem_union_right _ (mem_image.mpr
        ⟨i,mem_univ _,by rw [e, Equiv.symm_apply_apply]⟩)⟩)

lemma free_perm {w k : ℕ} (P : Fin k → Equiv.Perm (Fin w)) (hw : 2*k < w) :
    ∃ f : Equiv.Perm (Fin w), ∀ x i, f x ≠ P i x := by
  let bad (f : Equiv.Perm (Fin w)) := univ.filter fun x => ∃ i, f x = P i x
  obtain ⟨f,_,hf⟩ := exists_min_image univ (fun f => (bad f).card) univ_nonempty
  refine ⟨f, fun x i hi => ?_⟩
  obtain ⟨B,hB,h⟩ := blockers P f {x}
  have b : B.card < (univ : Finset (Fin w)).card := by
    simpa using
      ((by simpa using hB : B.card ≤ 2*k).trans_lt hw)
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card b
  have good := h x (mem_singleton_self _) y hy
  let g := (Equiv.swap x y).trans f
  have gx : g x = f y := by simp [g]
  have gy : g y = f x := by simp [g]
  have xn : x ∉ bad g := by
    intro hx
    obtain ⟨j,hj⟩ := (mem_filter.mp hx).2
    exact (good j).1 (gx.symm.trans hj)
  have sub : bad g ⊆ bad f := by
    intro z hz
    obtain ⟨j,hj⟩ := (mem_filter.mp hz).2
    have zx : z ≠ x := by rintro rfl; exact xn hz
    have zy : z ≠ y := by rintro rfl; exact (good j).2 (gy.symm.trans hj)
    exact mem_filter.mpr ⟨mem_univ _,j,by simpa [g, Equiv.swap_apply_of_ne_of_ne zx zy] using hj⟩
  exact (not_lt_of_ge (hf g (mem_univ _))) (card_lt_card
    ((ssubset_iff_of_subset sub).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,i,hi⟩,xn⟩))

lemma next_perm {w k r : ℕ} (P : Fin k → Equiv.Perm (Fin w))
    (hw : 2*k < w) (M : Fin w → Fin w → Prop)
    (rich : ∀ X Y : Finset (Fin w), r ≤ X.card → r ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, M x y) :
    ∃ f : Equiv.Perm (Fin w), (∀ x i, f x ≠ P i x) ∧
      (univ.filter fun x => ¬ M x (f x)).card ≤ (2*k+1)*r := by
  let U := univ.filter fun f : Equiv.Perm (Fin w) => ∀ x i, f x ≠ P i x
  let bad (f : Equiv.Perm (Fin w)) := univ.filter fun x => ¬M x (f x)
  obtain ⟨f,hf⟩ := free_perm P hw
  obtain ⟨g,hg,opt⟩ := exists_min_image U (fun g => (bad g).card)
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  refine ⟨g,(mem_filter.mp hg).2,?_⟩
  change (bad g).card ≤ _
  by_contra! h
  rw [add_mul, one_mul, mul_comm (2*k)] at h
  obtain ⟨X,hX,size⟩ := exists_subset_card_eq (show r ≤ (bad g).card by omega)
  obtain ⟨B,hB,sw⟩ := blockers P g X
  rw [size] at hB
  let Y := bad g \ B
  have yl : r ≤ Y.card := by
    refine le_trans ?_ (le_card_sdiff B (bad g))
    omega
  obtain ⟨x,hx,_,himg,hit⟩ := rich X (Y.image g) size.ge
    (by rw [card_image_of_injective _ g.injective]; exact yl)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp himg
  have good := sw x hx y (mem_sdiff.mp hy).2
  let q := (Equiv.swap x y).trans g
  have qx : q x = g y := by simp [q]
  have qy : q y = g x := by simp [q]
  have hq : q ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,fun z i => ?_⟩
    by_cases zx : z = x
    · rw [zx,qx]; exact (good i).1
    by_cases zy : z = y
    · rw [zy,qy]; exact (good i).2
    simpa [q, Equiv.swap_apply_of_ne_of_ne zx zy] using (mem_filter.mp hg).2 z i
  have xn : x ∉ bad q := fun hh => (mem_filter.mp hh).2 (by rwa [qx])
  have sub : bad q ⊆ bad g := by
    intro z hz
    by_cases zx : z = x
    · exact zx.symm ▸ hX hx
    by_cases zy : z = y
    · exact zy.symm ▸ (mem_sdiff.mp hy).1
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [q,Equiv.swap_apply_of_ne_of_ne zx zy] using (mem_filter.mp hz).2
  exact (not_lt_of_ge (opt q hq)) (card_lt_card
    ((ssubset_iff_of_subset sub).mpr ⟨x,hX hx,xn⟩))

theorem H1_holds : H1 := by
  intro d r w hr hw M rich
  induction d with
  | zero => exact ⟨Fin.elim0, fun _ => Function.injective_of_subsingleton _, fun i => Fin.elim0 i⟩
  | succ d ih =>
    have step : (2*d+1)*r ≤ (2*(d+1)+1)*r := Nat.mul_le_mul_right r (by omega)
    obtain ⟨P,hP,hE⟩ := ih (step.trans hw)
    have lt : 2*d < w := lt_of_lt_of_le (by omega : 2*d < 2*d+1)
      ((Nat.le_mul_of_pos_right _ hr).trans (step.trans hw))
    obtain ⟨f,hf,hb⟩ := next_perm P lt M rich
    refine ⟨Fin.cons f P, ?_, ?_⟩
    · intro x i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact (hf x _ h).elim
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact (hf x _ h.symm).elim
      · simp only [Fin.cons_succ] at h
        exact congrArg Fin.succ (hP x h)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hb.trans step
      | succ j => simpa using (hE j).trans step


/-- Build both orientations at once by taking inverses. -/
lemma orient {V I D : Type} [Fintype V] [Fintype I] [Fintype D]
    (E : V → V → I → I → ℚ) (δ : ℚ)
    (sym : ∀ u v x y, E u v x y = E v u y x)
    (raw : ∀ u v, ∃ P : D → Equiv.Perm I, (∀ x, Function.Injective fun i => P i x) ∧
      (𝔼 i, 𝔼 x, E u v (P i x) x) ≤ δ) :
    ∃ P : V → V → D → Equiv.Perm I,
      (∀ u v x, Function.Injective fun i => P u v i x) ∧
      (∀ u v, u ≠ v → ∀ i, P v u i = (P u v i).symm) ∧
      (∀ u v, u ≠ v → (𝔼 i, 𝔼 x, E u v (P u v i x) x) ≤ δ) := by
  choose Q inj bnd using raw
  let e := Fintype.equivFin V
  let P (u v : V) (i : D) := if e u < e v then Q u v i else (Q v u i).symm
  refine ⟨P, ?_, ?_, ?_⟩
  · intro u v x i j hij
    by_cases h : e u < e v
    · exact inj u v x (by simpa [P,h] using hij)
    simp only [P, if_neg h] at hij
    exact inj v u ((Q v u i).symm x) (by
      simp only [Equiv.apply_symm_apply]
      rw [hij, Equiv.apply_symm_apply])
  · intro u v h i
    rcases lt_or_gt_of_ne (e.injective.ne h) with l|l <;> simp [P,l,not_lt.mpr l.le]
  · intro u v _
    by_cases h : e u < e v
    · simpa [P,h] using bnd u v
    refine le_trans ?_ (bnd v u)
    apply expect_le_expect
    intro i _
    apply le_of_eq
    apply Fintype.expect_equiv (Q v u i).symm
    intro x
    simp [P,h,sym u v]

/-- No restrictions on the cycles of the host. A density test in small squares
suffices because each random choice is injective in its matching index. -/
lemma thin_labels {V : Type} [Fintype V] (H : SimpleGraph V) (ha : H.IsAcyclic)
    (mat : H1) (d r w : ℕ) (hd : 0 < d) (hr : 0 < r) (hw : 0 < w)
    (δ : ℚ) (pos : 0 ≤ δ) (sm : (Fintype.card V : ℚ) * (Fintype.card V * δ) < 1)
    (scale : (((2*d+1)*r : ℕ) : ℚ) ≤ δ * w)
    (E : V → V → Fin w → Fin w → ℚ)
    (diag : ∀ u x, E u u x x = 0)
    (bits : ∀ u v x y, E u v x y = 0 ∨ E u v x y = 1)
    (sym : ∀ u v x y, E u v x y = E v u y x)
    (size : (2*d+1)*r ≤ w)
    (rich : ∀ u v, ∀ X Y : Finset (Fin w), r ≤ X.card → r ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, E u v x y = 0)
    (thin : ∀ u v, ¬H.Adj u v → ∀ x y : Fin d ↪ Fin w,
      (𝔼 i, 𝔼 j, E u v (x i) (y j)) ≤ δ) :
    ∃ f : V → Fin w, ∀ u v, E u v (f u) (f v) = 0 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero w := ⟨hw.ne'⟩
  have raw (u v) : ∃ P : Fin d → Equiv.Perm (Fin w),
      (∀ x, Function.Injective fun i => P i x) ∧ (𝔼 i, 𝔼 x, E u v (P i x) x) ≤ δ := by
    obtain ⟨P,hP,b⟩ := mat d r w hr size (fun x y => E u v y x = 0) (by
      intro X Y hx hy
      obtain ⟨y,hy',x,hx',e⟩ := rich u v Y X hy hx
      exact ⟨x,hx',y,hy',e⟩)
    refine ⟨P,hP,expect_le univ_nonempty fun i _ => ?_⟩
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
    refine le_trans ?_ scale
    have eq : (∑ x, E u v (P i x) x) =
        ∑ x, if ¬E u v (P i x) x = 0 then (1:ℚ) else 0 := by
      apply sum_congr rfl
      intro x _
      rcases bits u v (P i x) x with e|e <;> simp [e]
    rw [eq, sum_boole]
    exact_mod_cast b i
  obtain ⟨P,inj,rev,one⟩ := orient E δ sym raw
  apply exact_labels H ha P E δ pos sm diag bits rev sym one
  intro u v _ hn z q _ _ _ _ σ τ
  simp_rw [expect_comm (univ : Finset (Fin d)) (univ : Finset (Fin w))]
  exact expect_le univ_nonempty fun x _ => thin u v hn
    ⟨_,inj u z (σ x)⟩ ⟨_,inj v q (τ x)⟩


lemma intervals {m : ℕ} (S : Finset (Fin m)) (a w : ℕ) (h : a*w ≤ S.card) :
    ∃ r : Fin a → Fin w → Fin m, (∀ i, Function.Injective (r i)) ∧
      (∀ i x, r i x ∈ S) ∧ (∀ i j, i < j → ∀ x y, r i x < r j y) := by
  let e := S.orderEmbOfFin rfl
  let k (i : Fin a) (x : Fin w) : Fin S.card := ⟨i.val*w+x.val, by
    have hi := Nat.mul_le_mul_right w i.isLt
    rw [Nat.succ_mul] at hi
    omega⟩
  refine ⟨fun i x => e (k i x),?_,fun i x => S.orderEmbOfFin_mem rfl _,?_⟩
  · intro i x y he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.injective he)))
  · intro i j hij x y
    apply e.strictMono
    change i.val*w+x.val < j.val*w+y.val
    have hij' := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from hij)
    rw [Nat.succ_mul] at hij'
    omega

lemma lr {a b : ℕ} (H : Bigraph a b) (i : Fin a) (j : Fin b) :
    (underlyingGraph H).Adj (.inl i) (.inr j) ↔ H i j = true := by
  simp [underlyingGraph, SimpleGraph.fromRel]

lemma symmetry {a b m n : ℕ} (H : Bigraph a b) (G : Bigraph m n)
    {I : Type} (f : Fin a ⊕ Fin b → I → Fin m ⊕ Fin n) (u v) (x y : I) :
    (if (underlyingGraph H).Adj u v ↔ (underlyingGraph G).Adj (f u x) (f v y)
      then (0:ℚ) else 1) =
    (if (underlyingGraph H).Adj v u ↔ (underlyingGraph G).Adj (f v y) (f u x)
      then (0:ℚ) else 1) := by
  simp only [SimpleGraph.adj_comm (G := underlyingGraph H) (u := u) (v := v),
    SimpleGraph.adj_comm (G := underlyingGraph G) (u := f u x) (v := f v y)]

lemma budget (a b : ℕ) :
    (Fintype.card (Fin a ⊕ Fin b) : ℚ) *
      (Fintype.card (Fin a ⊕ Fin b) * (1 / ((a:ℚ)+b+1)^2)) < 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add,
    ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

lemma realize {a b m n w : ℕ} (B : Bigraph a b) (G : Bigraph m n)
    (r : Fin a → Fin w → Fin m) (s : Fin b → Fin w → Fin n)
    (ro : ∀ i j, i < j → ∀ x y, r i x < r j y)
    (so : ∀ i j, i < j → ∀ x y, s i x < s j y)
    (sol :
      let f := Sum.elim (fun i x => Sum.inl (r i x) : Fin a → Fin w → Fin m ⊕ Fin n)
        (fun j x => Sum.inr (s j x))
      ∃ p : Fin a ⊕ Fin b → Fin w, ∀ u v,
        (if (underlyingGraph B).Adj u v ↔ (underlyingGraph G).Adj (f u (p u)) (f v (p v))
          then (0:ℚ) else 1) = 0) : Contains G B := by
  obtain ⟨p,hp⟩ := sol
  refine ⟨fun i => r i (p (.inl i)),fun j => s j (p (.inr j)),
    fun _ _ h => ro _ _ h _ _,fun _ _ h => so _ _ h _ _,?_⟩
  intro i j
  have hh := hp (.inl i) (.inr j)
  apply Bool.eq_iff_iff.mpr
  simp only [Sum.elim_inl,Sum.elim_inr,lr] at hh
  split at hh
  · exact Iff.symm ‹_›
  · norm_num at hh

lemma select {α : Type} [DecidableEq α] {w d : ℕ} (r : Fin w → α) (ri : Function.Injective r)
    (X : Finset (Fin w)) (h : d ≤ X.card) :
    ∃ x : Fin d ↪ α, ∀ i, x i ∈ X.image r := by
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq h
  exact ⟨(U.orderEmbOfFin he).toEmbedding.trans ⟨r,ri⟩,
    fun i => mem_image_of_mem r (hu (U.orderEmbOfFin_mem he i))⟩

/- A clean rectangle alone suffices, irrespective of both maximum degrees.
All positions are chosen from prescribed ordered intervals in that rectangle. -/
set_option maxHeartbeats 900000 in
lemma clean_square {a b m n d t w : ℕ} (B : Bigraph a b) (ha : (underlyingGraph B).IsAcyclic)
    (G : Bigraph m n) (X : Finset (Fin m)) (Y : Finset (Fin n)) (mat : H1)
    (hd : 0 < d) (ht : 0 < t) (hw : 0 < w)
    (size : (2*d+1)*(d*t) ≤ w)
    (scale : (((2*d+1)*(d*t) : ℕ) : ℚ) ≤ 1 / ((a:ℚ)+b+1)^2 * w)
    (hx : a*w ≤ X.card) (hy : b*w ≤ Y.card)
    (hit : ∀ U : Finset (Fin m), ∀ W : Finset (Fin n), t ≤ U.card → t ≤ W.card →
      ∃ x ∈ U, ∃ y ∈ W, G x y = true)
    (clean : ∀ (x : Fin d ↪ Fin m) (y : Fin d ↪ Fin n), (∀ i, x i ∈ X) → (∀ j, y j ∈ Y) →
      (𝔼 i, 𝔼 j, if G (x i) (y j) then (1:ℚ) else 0) ≤ 1 / ((a:ℚ)+b+1)^2) :
    Contains G B := by
  obtain ⟨r,ri,rx,ro⟩ := intervals X a w hx
  obtain ⟨s,si,sy,so⟩ := intervals Y b w hy
  let V := Fin a ⊕ Fin b
  let δ : ℚ := 1 / ((a:ℚ)+b+1)^2
  let f := Sum.elim (fun i x => Sum.inl (r i x) : Fin a → Fin w → Fin m ⊕ Fin n)
    (fun j x => Sum.inr (s j x))
  let E := fun (u v : V) x y => if (underlyingGraph B).Adj u v ↔
      (underlyingGraph G).Adj (f u x) (f v y) then (0:ℚ) else 1
  have sym : ∀ u v x y, E u v x y = E v u y x := symmetry B G f
  have es (i j x y) : E (.inl i) (.inr j) x y =
      if B i j = G (r i x) (s j y) then 0 else 1 := by
    simp only [E, f, Sum.elim_inl, Sum.elim_inr, lr]
    cases B i j <;> cases G (r i x) (s j y) <;> simp
  have rich (i j) (U W : Finset (Fin w)) (hu : d*t ≤ U.card) (hv : d*t ≤ W.card) :
      ∃ x ∈ U, ∃ y ∈ W, E (.inl i) (.inr j) x y = 0 := by
    by_cases e : B i j = true
    · obtain ⟨x,hx,y,hy,xy⟩ := hit (U.image (r i)) (W.image (s j))
        (by rw [card_image_of_injective _ (ri i)]; exact (Nat.le_mul_of_pos_left _ hd).trans hu)
        (by rw [card_image_of_injective _ (si j)]; exact (Nat.le_mul_of_pos_left _ hd).trans hv)
      obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
      exact ⟨x',hx',y',hy',by simp [es,e,xy]⟩
    by_contra! no
    obtain ⟨x,hx⟩ := select _ (ri i) U ((Nat.le_mul_of_pos_right _ ht).trans hu)
    obtain ⟨y,hy⟩ := select _ (si j) W ((Nat.le_mul_of_pos_right _ ht).trans hv)
    have h := clean x y (fun k => by
      obtain ⟨l,_,hl⟩ := mem_image.mp (hx k)
      rw [← hl]; exact rx _ _) (fun k => by
      obtain ⟨l,_,hl⟩ := mem_image.mp (hy k)
      rw [← hl]; exact sy _ _)
    have all (k l) : G (x k) (y l) = true := by
      obtain ⟨p,hp,ep⟩ := mem_image.mp (hx k)
      obtain ⟨q,hq,eq⟩ := mem_image.mp (hy l)
      have hneq := no p hp q hq
      rw [es,ep,eq] at hneq
      by_contra hfalse
      have heq : B i j = G (x k) (y l) := by simp [Bool.eq_false_iff.mpr e, Bool.eq_false_iff.mpr hfalse]
      exact hneq (if_pos heq)
    let _ : NeZero d := ⟨hd.ne'⟩
    simp only [all, if_true, Fintype.expect_const] at h
    have large : (1:ℚ) < ((a:ℚ)+b+1)^2 := by
      have := i.isLt
      have hh : (1:ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      nlinarith [Nat.cast_nonneg (α := ℚ) b]
    exact (not_lt_of_ge h) (by rw [div_lt_iff₀ (by positivity), one_mul]; exact large)
  have sparse (i j) (h : ¬(underlyingGraph B).Adj (.inl i) (.inr j)) (x y : Fin d ↪ Fin w) :
      (𝔼 k, 𝔼 l, E (.inl i) (.inr j) (x k) (y l)) ≤ δ := by
    have z : B i j = false := by simpa [lr] using h
    refine le_trans ?_ (clean (x.trans ⟨r i,ri i⟩) (y.trans ⟨s j,si j⟩)
      (fun k => rx i (x k)) (fun l => sy j (y l)))
    apply expect_le_expect
    intro k _
    apply expect_le_expect
    intro l _
    simp only [es,z,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk]
    cases G (r i (x k)) (s j (y l)) <;> simp
  apply realize B G r s ro so
  apply thin_labels (underlyingGraph B) ha mat d (d*t) w hd (by positivity) hw δ
    (by unfold δ; positivity) (budget a b) scale E
    (by intro u x; simp [E]) (by intro u v x y; unfold E; split <;> simp) sym size
  · rintro (i|i) (j|j) U W hu hv
    · obtain ⟨x,hx⟩ := card_pos.mp ((by positivity : 0 < d*t).trans_le hu)
      obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < d*t).trans_le hv)
      exact ⟨x,hx,y,hy,by simp [E,f,underlyingGraph,SimpleGraph.fromRel]⟩
    · exact rich i j U W hu hv
    · obtain ⟨y,hy,x,hx,h⟩ := rich j i W U hv hu
      exact ⟨x,hx,y,hy,by rw [sym]; exact h⟩
    · obtain ⟨x,hx⟩ := card_pos.mp ((by positivity : 0 < d*t).trans_le hu)
      obtain ⟨y,hy⟩ := card_pos.mp ((by positivity : 0 < d*t).trans_le hv)
      exact ⟨x,hx,y,hy,by simp [E,f,underlyingGraph,SimpleGraph.fromRel]⟩
  · rintro (i|i) (j|j) h x y
    · simp [E,f,underlyingGraph,SimpleGraph.fromRel]; unfold δ; positivity
    · exact sparse i j h x y
    · rw [expect_comm]
      simp_rw [sym (.inr i) (.inl j)]
      exact sparse j i (fun e => h e.symm) y x
    · simp [E,f,underlyingGraph,SimpleGraph.fromRel]; unfold δ; positivity


theorem main : H1 → H2 → OMA.R_arxiv_2101_03537_R2.H2 := by
  intro mat localTest a b B ha
  obtain ⟨d,K,L,hd,hK,hL,solve⟩ := localTest a b (a+b)
  let A := (a+b+1)^2 * ((2*d+1)*d)
  let C := (a+b+1)*A
  have dp : 0 < d := by omega
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  refine ⟨K,L*C,hK,by positivity,?_⟩
  intro m n t G S T ht hs ht' avoid row col
  by_contra! no
  have hit : ∀ U : Finset (Fin m), ∀ W : Finset (Fin n), t ≤ U.card → t ≤ W.card →
      ∃ x ∈ U, ∃ y ∈ W, G x y = true := by
    intro U W hu hw
    obtain ⟨x,hx,y,hy,h⟩ := no U W hu hw
    exact ⟨x,hx,y,hy,by simpa using h⟩
  rw [mul_assoc] at hs ht'
  have ct : 0 < C*t := by positivity
  let δ : ℚ := 1 / ((a:ℚ)+b+1)^2
  have dense : ∀ X ⊆ S, ∀ Y ⊆ T, C*t ≤ X.card → C*t ≤ Y.card →
      ∃ (x : Fin d ↪ Fin m) (y : Fin d ↪ Fin n), (∀ i, x i ∈ X) ∧ (∀ j, y j ∈ Y) ∧
        δ < (𝔼 i, 𝔼 j, if G (x i) (y j) then (1:ℚ) else 0) := by
    intro X _ Y _ hx hy
    by_contra! small
    have sc : (((2*d+1)*(d*t) : ℕ) : ℚ) ≤ δ * ((A*t : ℕ) : ℚ) := by
      unfold A δ
      push_cast
      rw [one_div, le_inv_mul_iff₀ (by positivity)]
      exact le_of_eq (by ring)
    have sz : (2*d+1)*(d*t) ≤ A*t := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
    unfold C at hx hy
    rw [mul_assoc] at hx hy
    exact avoid (clean_square B ha G X Y mat dp ht (by positivity : 0 < A*t) sz sc
      ((Nat.mul_le_mul_right _ (by omega : a ≤ a+b+1)).trans hx)
      ((Nat.mul_le_mul_right _ (by omega : b ≤ a+b+1)).trans hy) hit small)
  obtain ⟨w,h,r,s,Q,hw,hh,_,_,_,ro,so,good⟩ :=
    solve m n (C*t) G S T ct hs ht' row col dense
  let _ : NeZero w := ⟨(ct.trans_le hw).ne'⟩
  let _ : NeZero h := ⟨(dp.trans_le hh).ne'⟩
  obtain ⟨rev,one,two⟩ := good B
  let f := Sum.elim (fun i x => Sum.inl (r i x) : Fin a → Fin w → Fin m ⊕ Fin n)
    (fun j x => Sum.inr (s j x))
  let E := fun u v x y => if (underlyingGraph B).Adj u v ↔
    (underlyingGraph G).Adj (f u x) (f v y) then (0:ℚ) else 1
  let P := fun u v => Q u v (decide ((underlyingGraph B).Adj u v))
  apply avoid
  apply realize B G r s ro so
  exact exact_labels _ ha P E δ (by unfold δ; positivity) (budget a b)
    (by intro u x; simp [E]) (by intro u v x y; unfold E; split <;> simp)
    rev (symmetry B G f) one two

end OMA.R_arxiv_2101_03537_R2_H2_R1
