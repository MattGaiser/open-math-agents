import OMAStatements.S_mo_241776
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic


namespace D8Actions
open OMA.S_mo_241776

variable {G X I J : Type} [Group G]

lemma word_cons {A : Type} [Monoid A] (s : J → A) (j : J) (w : List J) :
    wordValue s (j :: w) = s j * wordValue s w := by simp [wordValue]

lemma word_nil {A : Type} [Monoid A] (s : J → A) : wordValue s [] = 1 := rfl

lemma edge_word (gens : J → G) (t : Table G X) (ht : edgeTest gens t) (w : List J) :
    ∀ g, t (g * wordValue gens w) = t g * wordValue (fun j => t (gens j)) w := by
  induction w with
  | nil => intro g; simp [word_nil]
  | cons j w ih =>
      intro g
      rw [word_cons, word_cons, ← mul_assoc, ih, ht.2, mul_assoc]

lemma edge_hom (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (t : Table G X) (ht : edgeTest gens t) : ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t := by
  have hword (h : G) : wordValue (fun j => t (gens j)) (words h) = t h := by
    simpa only [one_mul, ht.1, hw h] using (edge_word gens t ht (words h) 1).symm
  refine ⟨{ toFun := t, map_one' := ht.1, map_mul' := ?_ }, rfl⟩
  intro g h
  calc
    t (g * h) = t g * wordValue (fun j => t (gens j)) (words h) := by
      simpa only [hw h] using edge_word gens t ht (words h) g
    _ = t g * t h := by rw [hword]

lemma hom_word (gens : J → G) (ρ : G →* Equiv.Perm X) (w : List J) :
    wordValue (fun j => ρ (gens j)) w = ρ (wordValue gens w) := by
  induction w with
  | nil => simp [word_nil]
  | cons j w ih => rw [word_cons, word_cons, ρ.map_mul, ih]

lemma build_hom (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (ρ : G →* Equiv.Perm X) : build words (fun j => ρ (gens j)) = (⇑ρ : Table G X) := by
  funext g
  exact (hom_word gens ρ (words g)).trans (congrArg ρ (hw g))

lemma select_subset (r : Table G X → Table G X → Prop) [DecidableRel r] (ts : List (Table G X)) :
    ∀ t ∈ select r ts, t ∈ ts := by
  induction ts with
  | nil => simp [select]
  | cons t ts ih =>
      simp only [select]
      split_ifs with h
      · intro u hu; exact List.mem_cons_of_mem t (ih u hu)
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem t (ih u hu)

lemma select_pairwise (r : Table G X → Table G X → Prop) [DecidableRel r] (ts : List (Table G X)) :
    (select r ts).Pairwise (fun t u => ¬ r t u) := by
  induction ts with
  | nil => simp [select]
  | cons t ts ih =>
      simp only [select]
      split_ifs with h
      · exact ih
      · apply List.pairwise_cons.mpr
        refine ⟨?_, ih⟩
        intro u hu hrel
        apply h
        exact List.any_eq_true.mpr ⟨u, hu, by simpa only [decide_eq_true_eq] using hrel⟩

lemma select_cover (r : Table G X → Table G X → Prop) [DecidableRel r] (hr : Reflexive r)
    (ts : List (Table G X)) : ∀ t ∈ ts, ∃ u ∈ select r ts, r t u := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      intro v hv
      simp only [select]
      split_ifs with h
      · rcases List.mem_cons.mp hv with rfl | hv
        · obtain ⟨u, hu, hrel⟩ := List.any_eq_true.mp h
          exact ⟨u, hu, by simpa only [decide_eq_true_eq] using hrel⟩
        · exact ih v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨v, List.mem_cons_self, hr v⟩
        · obtain ⟨u, hu, hrel⟩ := ih v hv
          exact ⟨u, List.mem_cons_of_mem t hu, hrel⟩




variable {Y : Type}

def orbit (ρ : G →* Equiv.Perm X) (x : X) : Set X := Set.range (fun g => ρ g x)
def stab (ρ : G →* Equiv.Perm X) (x : X) : Set G := {g | ρ g x = x}
def rootName (c : X → I) (ρ : G →* Equiv.Perm X) (x : X) : Set G × (G → I) :=
  (stab ρ x, fun g => c (ρ g x))

lemma act_one (ρ : G →* Equiv.Perm X) (x : X) : ρ 1 x = x := by simp
lemma act_mul (ρ : G →* Equiv.Perm X) (g h : G) (x : X) : ρ (g * h) x = ρ g (ρ h x) := by simp
lemma mem_orbit (ρ : G →* Equiv.Perm X) (x : X) : x ∈ orbit ρ x := ⟨1, act_one ρ x⟩

lemma translate_eq_iff (ρ : G →* Equiv.Perm X) (x : X) (g h : G) :
    ρ g x = ρ h x ↔ h⁻¹ * g ∈ stab ρ x := by
  constructor
  · intro heq
    change ρ (h⁻¹ * g) x = x
    rw [act_mul, heq]
    simp
  · intro heq
    change ρ (h⁻¹ * g) x = x at heq
    calc
      ρ g x = ρ h (ρ (h⁻¹ * g) x) := by rw [← act_mul]; simp
      _ = ρ h x := by rw [heq]

lemma translate_iff_of_stab (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (x : X) (y : Y) (hs : stab ρ x = stab τ y) (g h : G) :
    ρ g x = ρ h x ↔ τ g y = τ h y := by
  rw [translate_eq_iff, translate_eq_iff, hs]

noncomputable def orbitMap (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y) (x : X) (y : Y)
    (z : orbit ρ x) : orbit τ y :=
  ⟨τ (Classical.choose z.property) y, ⟨Classical.choose z.property, rfl⟩⟩

lemma orbitMap_rep (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (x : X) (y : Y) (hs : stab ρ x = stab τ y) (g : G) :
    orbitMap ρ τ x y ⟨ρ g x, ⟨g, rfl⟩⟩ = ⟨τ g y, ⟨g, rfl⟩⟩ := by
  apply Subtype.ext
  exact (translate_iff_of_stab ρ τ x y hs _ g).mp (Classical.choose_spec (show ρ g x ∈ orbit ρ x from ⟨g, rfl⟩))

noncomputable def orbitEquiv (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (x : X) (y : Y) (hs : stab ρ x = stab τ y) : orbit ρ x ≃ orbit τ y where
  toFun := orbitMap ρ τ x y
  invFun := orbitMap τ ρ y x
  left_inv z := by
    rcases z with ⟨z, g, rfl⟩
    rw [orbitMap_rep ρ τ x y hs, orbitMap_rep τ ρ y x hs.symm]
  right_inv z := by
    rcases z with ⟨z, g, rfl⟩
    rw [orbitMap_rep τ ρ y x hs.symm, orbitMap_rep ρ τ x y hs]

lemma orbitEquiv_color (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y) (c : X → I) (d : Y → I)
    (x : X) (y : Y) (hn : rootName c ρ x = rootName d τ y) (z : orbit ρ x) :
    d (orbitEquiv ρ τ x y (congrArg Prod.fst hn) z) = c z := by
  rcases z with ⟨z, g, rfl⟩
  change d ((orbitMap ρ τ x y ⟨ρ g x, ⟨g, rfl⟩⟩ : orbit τ y) : Y) = _
  rw [orbitMap_rep ρ τ x y (congrArg Prod.fst hn)]
  exact (congrFun (congrArg Prod.snd hn) g).symm

lemma orbit_act_mem (ρ : G →* Equiv.Perm X) (x : X) (g : G) {z : X} (hz : z ∈ orbit ρ x) :
    ρ g z ∈ orbit ρ x := by
  obtain ⟨h, rfl⟩ := hz
  exact ⟨g * h, act_mul ρ g h x⟩

lemma orbitEquiv_act (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (x : X) (y : Y) (hs : stab ρ x = stab τ y) (g : G) (z : orbit ρ x) :
    (orbitEquiv ρ τ x y hs ⟨ρ g z, orbit_act_mem ρ x g z.property⟩ : Y) =
      τ g (orbitEquiv ρ τ x y hs z) := by
  rcases z with ⟨z, h, rfl⟩
  change (orbitMap ρ τ x y ⟨ρ g (ρ h x), _⟩ : Y) = τ g (orbitMap ρ τ x y ⟨ρ h x, _⟩)
  simp only [← act_mul]
  rw [orbitMap_rep ρ τ x y hs (g * h), orbitMap_rep ρ τ x y hs h]
  exact act_mul τ g h y




lemma orbit_eq_of_mem (ρ : G →* Equiv.Perm X) {x z : X} (hz : z ∈ orbit ρ x) :
    orbit ρ z = orbit ρ x := by
  obtain ⟨g, rfl⟩ := hz
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, act_mul ρ h g x⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change ρ (h * g⁻¹) (ρ g x) = ρ h x
    rw [← act_mul]
    simp [mul_assoc]

lemma part_exists_root [Fintype X] (ρ : G →* Equiv.Perm X) {O : Set X}
    (hO : O ∈ parts (ρ : Table G X)) : ∃ x, orbit ρ x = O := by
  classical
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hO
  exact ⟨x, heq⟩

lemma part_mem [Fintype X] (ρ : G →* Equiv.Perm X) (x : X) :
    orbit ρ x ∈ parts (ρ : Table G X) := by
  classical
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩

lemma part_eq_orbit [Fintype X] (ρ : G →* Equiv.Perm X) {O : Set X}
    (hO : O ∈ parts (ρ : Table G X)) {x : X} (hx : x ∈ O) : orbit ρ x = O := by
  obtain ⟨y, hy⟩ := part_exists_root ρ hO
  rw [← hy] at hx ⊢
  exact orbit_eq_of_mem ρ hx

lemma part_stable [Fintype X] (ρ : G →* Equiv.Perm X) {O : Set X}
    (hO : O ∈ parts (ρ : Table G X)) (g : G) {x : X} (hx : x ∈ O) : ρ g x ∈ O := by
  rw [← part_eq_orbit ρ hO hx]
  exact orbit_act_mem ρ x g (mem_orbit ρ x)

abbrev Part [Fintype X] (ρ : G →* Equiv.Perm X) := {O : Set X // O ∈ parts (ρ : Table G X)}

def orbitPart [Fintype X] (ρ : G →* Equiv.Perm X) (x : X) : Part ρ := ⟨orbit ρ x, part_mem ρ x⟩

lemma orbitPart_eq_iff [Fintype X] (ρ : G →* Equiv.Perm X) (x : X) (O : Part ρ) :
    orbitPart ρ x = O ↔ x ∈ O.val := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [← hv]
    exact mem_orbit ρ x
  · intro hx
    exact Subtype.ext (part_eq_orbit ρ O.property hx)

lemma orbitPart_act [Fintype X] (ρ : G →* Equiv.Perm X) (g : G) (x : X) :
    orbitPart ρ (ρ g x) = orbitPart ρ x := by
  apply (orbitPart_eq_iff ρ _ _).mpr
  exact part_stable ρ (part_mem ρ x) g (mem_orbit ρ x)

lemma part_equiv [Fintype X] [Fintype Y] (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (c : X → I) (d : Y → I) {O : Set X} {P : Set Y}
    (hO : O ∈ parts (ρ : Table G X)) (hP : P ∈ parts (τ : Table G Y))
    (hn : partName c (ρ : Table G X) O = partName d (τ : Table G Y) P) :
    ∃ e : O ≃ P, (∀ z : O, d (e z) = c z) ∧
      ∀ (g : G) (z : O), (e ⟨ρ g z, part_stable ρ hO g z.property⟩ : Y) = τ g (e z) := by
  obtain ⟨x, rfl⟩ := part_exists_root ρ hO
  have hxN : rootName c ρ x ∈ partName c (ρ : Table G X) (orbit ρ x) :=
    ⟨x, mem_orbit ρ x, rfl⟩
  rw [hn] at hxN
  obtain ⟨y, hy, hyN⟩ := hxN
  have hyO := part_eq_orbit τ hP hy
  subst P
  have hroot : rootName c ρ x = rootName d τ y := hyN.symm
  exact ⟨orbitEquiv ρ τ x y (congrArg Prod.fst hroot),
    orbitEquiv_color ρ τ c d x y hroot, orbitEquiv_act ρ τ x y (congrArg Prod.fst hroot)⟩

lemma fiber_card {A B : Type} [DecidableEq B] (s : Finset A) (f : A → B) (z : B) :
    Nat.card {x : s // f x = z} = (s.val.map f).count z := by
  classical
  let e : {x : s // f x = z} ≃ ↥(s.filter (fun x => f x = z)) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩, (Finset.mem_filter.mp x.property).2⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro x; apply Subtype.ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.count_map]
  change (s.filter (fun x => f x = z)).card = (s.filter (fun x => z = f x)).card
  congr 1
  ext x
  simp [eq_comm]

lemma finset_match {A B Z : Type} (s : Finset A) (t : Finset B) (f : A → Z) (g : B → Z)
    (h : s.val.map f = t.val.map g) : ∃ e : s ≃ t, ∀ x : s, f x = g (e x) := by
  classical
  have hc (z : Z) : Nat.card {x : s // f x = z} = Nat.card {y : t // g y = z} := by
    rw [fiber_card s f, fiber_card t g, h]
  have he (z : Z) : Nonempty ({x : s // f x = z} ≃ {y : t // g y = z}) := by
    letI := Fintype.ofFinite {x : s // f x = z}
    letI := Fintype.ofFinite {y : t // g y = z}
    exact ⟨Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc z)⟩
  let e := fun z => Classical.choice (he z)
  exact ⟨Equiv.ofFiberEquiv e, fun x => (Equiv.ofFiberEquiv_map e x).symm⟩

lemma match_parts [Fintype X] [Fintype Y] (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (c : X → I) (d : Y → I) (hp : profile c (ρ : Table G X) = profile d (τ : Table G Y)) :
    ∃ e : Part ρ ≃ Part τ, ∀ O : Part ρ, partName c (ρ : Table G X) O = partName d (τ : Table G Y) (e O) :=
  finset_match (parts (ρ : Table G X)) (parts (τ : Table G Y)) _ _ hp




lemma profile_equiv [Fintype X] [Fintype Y] (ρ : G →* Equiv.Perm X) (τ : G →* Equiv.Perm Y)
    (c : X → I) (d : Y → I) (hp : profile c (ρ : Table G X) = profile d (τ : Table G Y)) :
    ∃ π : X ≃ Y, (∀ x, d (π x) = c x) ∧ ∀ g x, π (ρ g x) = τ g (π x) := by
  classical
  obtain ⟨e, he⟩ := match_parts ρ τ c d hp
  choose loc hcol hact using fun O : Part ρ =>
    part_equiv ρ τ c d O.property (e O).property (he O)
  let f : X → Y := fun x => (loc (orbitPart ρ x)) ⟨x, mem_orbit ρ x⟩
  have at_point (O : Part ρ) (x : X) (hx : x ∈ O.val) : f x = loc O ⟨x, hx⟩ := by
    have hO := (orbitPart_eq_iff ρ x O).mpr hx
    subst O
    rfl
  have hfcol (x : X) : d (f x) = c x := hcol (orbitPart ρ x) ⟨x, mem_orbit ρ x⟩
  have hfpart (x : X) : orbitPart τ (f x) = e (orbitPart ρ x) := by
    apply (orbitPart_eq_iff τ _ _).mpr
    exact (loc (orbitPart ρ x) ⟨x, mem_orbit ρ x⟩).property
  have hfinj : Function.Injective f := by
    intro x y hxy
    have heO : e (orbitPart ρ x) = e (orbitPart ρ y) :=
      (hfpart x).symm.trans ((congrArg (orbitPart τ) hxy).trans (hfpart y))
    have hO := e.injective heO
    let O := orbitPart ρ x
    have hx : x ∈ O.val := mem_orbit ρ x
    have hy : y ∈ O.val := (orbitPart_eq_iff ρ y O).mp hO.symm
    rw [at_point O x hx, at_point O y hy] at hxy
    exact congrArg Subtype.val ((loc O).injective (Subtype.ext hxy))
  have hfsurj : Function.Surjective f := by
    intro y
    let O := e.symm (orbitPart τ y)
    have hy : y ∈ (e O).val := by
      change y ∈ (e (e.symm (orbitPart τ y))).val
      rw [e.apply_symm_apply]
      exact mem_orbit τ y
    let z : O.val := (loc O).symm ⟨y, hy⟩
    refine ⟨z, ?_⟩
    rw [at_point O z z.property]
    exact congrArg Subtype.val ((loc O).apply_symm_apply ⟨y, hy⟩)
  have hfAct (g : G) (x : X) : f (ρ g x) = τ g (f x) := by
    let O := orbitPart ρ x
    have hx : x ∈ O.val := mem_orbit ρ x
    have hg : ρ g x ∈ O.val := part_stable ρ O.property g hx
    rw [at_point O (ρ g x) hg, at_point O x hx]
    exact hact O g ⟨x, hx⟩
  exact ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, hfcol, hfAct⟩




lemma same_profile [Fintype X] (c : X → I) (t u : Table G X) (h : same c t u) :
    profile c t = profile c u := by
  classical
  obtain ⟨e, hc, he⟩ := h
  have hr (x : X) :
      (({g | t g x = x} : Set G), fun g => c (t g x)) =
        (({g | u g (e x) = e x} : Set G), fun g => c (u g (e x))) := by
    apply Prod.ext
    · ext g
      change (t g x = x) ↔ (u g (e x) = e x)
      rw [← he]
      exact e.injective.eq_iff.symm
    · funext g
      change c (t g x) = c (u g (e x))
      rw [← he]
      exact (hc (t g x)).symm
  have hOrb (x : X) : e '' Set.range (fun g => t g x) = Set.range (fun g => u g (e x)) := by
    ext z
    constructor
    · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (he g x).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨t g x, ⟨g, rfl⟩, he g x⟩
  have hnames (O : Set X) : partName c t O = partName c u (e '' O) := by
    ext z
    constructor
    · rintro ⟨x, hx, hz⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (hr x).symm.trans hz⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, hx, (hr x).trans hz⟩
  change (parts t).val.map (partName c t) = (parts u).val.map (partName c u)
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (parts t).nodup (parts u).nodup
    (fun O _ => e '' O) ?_ ?_ ?_ (fun O _ => hnames O)
  · intro O hO
    obtain ⟨x, hx, hOx⟩ := Finset.mem_image.mp hO
    rw [← hOx, hOrb]
    exact Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩
  · intro O hO P hP heq
    exact e.injective.image_injective heq
  · intro P hP
    obtain ⟨y, hy, hPy⟩ := Finset.mem_image.mp hP
    refine ⟨Set.range (fun g => t g (e.symm y)), Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hOrb, e.apply_symm_apply]
    exact hPy

lemma correct [Fintype X] [Fintype J] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (hw : ∀ g, wordValue gens (words g) = g)
    (color : X → I) (allowed : G → I → I → Prop) :
    let out := representatives gens words color allowed
    (∀ t ∈ out, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t ∧ permitted color allowed t) ∧
    out.Pairwise (fun t u => ¬ same color t u) ∧
    ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ →
      ∃ t ∈ out, same color ρ t := by
  classical
  let inputs := (Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words)
  let candidates := inputs.filter (fun t => decide (edgeTest gens t ∧ permitted color allowed t))
  let r : Table G X → Table G X → Prop := fun a b => profile color a = profile color b
  change (∀ t ∈ select r candidates, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t ∧ permitted color allowed t) ∧
    (select r candidates).Pairwise (fun t u => ¬ same color t u) ∧
    ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ → ∃ t ∈ select r candidates, same color ρ t
  have hgood (t : Table G X) (ht : t ∈ candidates) : edgeTest gens t ∧ permitted color allowed t := by
    have h := (List.mem_filter.mp ht).2
    simpa only [decide_eq_true_eq] using h
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hg := hgood t (select_subset r candidates t ht)
    obtain ⟨ρ, hρ⟩ := edge_hom gens words hw t hg.1
    exact ⟨ρ, hρ, hg.2⟩
  · apply (select_pairwise r candidates).imp
    intro t u hnot hsame
    exact hnot (same_profile color t u hsame)
  · intro ρ hρ
    have hin : (ρ : Table G X) ∈ inputs := by
      rw [← build_hom gens words hw ρ]
      exact List.mem_map.mpr ⟨fun j => ρ (gens j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have hadm : edgeTest gens (ρ : Table G X) ∧ permitted color allowed ρ :=
      ⟨⟨ρ.map_one, fun g j => ρ.map_mul g (gens j)⟩, hρ⟩
    have hcan : (ρ : Table G X) ∈ candidates :=
      List.mem_filter.mpr ⟨hin, by simpa only [decide_eq_true_eq] using hadm⟩
    obtain ⟨t, ht, hprof⟩ := select_cover r (fun _ => rfl) candidates (ρ : Table G X) hcan
    have hg := hgood t (select_subset r candidates t ht)
    obtain ⟨τ, hτ⟩ := edge_hom gens words hw t hg.1
    have hp : profile color (ρ : Table G X) = profile color (τ : Table G X) := by rw [hτ]; exact hprof
    have hs : same color (ρ : Table G X) (τ : Table G X) := profile_equiv ρ τ color color hp
    exact ⟨t, ht, by simpa only [hτ] using hs⟩

end D8Actions


theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed
  exact D8Actions.correct gens words hw color allowed
