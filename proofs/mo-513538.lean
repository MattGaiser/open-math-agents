import OMAStatements.S_mo_513538
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Set.Function

namespace D8Closure
open OMA.S_mo_513538
noncomputable section

abbrev Fam := OMA.S_mo_513538.Family

structure Cond where
  ground : Finset ℕ
  fam : Fam ground

def Strong (F G : Cond) : Prop := F.ground ⊆ G.ground ∧
  ∀ T : Finset ℕ, T ⊆ F.ground → (T ∈ G.fam.members ↔ T ∈ F.fam.members)

instance : LE Cond := ⟨Strong⟩
instance : Preorder Cond where
  le_refl F := ⟨Finset.Subset.rfl, fun _ _ => Iff.rfl⟩
  le_trans F G H hFG hGH := ⟨hFG.1.trans hGH.1, fun T hT =>
    (hGH.2 T (hT.trans hFG.1)).trans (hFG.2 T hT)⟩

lemma member_mono {F G : Cond} (h : F ≤ G) {T : Finset ℕ}
    (hT : T ∈ F.fam.members) : T ∈ G.fam.members :=
  (h.2 T (F.fam.subset_ground hT)).mpr hT

def withTop (A : Finset ℕ) (H : Finset (Finset ℕ)) (h0 : ∅ ∈ H)
    (hs : ∀ S ∈ H, S ⊆ A) (hi : ∀ S ∈ H, ∀ T ∈ H, S ∩ T ∈ H) : Fam A where
  members := insert A H
  empty_mem := Finset.mem_insert_of_mem h0
  ground_mem := Finset.mem_insert_self _ _
  subset_ground := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact Finset.Subset.rfl
    · exact hs S hS
  inter_mem := by
    intro S T hSall hTall
    have hSsub : S ⊆ A := by
      rcases Finset.mem_insert.mp hSall with he | hm
      · subst S; exact Finset.Subset.rfl
      · exact hs S hm
    have hTsub : T ⊆ A := by
      rcases Finset.mem_insert.mp hTall with he | hm
      · subst T; exact Finset.Subset.rfl
      · exact hs T hm
    by_cases hSA : S = A
    · rw [hSA, Finset.inter_eq_right.mpr hTsub]
      exact hTall
    by_cases hTA : T = A
    · rw [hTA, Finset.inter_eq_left.mpr hSsub]
      exact hSall
    exact Finset.mem_insert_of_mem (hi S ((Finset.mem_insert.mp hSall).resolve_left hSA)
      T ((Finset.mem_insert.mp hTall).resolve_left hTA))

def emptyCond : Cond where
  ground := ∅
  fam := {
    members := {∅}
    empty_mem := by simp
    ground_mem := by simp
    subset_ground := by intro S h; simpa using Finset.mem_singleton.mp h
    inter_mem := by intro S T hS hT; simp only [Finset.mem_singleton] at hS hT ⊢; simp [hS,hT] }

def enlarge (F : Cond) (A : Finset ℕ) (h : F.ground ⊆ A) : Cond where
  ground := A
  fam := withTop A F.fam.members F.fam.empty_mem
    (fun S hS => (F.fam.subset_ground hS).trans h)
    (fun _ hS _ hT => F.fam.inter_mem hS hT)

lemma le_enlarge (F : Cond) (A : Finset ℕ) (h : F.ground ⊆ A) : F ≤ enlarge F A h := by
  refine ⟨h, ?_⟩
  intro T hT
  change T ∈ insert A F.fam.members ↔ T ∈ F.fam.members
  constructor
  · rintro hmem
    rcases Finset.mem_insert.mp hmem with heq | hmem
    · subst T
      have he : A = F.ground := Finset.Subset.antisymm hT h
      simpa [he] using F.fam.ground_mem
    · exact hmem
  · exact Finset.mem_insert_of_mem

def copy {A : Finset ℕ} (F : Fam A) (g : ℕ → ℕ) (hg : Function.Injective g) : Fam (A.image g) where
  members := F.members.image (fun S => S.image g)
  empty_mem := Finset.mem_image.mpr ⟨∅, F.empty_mem, by simp⟩
  ground_mem := Finset.mem_image.mpr ⟨A, F.ground_mem, rfl⟩
  subset_ground := by
    rintro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.image_subset_image (F.subset_ground hT)
  inter_mem := by
    intro S T hS hT
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT
    rw [← Finset.image_inter S' T' hg]
    exact Finset.mem_image.mpr ⟨S' ∩ T', F.inter_mem hS' hT', rfl⟩

lemma copy_mem {A : Finset ℕ} (F : Fam A) (g : ℕ → ℕ) (hg : Function.Injective g) (S : Finset ℕ) :
    S.image g ∈ (copy F g hg).members ↔ S ∈ F.members := by
  constructor
  · intro h
    obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp h
    have : T = S := Finset.image_injective hg hTS
    simpa [this] using hT
  · intro h
    exact Finset.mem_image.mpr ⟨S,h,rfl⟩

lemma bijOn_image (g : ℕ → ℕ) (hg : Function.Injective g) (A : Finset ℕ) :
    Set.BijOn g (A : Set ℕ) (A.image g : Set ℕ) := by
  refine ⟨?_, hg.injOn, ?_⟩
  · intro a ha
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a,ha,rfl⟩

lemma bijOn_image_eq {S B : Finset ℕ} {f : ℕ → ℕ} (h : Set.BijOn f (S : Set ℕ) (B : Set ℕ)) :
    S.image f = B := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact h.mapsTo ha
  · intro hb
    obtain ⟨a,ha,rfl⟩ := h.surjOn hb
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩

def offset (A : Finset ℕ) : ℕ := A.sup id + 1

def fresh (A S : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ∈ S then f x else offset A + x

lemma lt_offset {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) : a < offset A := by
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)

lemma fresh_eqOn (A S : Finset ℕ) (f : ℕ → ℕ) : Set.EqOn (fresh A S f) f (S : Set ℕ) := by
  intro x hx
  change x ∈ S at hx
  simp [fresh,hx]

lemma fresh_injective (A S B : Finset ℕ) (f : ℕ → ℕ)
    (hB : B ⊆ A) (hf : Set.BijOn f (S : Set ℕ) (B : Set ℕ)) : Function.Injective (fresh A S f) := by
  intro x y hxy
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact hf.injOn hx hy (by simpa [fresh,hx,hy] using hxy)
    · have hlow := lt_offset (hB (hf.mapsTo hx))
      simp only [fresh, if_pos hx, if_neg hy] at hxy
      omega
  · by_cases hy : y ∈ S
    · have hlow := lt_offset (hB (hf.mapsTo hy))
      simp only [fresh, if_neg hx, if_pos hy] at hxy
      omega
    · simp only [fresh, if_neg hx, if_neg hy] at hxy
      omega

lemma fresh_inter_ground (A D S B : Finset ℕ) (f : ℕ → ℕ)
    (hS : S ⊆ D) (hB : B ⊆ A) (hf : Set.BijOn f (S : Set ℕ) (B : Set ℕ)) :
    D.image (fresh A S f) ∩ A = B := by
  ext b
  constructor
  · rintro hb
    obtain ⟨hbD,hbA⟩ := Finset.mem_inter.mp hb
    obtain ⟨x,hx,hxb⟩ := Finset.mem_image.mp hbD
    by_cases hxs : x ∈ S
    · have he : fresh A S f x = f x := by simp [fresh,hxs]
      rw [← hxb,he]
      exact hf.mapsTo hxs
    · have hlow := lt_offset hbA
      simp only [fresh, if_neg hxs] at hxb
      omega
  · intro hb
    obtain ⟨x,hx,hxb⟩ := hf.surjOn hb
    change x ∈ S at hx
    refine Finset.mem_inter.mpr ⟨?_,hB hb⟩
    refine Finset.mem_image.mpr ⟨x,hS hx,?_⟩
    simpa [fresh,hx] using hxb

lemma cross_inter {F H : Cond}
    (hcap : ∀ T ∈ H.fam.members, T ∩ F.ground ∈ F.fam.members)
    {S T : Finset ℕ} (hS : S ∈ F.fam.members) (hT : T ∈ H.fam.members) :
    S ∩ T ∈ F.fam.members := by
  have hm := F.fam.inter_mem hS (hcap T hT)
  have he : S ∩ (T ∩ F.ground) = S ∩ T := by
    rw [← Finset.inter_assoc, Finset.inter_right_comm,
      Finset.inter_eq_left.mpr (F.fam.subset_ground hS)]
  simpa only [he] using hm

def merge (F H : Cond) (hcap : ∀ T ∈ H.fam.members, T ∩ F.ground ∈ F.fam.members) : Cond where
  ground := F.ground ∪ H.ground
  fam := withTop (F.ground ∪ H.ground) (F.fam.members ∪ H.fam.members)
    (Finset.mem_union_left _ F.fam.empty_mem)
    (by
      intro S hS
      rcases Finset.mem_union.mp hS with hSF | hSH
      · exact (F.fam.subset_ground hSF).trans Finset.subset_union_left
      · exact (H.fam.subset_ground hSH).trans Finset.subset_union_right)
    (by
      intro S hS T hT
      rcases Finset.mem_union.mp hS with hSF | hSH
      · rcases Finset.mem_union.mp hT with hTF | hTH
        · exact Finset.mem_union_left _ (F.fam.inter_mem hSF hTF)
        · exact Finset.mem_union_left _ (cross_inter hcap hSF hTH)
      · rcases Finset.mem_union.mp hT with hTF | hTH
        · rw [Finset.inter_comm]
          exact Finset.mem_union_left _ (cross_inter hcap hTF hSH)
        · exact Finset.mem_union_right _ (H.fam.inter_mem hSH hTH))

lemma le_merge_left (F H : Cond)
    (hcap : ∀ T ∈ H.fam.members, T ∩ F.ground ∈ F.fam.members) : F ≤ merge F H hcap := by
  refine ⟨Finset.subset_union_left, ?_⟩
  intro T hT
  change T ∈ insert (F.ground ∪ H.ground) (F.fam.members ∪ H.fam.members) ↔ T ∈ F.fam.members
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with he | hm
    · have hGF : F.ground ⊆ T := he ▸ Finset.subset_union_left
      have hTF : T = F.ground := Finset.Subset.antisymm hT hGF
      simpa only [hTF] using F.fam.ground_mem
    · rcases Finset.mem_union.mp hm with hF | hH
      · exact hF
      · simpa only [Finset.inter_eq_left.mpr hT] using hcap T hH
  · intro hF
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hF)

lemma le_merge_right (F H : Cond)
    (hcap : ∀ T ∈ H.fam.members, T ∩ F.ground ∈ F.fam.members)
    (hback : ∀ T ∈ F.fam.members, T ∩ H.ground ∈ H.fam.members) : H ≤ merge F H hcap := by
  refine ⟨Finset.subset_union_right, ?_⟩
  intro T hT
  change T ∈ insert (F.ground ∪ H.ground) (F.fam.members ∪ H.fam.members) ↔ T ∈ H.fam.members
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with he | hm
    · have hGH : H.ground ⊆ T := he ▸ Finset.subset_union_right
      have hTH : T = H.ground := Finset.Subset.antisymm hT hGH
      simpa only [hTH] using H.fam.ground_mem
    · rcases Finset.mem_union.mp hm with hF | hH
      · simpa only [Finset.inter_eq_left.mpr hT] using hback T hF
      · exact hH
  · intro hH
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hH)

lemma image_cap_eq {F : Cond} {A S B T : Finset ℕ} {H : Fam A}
    (hS : S ∈ H.members) (f : LocalIso (H.members : Set (Finset ℕ))
      (F.fam.members : Set (Finset ℕ)) S B)
    (g : ℕ → ℕ) (hg : Function.Injective g) (heq : Set.EqOn g f.pointMap (S : Set ℕ))
    (hinter : A.image g ∩ F.ground = B) (hT : T ⊆ A) :
    T.image g ∩ F.ground = (T ∩ S).image g := by
  have hSB : S.image g = B :=
    (Finset.image_congr (fun x hx => heq hx)).trans (bijOn_image_eq f.bijOn)
  calc
    T.image g ∩ F.ground = (T.image g ∩ A.image g) ∩ F.ground := by
      rw [Finset.inter_eq_left.mpr (Finset.image_subset_image hT)]
    _ = T.image g ∩ (A.image g ∩ F.ground) := Finset.inter_assoc _ _ _
    _ = T.image g ∩ S.image g := by rw [hinter,hSB]
    _ = (T ∩ S).image g := (Finset.image_inter _ _ hg).symm

lemma copy_cap_old {F : Cond} {A S B : Finset ℕ} {H : Fam A}
    (hS : S ∈ H.members) (f : LocalIso (H.members : Set (Finset ℕ))
      (F.fam.members : Set (Finset ℕ)) S B)
    (g : ℕ → ℕ) (hg : Function.Injective g) (heq : Set.EqOn g f.pointMap (S : Set ℕ))
    (hinter : A.image g ∩ F.ground = B) :
    ∀ T ∈ (copy H g hg).members, T ∩ F.ground ∈ F.fam.members := by
  intro T hT
  obtain ⟨T',hT',rfl⟩ := Finset.mem_image.mp hT
  rw [image_cap_eq hS f g hg heq hinter (H.subset_ground hT')]
  have he : (T' ∩ S).image g = (T' ∩ S).image f.pointMap :=
    Finset.image_congr (fun x hx => heq (Finset.mem_inter.mp hx).2)
  rw [he]
  exact (f.mem_iff _ Finset.inter_subset_right).mp (H.inter_mem hT' hS)

lemma filter_image (A T : Finset ℕ) (g : ℕ → ℕ) :
    (A.filter (fun x => g x ∈ T)).image g = T ∩ A.image g := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
  aesop

lemma old_cap_copy {F : Cond} {A S B : Finset ℕ} {H : Fam A}
    (hS : S ∈ H.members) (hB : B ∈ F.fam.members)
    (f : LocalIso (H.members : Set (Finset ℕ)) (F.fam.members : Set (Finset ℕ)) S B)
    (g : ℕ → ℕ) (hg : Function.Injective g) (heq : Set.EqOn g f.pointMap (S : Set ℕ))
    (hinter : A.image g ∩ F.ground = B) :
    ∀ T ∈ F.fam.members, T ∩ A.image g ∈ (copy H g hg).members := by
  intro T hT
  let C := A.filter (fun x => g x ∈ T)
  have hSB : S.image g = B :=
    (Finset.image_congr (fun x hx => heq hx)).trans (bijOn_image_eq f.bijOn)
  have hCS : C ⊆ S := by
    intro x hx
    obtain ⟨hxA,hxT⟩ := Finset.mem_filter.mp hx
    have hxB : g x ∈ B := by
      rw [← hinter]
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x,hxA,rfl⟩,
        F.fam.subset_ground hT hxT⟩
    rw [← hSB] at hxB
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hxB
    have hyx' : y = x := hg hyx
    simpa only [hyx'] using hy
  have hCT : C.image g = T ∩ A.image g := filter_image A T g
  have hTf : T ∩ A.image g = T ∩ B := by
    calc
      _ = (T ∩ F.ground) ∩ A.image g := by
        rw [Finset.inter_eq_left.mpr (F.fam.subset_ground hT)]
      _ = T ∩ (A.image g ∩ F.ground) := by
        rw [Finset.inter_assoc, Finset.inter_comm F.ground]
      _ = _ := by rw [hinter]
  have hCeq : C.image g = C.image f.pointMap := Finset.image_congr (fun x hx => heq (hCS hx))
  have hC : C ∈ H.members := (f.mem_iff C hCS).mpr (by
    rw [← hCeq,hCT,hTf]
    exact F.fam.inter_mem hT hB)
  rw [← hCT]
  exact (copy_mem H g hg C).mpr hC

lemma amalgamate (F : Cond) (A : Finset ℕ) (H : Fam A) (S B : Finset ℕ)
    (hS : S ∈ H.members) (hB : B ∈ F.fam.members)
    (f : LocalIso (H.members : Set (Finset ℕ)) (F.fam.members : Set (Finset ℕ)) S B) :
    ∃ G : Cond, F ≤ G ∧ ∃ C ∈ G.fam.members,
      ∃ e : LocalIso (H.members : Set (Finset ℕ)) (G.fam.members : Set (Finset ℕ)) A C,
        Set.EqOn e.pointMap f.pointMap (S : Set ℕ) := by
  let g := fresh F.ground S f.pointMap
  have hg : Function.Injective g := fresh_injective _ _ _ _ (F.fam.subset_ground hB) f.bijOn
  have heq : Set.EqOn g f.pointMap (S : Set ℕ) := fresh_eqOn _ _ _
  have hinter : A.image g ∩ F.ground = B :=
    fresh_inter_ground _ _ _ _ _ (H.subset_ground hS) (F.fam.subset_ground hB) f.bijOn
  let K : Cond := ⟨A.image g, copy H g hg⟩
  have hcap : ∀ T ∈ K.fam.members, T ∩ F.ground ∈ F.fam.members :=
    copy_cap_old hS f g hg heq hinter
  have hback : ∀ T ∈ F.fam.members, T ∩ K.ground ∈ K.fam.members :=
    old_cap_copy hS hB f g hg heq hinter
  let G := merge F K hcap
  have hKG : K ≤ G := le_merge_right F K hcap hback
  refine ⟨G, le_merge_left F K hcap, A.image g,
    member_mono hKG K.fam.ground_mem, ?_⟩
  refine ⟨{pointMap := g, bijOn := bijOn_image g hg A, mem_iff := ?_}, heq⟩
  intro T hT
  exact (copy_mem H g hg T).symm.trans
    (hKG.2 (T.image g) (Finset.image_subset_image hT)).symm

instance familyCountable (A : Finset ℕ) : Countable (Fam A) :=
  (show Function.Injective (fun F : Fam A => F.members) from by
    intro F G h
    cases F
    cases G
    cases h
    rfl).countable

abbrev Request := Σ A : Finset ℕ, Fam A × Σ S : Finset ℕ, Finset ℕ × (S → ℕ)

namespace Request
abbrev ground (r : Request) : Finset ℕ := r.1
abbrev fam (r : Request) : Fam r.ground := r.2.1
abbrev anchor (r : Request) : Finset ℕ := r.2.2.1
abbrev target (r : Request) : Finset ℕ := r.2.2.2.1
abbrev finiteMap (r : Request) : r.anchor → ℕ := r.2.2.2.2

def total (r : Request) (x : ℕ) : ℕ :=
  if h : x ∈ r.anchor then r.finiteMap ⟨x,h⟩ else 0
end Request

instance requestCountable : Countable Request := by
  unfold Request
  infer_instance

instance requestEncodable : Encodable Request := Encodable.ofCountable _

def Good (F : Cond) (r : Request) : Prop :=
  r.anchor ∈ r.fam.members ∧ r.target ∈ F.fam.members ∧
  Set.BijOn r.total (r.anchor : Set ℕ) (r.target : Set ℕ) ∧
  ∀ T : Finset ℕ, T ⊆ r.anchor → (T ∈ r.fam.members ↔ T.image r.total ∈ F.fam.members)

def requestIso (F : Cond) (r : Request) (h : Good F r) :
    LocalIso (r.fam.members : Set (Finset ℕ)) (F.fam.members : Set (Finset ℕ)) r.anchor r.target :=
  ⟨r.total,h.2.2.1,h.2.2.2⟩

lemma request_extension (F : Cond) (r : Request) (h : Good F r) :
    ∃ G : Cond, F ≤ G ∧ ∃ C ∈ G.fam.members,
      ∃ e : LocalIso (r.fam.members : Set (Finset ℕ)) (G.fam.members : Set (Finset ℕ)) r.ground C,
        Set.EqOn e.pointMap r.total (r.anchor : Set ℕ) :=
  amalgamate F r.ground r.fam r.anchor r.target h.1 h.2.1 (requestIso F r h)

def satisfy (F : Cond) (r : Request) : Cond := by
  classical
  exact if h : Good F r then (request_extension F r h).choose else F

lemma le_satisfy (F : Cond) (r : Request) : F ≤ satisfy F r := by
  unfold satisfy
  split_ifs with h
  · exact (request_extension F r h).choose_spec.1
  · exact le_rfl

lemma satisfy_spec (F : Cond) (r : Request) (h : Good F r) :
    ∃ C ∈ (satisfy F r).fam.members,
      ∃ e : LocalIso (r.fam.members : Set (Finset ℕ)) ((satisfy F r).fam.members : Set (Finset ℕ)) r.ground C,
        Set.EqOn e.pointMap r.total (r.anchor : Set ℕ) := by
  unfold satisfy
  rw [dif_pos h]
  exact (request_extension F r h).choose_spec.2

def process (F : Cond) (k : ℕ) : Cond :=
  match Encodable.decode (α := Request) k with
  | none => F
  | some r => satisfy F r

lemma le_process (F : Cond) (k : ℕ) : F ≤ process F k := by
  unfold process
  split
  · exact le_rfl
  · exact le_satisfy _ _

def nextStage (t : ℕ) (F : Cond) : Cond :=
  let G := process F (Nat.unpair t).1
  enlarge G (insert t G.ground) (Finset.subset_insert _ _)

lemma le_nextStage (t : ℕ) (F : Cond) : F ≤ nextStage t F :=
  (le_process F (Nat.unpair t).1).trans (le_enlarge _ _ (Finset.subset_insert t _))

lemma nextStage_point (t : ℕ) (F : Cond) : t ∈ (nextStage t F).ground :=
  Finset.mem_insert_self _ _

def stage : ℕ → Cond
  | 0 => emptyCond
  | t+1 => nextStage t (stage t)

lemma stage_mono : Monotone stage :=
  monotone_nat_of_le_succ (fun t => le_nextStage t (stage t))

lemma point_future (x n : ℕ) (h : x < n) : x ∈ (stage n).ground :=
  (stage_mono (Nat.succ_le_of_lt h)).1 (nextStage_point x (stage x))

lemma finite_cover (T : Finset ℕ) : T ⊆ (stage (T.sup id + 1)).ground := by
  intro x hx
  exact point_future x _ (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))

def limitFamily : Set (Finset ℕ) := {T | ∃ n, T ∈ (stage n).fam.members}

lemma limit_countable : limitFamily.Countable := Set.to_countable _

lemma limit_empty : ∅ ∈ limitFamily := ⟨0,(stage 0).fam.empty_mem⟩

lemma limit_inter : ∀ S ∈ limitFamily, ∀ T ∈ limitFamily, S ∩ T ∈ limitFamily := by
  rintro S ⟨m,hS⟩ T ⟨n,hT⟩
  refine ⟨max m n, (stage (max m n)).fam.inter_mem ?_ ?_⟩
  · exact member_mono (stage_mono (le_max_left _ _)) hS
  · exact member_mono (stage_mono (le_max_right _ _)) hT

lemma limit_principal (n : ℕ) (T : Finset ℕ) (hT : T ⊆ (stage n).ground) :
    T ∈ limitFamily ↔ T ∈ (stage n).fam.members := by
  constructor
  · rintro ⟨m,hm⟩
    rcases le_total m n with hmn | hnm
    · exact member_mono (stage_mono hmn) hm
    · exact ((stage_mono hnm).2 T hT).mp hm
  · intro h
    exact ⟨n,h⟩

def GoodLimit (r : Request) : Prop :=
  r.anchor ∈ r.fam.members ∧ r.target ∈ limitFamily ∧
  Set.BijOn r.total (r.anchor : Set ℕ) (r.target : Set ℕ) ∧
  ∀ T : Finset ℕ, T ⊆ r.anchor → (T ∈ r.fam.members ↔ T.image r.total ∈ limitFamily)

lemma eventually_good (r : Request) (h : GoodLimit r) : ∃ N, ∀ n ≥ N, Good (stage n) r := by
  obtain ⟨N,hN⟩ := h.2.1
  refine ⟨N,?_⟩
  intro n hn
  have ht : r.target ∈ (stage n).fam.members := member_mono (stage_mono hn) hN
  refine ⟨h.1,ht,h.2.2.1,?_⟩
  intro T hT
  have hsub : T.image r.total ⊆ (stage n).ground := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (stage n).fam.subset_ground ht (h.2.2.1.mapsTo (hT hx))
  exact (h.2.2.2 T hT).trans (limit_principal n _ hsub)

def promote {P : Set (Finset ℕ)} {A C : Finset ℕ} (F : Cond) (n : ℕ) (hF : F ≤ stage n)
    (hC : C ∈ F.fam.members) (e : LocalIso P (F.fam.members : Set (Finset ℕ)) A C) :
    LocalIso P limitFamily A C where
  pointMap := e.pointMap
  bijOn := e.bijOn
  mem_iff T hT := by
    have hsub : T.image e.pointMap ⊆ F.ground := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact F.fam.subset_ground hC (e.bijOn.mapsTo (hT hx))
    have hi := (limit_principal n _ (hsub.trans hF.1)).trans (hF.2 _ hsub)
    exact (e.mem_iff T hT).trans hi.symm

lemma fulfill (r : Request) (h : GoodLimit r) :
    ∃ C ∈ limitFamily,
      ∃ e : LocalIso (r.fam.members : Set (Finset ℕ)) limitFamily r.ground C,
        Set.EqOn e.pointMap r.total (r.anchor : Set ℕ) := by
  obtain ⟨N,hN⟩ := eventually_good r h
  let k := Encodable.encode r
  let t := Nat.pair k N
  have hdec : Encodable.decode (α := Request) (Nat.unpair t).1 = some r := by
    simp [t,k]
  have hgood : Good (stage t) r := hN t (Nat.right_le_pair k N)
  obtain ⟨C,hC,e,he⟩ := satisfy_spec (stage t) r hgood
  have hsat : satisfy (stage t) r ≤ stage (t+1) := by
    have hp : process (stage t) (Nat.unpair t).1 = satisfy (stage t) r := by
      simp [process,hdec]
    have hstep : process (stage t) (Nat.unpair t).1 ≤ stage (t+1) :=
      le_enlarge _ _ (Finset.subset_insert t _)
    simpa only [hp] using hstep
  exact ⟨C,⟨t+1,member_mono hsat hC⟩,promote _ (t+1) hsat hC e,he⟩

lemma extension (A : Finset ℕ) (H : Fam A) (S : Finset ℕ) (hS : S ∈ H.members)
    (B : Finset ℕ) (hB : B ∈ limitFamily)
    (f : LocalIso (H.members : Set (Finset ℕ)) limitFamily S B) :
    ∃ C ∈ limitFamily,
      ∃ g : LocalIso (H.members : Set (Finset ℕ)) limitFamily A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ) := by
  let r : Request := ⟨A,H,S,B,fun x => f.pointMap x.val⟩
  have he : Set.EqOn r.total f.pointMap (S : Set ℕ) := by
    intro x hx
    change x ∈ S at hx
    simp [Request.total,r,hx]
  have hr : GoodLimit r := by
    refine ⟨hS,hB,he.bijOn_iff.mpr f.bijOn,?_⟩
    intro T hT
    have hi : T.image r.total = T.image f.pointMap := Finset.image_congr (fun x hx => he (hT hx))
    change T ∈ H.members ↔ T.image r.total ∈ limitFamily
    rw [hi]
    exact f.mem_iff T hT
  obtain ⟨C,hC,g,hg⟩ := fulfill r hr
  exact ⟨C,hC,g,fun x hx => (hg hx).trans (he hx)⟩

lemma universal (A : Finset ℕ) (H : Fam A) :
    ∃ B ∈ limitFamily, Nonempty (LocalIso (H.members : Set (Finset ℕ)) limitFamily A B) := by
  let f : LocalIso (H.members : Set (Finset ℕ)) limitFamily ∅ ∅ := {
    pointMap := id
    bijOn := by simpa only [Finset.coe_empty] using (Set.bijOn_empty (id : ℕ → ℕ))
    mem_iff := by
      intro T hT
      have he : T = ∅ := Finset.subset_empty.mp hT
      subst T
      simpa using iff_of_true H.empty_mem limit_empty }
  obtain ⟨B,hB,g,_⟩ := extension A H ∅ H.empty_mem ∅ limit_empty f
  exact ⟨B,hB,⟨g⟩⟩

lemma image_subset_of_bijOn {A B T : Finset ℕ} {P Q : Set (Finset ℕ)}
    (f : LocalIso P Q A B) (hT : T ⊆ A) : T.image f.pointMap ⊆ B := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact f.bijOn.mapsTo (hT hx)

def inverse {P Q : Set (Finset ℕ)} {A B : Finset ℕ} (f : LocalIso P Q A B) : LocalIso Q P B A where
  pointMap := Function.invFunOn f.pointMap (A : Set ℕ)
  bijOn := Set.BijOn.symm f.bijOn.invOn_invFunOn.symm f.bijOn
  mem_iff T hT := by
    let inv := Function.invFunOn f.pointMap (A : Set ℕ)
    have hi : Set.BijOn inv (B : Set ℕ) (A : Set ℕ) :=
      Set.BijOn.symm f.bijOn.invOn_invFunOn.symm f.bijOn
    have hsub : T.image inv ⊆ A := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hi.mapsTo (hT hx)
    have he : (T.image inv).image f.pointMap = T := by
      rw [Finset.image_image]
      calc
        _ = T.image id := Finset.image_congr (fun x hx => f.bijOn.invOn_invFunOn.2 (hT hx))
        _ = _ := Finset.image_id
    have hm := (f.mem_iff (T.image inv) hsub).symm
    simpa only [he] using hm

lemma inverse_left {P Q : Set (Finset ℕ)} {A B : Finset ℕ} (f : LocalIso P Q A B)
    {x : ℕ} (hx : x ∈ A) : (inverse f).pointMap (f.pointMap x) = x :=
  f.bijOn.invOn_invFunOn.1 hx

lemma inverse_right {P Q : Set (Finset ℕ)} {A B : Finset ℕ} (f : LocalIso P Q A B)
    {y : ℕ} (hy : y ∈ B) : f.pointMap ((inverse f).pointMap y) = y :=
  f.bijOn.invOn_invFunOn.2 hy

structure Part where
  dom : Finset ℕ
  ran : Finset ℕ
  dom_mem : dom ∈ limitFamily
  ran_mem : ran ∈ limitFamily
  iso : LocalIso limitFamily limitFamily dom ran

def Part.Ext (P Q : Part) : Prop := P.dom ⊆ Q.dom ∧ P.ran ⊆ Q.ran ∧
  Set.EqOn Q.iso.pointMap P.iso.pointMap (P.dom : Set ℕ)

instance : LE Part := ⟨Part.Ext⟩
instance : Preorder Part where
  le_refl P := ⟨Finset.Subset.rfl,Finset.Subset.rfl,fun _ _ => rfl⟩
  le_trans P Q R hPQ hQR := ⟨hPQ.1.trans hQR.1,hPQ.2.1.trans hQR.2.1,
    fun x hx => (hQR.2.2 (hPQ.1 hx)).trans (hPQ.2.2 hx)⟩

lemma extendPoint (P : Part) (x : ℕ) : ∃ Q : Part, P ≤ Q ∧ x ∈ Q.dom := by
  let n := (insert x P.dom).sup id + 1
  have hcover : insert x P.dom ⊆ (stage n).ground := finite_cover _
  have hdom : P.dom ⊆ (stage n).ground := Finset.subset_insert _ _ |>.trans hcover
  have hPdom : P.dom ∈ (stage n).fam.members :=
    (limit_principal n P.dom hdom).mp P.dom_mem
  let f : LocalIso ((stage n).fam.members : Set (Finset ℕ)) limitFamily P.dom P.ran := {
    pointMap := P.iso.pointMap
    bijOn := P.iso.bijOn
    mem_iff := fun T hT => (limit_principal n T (hT.trans hdom)).symm.trans (P.iso.mem_iff T hT) }
  obtain ⟨C,hC,e,he⟩ := extension (stage n).ground (stage n).fam P.dom hPdom P.ran P.ran_mem f
  let Q : Part := {
    dom := (stage n).ground
    ran := C
    dom_mem := ⟨n,(stage n).fam.ground_mem⟩
    ran_mem := hC
    iso := {
      pointMap := e.pointMap
      bijOn := e.bijOn
      mem_iff := fun T hT => (limit_principal n T hT).trans (e.mem_iff T hT) } }
  refine ⟨Q,⟨hdom,?_,he⟩,hcover (Finset.mem_insert_self _ _)⟩
  intro y hy
  obtain ⟨a,ha,hay⟩ := P.iso.bijOn.surjOn hy
  have hmap : e.pointMap a = P.iso.pointMap a := he ha
  rw [← hay,← hmap]
  exact e.bijOn.mapsTo (hdom ha)

def reverse (P : Part) : Part :=
  ⟨P.ran,P.dom,P.ran_mem,P.dom_mem,inverse P.iso⟩

lemma reverse_mono {P Q : Part} (h : P ≤ Q) : reverse P ≤ reverse Q := by
  refine ⟨h.2.1,h.1,?_⟩
  intro y hy
  have hx : (inverse P.iso).pointMap y ∈ P.dom := (inverse P.iso).bijOn.mapsTo hy
  have hmap : Q.iso.pointMap ((inverse P.iso).pointMap y) = y :=
    (h.2.2 hx).trans (inverse_right P.iso hy)
  change (inverse Q.iso).pointMap y = (inverse P.iso).pointMap y
  calc
    _ = (inverse Q.iso).pointMap (Q.iso.pointMap ((inverse P.iso).pointMap y)) := by rw [hmap]
    _ = _ := inverse_left Q.iso (h.1 hx)

lemma le_reverse_reverse (P : Part) : P ≤ reverse (reverse P) := by
  refine ⟨Finset.Subset.rfl,Finset.Subset.rfl,?_⟩
  intro x hx
  change (inverse (inverse P.iso)).pointMap x = P.iso.pointMap x
  have h := inverse_left (inverse P.iso) (P.iso.bijOn.mapsTo hx)
  rw [inverse_left P.iso hx] at h
  exact h

lemma extendBoth (P : Part) (x : ℕ) : ∃ Q : Part, P ≤ Q ∧ x ∈ Q.dom ∧ x ∈ Q.ran := by
  obtain ⟨Q,hPQ,hxQ⟩ := extendPoint P x
  obtain ⟨R,hQR,hxR⟩ := extendPoint (reverse Q) x
  exact ⟨reverse R,hPQ.trans ((le_reverse_reverse Q).trans (reverse_mono hQR)),hQR.2.1 hxQ,hxR⟩

def grow (P : Part) (x : ℕ) : Part := (extendBoth P x).choose

lemma grow_spec (P : Part) (x : ℕ) : P ≤ grow P x ∧ x ∈ (grow P x).dom ∧ x ∈ (grow P x).ran :=
  (extendBoth P x).choose_spec

def isoChain (P : Part) : ℕ → Part
  | 0 => P
  | n+1 => grow (isoChain P n) n

lemma isoChain_mono (P : Part) : Monotone (isoChain P) :=
  monotone_nat_of_le_succ (fun n => (grow_spec (isoChain P n) n).1)

lemma chain_dom (P : Part) (x n : ℕ) (h : x < n) : x ∈ (isoChain P n).dom :=
  (isoChain_mono P (Nat.succ_le_of_lt h)).1 (grow_spec (isoChain P x) x).2.1

lemma chain_ran (P : Part) (x n : ℕ) (h : x < n) : x ∈ (isoChain P n).ran :=
  (isoChain_mono P (Nat.succ_le_of_lt h)).2.1 (grow_spec (isoChain P x) x).2.2

def sigmaFun (P : Part) (x : ℕ) : ℕ := (isoChain P (x+1)).iso.pointMap x

lemma sigma_agrees (P : Part) (n x : ℕ) (hx : x ∈ (isoChain P n).dom) :
    sigmaFun P x = (isoChain P n).iso.pointMap x := by
  let m := max n (x+1)
  have hnm : isoChain P n ≤ isoChain P m := isoChain_mono P (le_max_left _ _)
  have hxm : isoChain P (x+1) ≤ isoChain P m := isoChain_mono P (le_max_right _ _)
  exact (hxm.2.2 (chain_dom P x (x+1) (by omega))).symm.trans (hnm.2.2 hx)

lemma sigma_injective (P : Part) : Function.Injective (sigmaFun P) := by
  intro x y hxy
  let n := max (x+1) (y+1)
  have hx : x ∈ (isoChain P n).dom := chain_dom P x n (by dsimp [n]; omega)
  have hy : y ∈ (isoChain P n).dom := chain_dom P y n (by dsimp [n]; omega)
  apply (isoChain P n).iso.bijOn.injOn hx hy
  rw [← sigma_agrees P n x hx,← sigma_agrees P n y hy]
  exact hxy

lemma sigma_surjective (P : Part) : Function.Surjective (sigmaFun P) := by
  intro y
  have hy : y ∈ (isoChain P (y+1)).ran := chain_ran P y (y+1) (by omega)
  obtain ⟨x,hx,hxy⟩ := (isoChain P (y+1)).iso.bijOn.surjOn hy
  exact ⟨x,(sigma_agrees P (y+1) x hx).trans hxy⟩

def sigma (P : Part) : Equiv.Perm ℕ := Equiv.ofBijective (sigmaFun P)
  ⟨sigma_injective P,sigma_surjective P⟩

lemma sigma_initial (P : Part) : Set.EqOn (sigma P) P.iso.pointMap (P.dom : Set ℕ) := by
  intro x hx
  exact sigma_agrees P 0 x hx

lemma sigma_preserves (P : Part) (T : Finset ℕ) : T ∈ limitFamily ↔ T.image (sigma P) ∈ limitFamily := by
  let n := T.sup id + 1
  have hsub : T ⊆ (isoChain P n).dom := by
    intro x hx
    exact chain_dom P x n (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have he : T.image (sigma P) = T.image (isoChain P n).iso.pointMap :=
    Finset.image_congr (fun x hx => sigma_agrees P n x (hsub hx))
  rw [he]
  exact (isoChain P n).iso.mem_iff T hsub

lemma homogeneous (A : Finset ℕ) (hA : A ∈ limitFamily) (B : Finset ℕ) (hB : B ∈ limitFamily)
    (f : LocalIso limitFamily limitFamily A B) :
    ∃ σ : Equiv.Perm ℕ, Set.EqOn σ f.pointMap (A : Set ℕ) ∧
      ∀ T : Finset ℕ, T ∈ limitFamily ↔ T.image σ ∈ limitFamily := by
  let P : Part := ⟨A,B,hA,hB,f⟩
  exact ⟨sigma P,sigma_initial P,sigma_preserves P⟩

lemma whole :
    ∃ U : Set (Finset ℕ),
      U.Countable ∧ ∅ ∈ U ∧ (∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) ∧
      (∀ (A : Finset ℕ) (F : Fam A),
        ∃ B ∈ U, Nonempty (LocalIso (F.members : Set (Finset ℕ)) U A B)) ∧
      (∀ (A : Finset ℕ) (F : Fam A) (S : Finset ℕ), S ∈ F.members →
        ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
          ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
            Set.EqOn g.pointMap f.pointMap (S : Set ℕ)) ∧
      (∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
        ∃ σ : Equiv.Perm ℕ,
          Set.EqOn σ f.pointMap (A : Set ℕ) ∧
          ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U) := by
  exact ⟨limitFamily,limit_countable,limit_empty,limit_inter,universal,extension,homogeneous⟩

end
end D8Closure

theorem OMA.solution : type_of% @OMA.S_mo_513538.main := by
  exact D8Closure.whole
