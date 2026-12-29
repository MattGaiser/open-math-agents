import OMAReductions.R_arxiv_2407_01198_R1

/-!
A one-step loss bound for Diwan's problem and a necessary condition for equality.
The two open cases are stated below. We work with the original vertex and edge weights.
-/
namespace OMA.R_arxiv_2407_01198_R1_H2_R1

open SimpleGraph Finset OMA.S_arxiv_2407_01198
variable {V A : Type} [DecidableEq V] [AddCommGroup A] {G : SimpleGraph V}
  (wv : V → A) (we : Sym2 V → A)


omit [DecidableEq V] in
lemma cost_step {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    (((Walk.cons h p).support.tail.map wv).sum + ((Walk.cons h p).edges.map we).sum) = (we s(x,y) + wv y) + ((p.support.tail.map wv).sum + (p.edges.map we).sum) := by
  cases p <;> simp [Walk.support_cons, Walk.edges_cons] <;> abel

omit [DecidableEq V] in
lemma cost_end {x y z : V} (p : G.Walk x y) (h : G.Adj y z) :
    (((p.concat h).support.tail.map wv).sum + ((p.concat h).edges.map we).sum) = ((p.support.tail.map wv).sum + (p.edges.map we).sum) + (we s(y,z) + wv z) := by
  cases p <;> simp [Walk.support_concat, Walk.edges_concat, List.concat_eq_append,
    Walk.support_cons, Walk.edges_cons] <;> abel

/-- Grow a simple path along a relation without immediate reversals. The predicate Q
records just the implication of following the arcs, including on each suffix. -/
lemma circuit [Fintype V] (T : Finset V) (D : V → V → Prop)
    (Q : V → V → A → Prop)
    (sub : ∀ x y, D x y → G.Adj x y)
    (start : ∃ x ∈ T, ∃ y ∈ T, D x y)
    (more : ∀ x ∈ T, ∀ y ∈ T, D x y → ∃ z ∈ T, D y z ∧ z ≠ x)
    (one : ∀ x y, D x y → Q x y ((we s(x,y) + wv y)))
    (step : ∀ x y z a, Q x y a → D y z → Q x z (a + (we s(y,z) + wv z))) :
    ∃ b ∈ T, ∃ x, ∃ c : G.Walk x x, c.IsCycle ∧ Q b b (cycleWeight G wv we c) := by
  classical
  let good := fun (S : Finset V) => ∃ x ∈ T, ∃ y ∈ T, D x y ∧ y ∈ S ∧
    ∀ z ∈ S, z ≠ y → ∃ p : G.Walk z y, p.IsPath ∧
      (∀ u ∈ p.support, u ∈ S) ∧ Q z y (((p.support.tail.map wv).sum + (p.edges.map we).sum)) ∧ (s(z,y) ∈ p.edges → z = x)
  have init : (univ.filter good).Nonempty := by
    obtain ⟨x,hx,y,hy,d⟩ := start
    exact ⟨{y}, mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,d,by simp,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card init
  obtain ⟨x,hx,y,hy,d,ys,paths⟩ := (mem_filter.mp hS).2
  obtain ⟨z,hz,dz,zx⟩ := more x hx y hy d
  have e := sub y z dz
  by_cases zs : z ∈ S
  · obtain ⟨p,hp,_,hq,he⟩ := paths z zs e.ne.symm
    refine ⟨z, hz, y, .cons e p, (Walk.cons_isCycle_iff p e).mpr ⟨hp,?_⟩,?_⟩
    · rw [Sym2.eq_swap]
      exact fun h => zx (he h)
    · -- Use the cyclic order starting at z for the predicate.
      change Q z z ((((Walk.cons e p).support.tail.map wv).sum + ((Walk.cons e p).edges.map we).sum))
      rw [cost_step]
      rw [add_comm]
      exact step z y z _ hq dz
  · have hg : good (insert z S) := by
      refine ⟨y,hy,z,hz,dz,mem_insert_self _ _,?_⟩
      intro u hus uz
      have us := (mem_insert.mp hus).resolve_left uz
      by_cases uy : u = y
      · subst u
        refine ⟨.cons e .nil, by simp [e.ne], ?_, ?_, fun _ => rfl⟩
        · simp [ys]
        · rw [cost_step]
          simpa using one y z dz
      obtain ⟨p,hp,hsub,hq,_⟩ := paths u us uy
      refine ⟨p.concat e, hp.concat (fun h => zs (hsub z h)) e, ?_, ?_, ?_⟩
      · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro v (hv|rfl)
        · exact mem_insert_of_mem (hsub v hv)
        · exact mem_insert_self _ _
      · rw [cost_end]
        exact step u y z _ hq dz
      · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (h|h)
        · exact (zs (hsub z (p.snd_mem_support_of_mem_edges h))).elim
        · rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
          · exact h
          · exact (uz h).elim
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem zs] at this
    omega

variable [Fintype V] [DecidableEq A] (C : Finset A)
  (hc : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ∈ C)
  (free : ∀ r g : A, (∀ n : ℕ, r + n • g ∈ C) → g = 0)
  (nz : (0 : A) ∉ C)

omit [DecidableEq A] in
include free in
lemma fixed_set {S : Finset A} {g : A} (ne : S.Nonempty)
    (fit : ∃ a, ∀ r ∈ S, r + a ∈ C)
    (tr : ∀ r ∈ S, r + g ∈ S) : g = 0 := by
  obtain ⟨r,hr⟩ := ne
  obtain ⟨a,ha⟩ := fit
  apply free (r + a)
  intro n
  have hn : r + n • g ∈ S := by
    induction n with
    | zero => simpa using hr
    | succ n ih => simpa [succ_nsmul, add_assoc] using tr _ ih
  rw [add_right_comm]
  exact ha _ hn

variable (D : V → V → Prop) (sub : ∀ x y, D x y → G.Adj x y)
  (anti : ∀ x y, D x y → D y x → (we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0)

include hc free nz sub anti in
lemma sink (U : Finset V) (R : V → Finset A)
    (ne : ∃ x ∈ U, (R x).Nonempty)
    (fit : ∀ x ∈ U, ∃ a, ∀ r ∈ R x, r + a ∈ C) :
    ∃ v ∈ U, ∀ y ∈ U, D y v →
      (R y).card < ((R y) ∪ (R v).image (fun r => r + (we s(v,y) + wv y))).card := by
  classical
  let F := fun x y => D y x ∧ ∀ r ∈ R x, r + (we s(x,y) + wv y) ∈ R y
  obtain ⟨w,hw,pw⟩ := ne
  obtain ⟨m,hm,top⟩ := exists_max_image U (fun x => (R x).card) ⟨w,hw⟩
  let T := U.filter (fun x => (R m).card ≤ (R x).card)
  have mt : m ∈ T := mem_filter.mpr ⟨hm,le_rfl⟩
  have nt : ∀ x ∈ T, (R x).Nonempty := by
    intro x hx
    exact card_pos.mp ((card_pos.mpr pw).trans_le ((top w hw).trans (mem_filter.mp hx).2))
  by_contra! fail
  have out : ∀ x ∈ T, ∃ y ∈ T, F x y := by
    intro x hx
    obtain ⟨y,hy,d,le⟩ := fail x (mem_filter.mp hx).1
    let S := (R x).image (fun r => r + (we s(x,y) + wv y))
    have he : R y = R y ∪ S := eq_of_subset_of_card_le subset_union_left le
    have hs : S ⊆ R y := he.symm ▸ (show S ⊆ R y ∪ S from subset_union_right)
    have le' := card_le_card hs
    dsimp [S] at le'
    rw [card_image_of_injective _ (add_left_injective _)] at le'
    exact ⟨y, mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.trans le'⟩, d, image_subset_iff.mp hs⟩
  have more : ∀ x ∈ T, ∀ y ∈ T, F x y → ∃ z ∈ T, F y z ∧ z ≠ x := by
    intro x hx y hy f
    obtain ⟨z,hz,hf⟩ := out y hy
    refine ⟨z,hz,hf,?_⟩
    rintro rfl
    apply anti _ _ hf.1 f.1
    apply fixed_set C free (nt z hx) (fit z (mem_filter.mp hx).1)
    intro r hr
    rw [← add_assoc]
    exact hf.2 _ (f.2 _ hr)
  let Q := fun x y a => ∀ r ∈ R x, r + a ∈ R y
  obtain ⟨b,hb,u,c,hc',hq⟩ := circuit wv we T F Q
    (fun x y f => (sub y x f.1).symm) ⟨m,mt,out m mt⟩ more
    (fun _ _ f => f.2) (by
      intro x y z a h f r hr
      rw [← add_assoc]
      exact f.2 _ (h _ hr))
  have eq := fixed_set C free (nt b hb) (fit b (mem_filter.mp hb).1) hq
  exact nz (eq ▸ hc u c hc')

include hc in
lemma leaf [DecidableRel G.Adj] (two : ∀ g ∈ C, g + g ≠ 0)
    (T : Finset V) (nt : T.Nonempty) :
    ∃ x ∈ T, (T.filter (fun y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0)).card ≤ 1 := by
  classical
  let F := fun x y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0
  by_contra! fail
  have out : ∀ y ∈ T, ∀ x, ∃ z ∈ T, F y z ∧ z ≠ x := by
    intro y hy x
    by_contra! hn
    have h : T.filter (F y) ⊆ {x} := by
      intro z hz
      obtain ⟨hz',f⟩ := mem_filter.mp hz
      exact mem_singleton.mpr (hn z hz' f)
    exact (not_le.mpr (fail y hy)) ((card_le_card h).trans (by simp))
  obtain ⟨v,hv⟩ := nt
  obtain ⟨w,hw,f,_⟩ := out v hv v
  let Q := fun x y (a : A) => a + a + wv x = wv y
  obtain ⟨b,_,u,c,hc',hq⟩ := circuit wv we T F Q
    (fun _ _ e => e.1) ⟨v,hv,w,hw,f⟩ (fun x _ y hy _ => out y hy x)
    (by
      intro x y d
      have h := d.2
      rw [show s(y,x) = s(x,y) from Sym2.eq_swap] at h
      dsimp [Q]
      calc
        _ = ((we s(x,y) + wv y) + (we s(x,y) + wv x)) + wv y := by abel
        _ = _ := by rw [h,zero_add])
    (by
      intro x y z a q d
      have h := d.2
      rw [show s(z,y) = s(y,z) from Sym2.eq_swap] at h
      dsimp [Q] at q ⊢
      calc
        _ = (a + a + wv x) + ((we s(y,z) + wv z) + (we s(y,z) + wv y)) - wv y + wv z := by abel
        _ = _ := by rw [q,h,add_zero,sub_self,zero_add])
  exact two _ (hc u c hc') (by dsimp [Q] at hq; exact add_right_cancel (hq.trans (zero_add _).symm))

variable [DecidableRel D] [DecidableRel G.Adj]

/- Seed the offsets with paths going out along ba. The new live set omits a and b. -/
omit [Fintype V] [DecidableEq A] in
include hc sub in
lemma seed (B : Finset V) {a b : V} (ha : a ∈ B) (hb : b ∈ B) (e : G.Adj a b)
    (deg : ∀ x ∈ B, x ≠ a → x ≠ b → C.card + 2 ≤ (B.filter (D x)).card)
    (db : 2 ≤ (B.filter (G.Adj b)).card) :
    let U := (B.erase a).erase b
    (∃ x ∈ U, G.Adj x b) ∧
    ∃ R : V → Finset A,
      (∀ x ∈ U, C.card + 2 ≤ (R x).card + ((insert b U).filter (D x)).card) ∧
      (∀ x ∈ U, ∀ p : G.Walk x b, p.IsPath → (∀ u ∈ p.support, u ∈ insert b U) →
        ∀ r ∈ R x, r + ((p.support.tail.map wv).sum + (p.edges.map we).sum) ∈ C) := by
  classical
  intro U
  have bu : insert b U = B.erase a := insert_erase (mem_erase.mpr ⟨e.ne.symm,hb⟩)
  constructor
  · by_contra! h
    have hsub : B.filter (G.Adj b) ⊆ {a} := by
      intro x hx
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      apply mem_singleton.mpr
      by_contra xa
      exact h x (mem_erase.mpr ⟨ex.ne.symm,mem_erase.mpr ⟨xa,hx⟩⟩) ex.symm
    have := card_le_card hsub
    simp only [card_singleton] at this
    omega
  · let R := fun x => if G.Adj a x then ({(we s(b,a) + wv a) + (we s(a,x) + wv x)} : Finset A) else ∅
    refine ⟨R,?_,?_⟩
    · intro x hx
      obtain ⟨xb,hx⟩ := mem_erase.mp hx
      obtain ⟨xa,hx⟩ := mem_erase.mp hx
      have dx := deg x hx xa xb
      rw [bu, filter_erase]
      by_cases d : D x a
      · have h := card_erase_add_one (mem_filter.mpr ⟨ha,d⟩ : a ∈ B.filter (D x))
        simp only [R, if_pos (sub x a d).symm, card_singleton]
        omega
      · rw [erase_eq_of_notMem (by simp [d])]
        omega
    · intro x hx p hp hs r hr
      have xa : a ∉ p.support := by
        intro h
        have h' := hs a h
        rw [bu] at h'
        exact notMem_erase _ _ h'
      by_cases ax : G.Adj a x
      · simp only [R,if_pos ax,mem_singleton] at hr
        subst r
        obtain ⟨hcy,eq⟩ := OMA.R_arxiv_2407_01198_R1.cons_concat_isCycle_and_weight
          wv we p hp (mem_erase.mp hx).1 xa ax e.symm
        have h := hc a _ hcy
        rw [eq] at h
        have ps : (p.support.map wv).sum = wv x + (p.support.tail.map wv).sum := by
          cases p <;> simp
        rw [ps] at h
        convert h using 1
        abel
      · simp [R,ax] at hr

/- The live set shrinks at every call. All future simple paths from x to t must
send the offsets at x into the cycle spectrum. -/
include hc free nz sub anti in
lemma process (U : Finset V) (t : V) (ht : t ∉ U) (link : ∃ x ∈ U, G.Adj x t)
    (R : V → Finset A)
    (deg : ∀ x ∈ U, (∃ a, ∀ r ∈ R x, r + a ∈ C) →
        C.card + 2 ≤ (R x).card + ((insert t U).filter (D x)).card)
    (safe : ∀ x ∈ U, ∀ p : G.Walk x t, p.IsPath → (∀ u ∈ p.support, u ∈ insert t U) →
        ∀ r ∈ R x, r + ((p.support.tail.map wv).sum + (p.edges.map we).sum) ∈ C) : False := by
  classical
  induction U using Finset.strongInductionOn generalizing t R with
  | _ U ih =>
    have fitNext : ∀ x ∈ U, G.Adj x t → ∃ a, ∀ r ∈ R x, r + a ∈ C := by
      intro x hx e
      exact ⟨_,safe x hx (.cons e .nil) (by simp [e.ne]) (by simp [hx])⟩
    have nextTwo : ∀ x ∈ U, G.Adj x t → 2 ≤ ((insert t U).filter (D x)).card := by
      intro x hx e
      have f := fitNext x hx e
      have h := deg x hx f
      obtain ⟨a,ha⟩ := f
      have le := card_le_card (show (R x).image (fun r => r + a) ⊆ C from image_subset_iff.mpr ha)
      rw [card_image_of_injective _ (add_left_injective _)] at le
      omega
    obtain ⟨b,hb,eb⟩ := link
    by_cases empty : ∀ x ∈ U, R x = ∅
    · have de : ∀ x ∈ U, C.card + 2 ≤ ((insert t U).filter (D x)).card := by
        intro x hx
        simpa [empty x hx] using deg x hx ⟨0, by simp [empty x hx]⟩
      obtain ⟨nl,S,sd,ss⟩ := seed wv we C hc D sub (insert t U) (mem_insert_self _ _)
        (mem_insert_of_mem hb) eb.symm
        (fun x hx xt _ => de x ((mem_insert.mp hx).resolve_left xt))
        ((nextTwo b hb eb).trans (card_le_card (by
          intro y h
          exact mem_filter.mpr ⟨(mem_filter.mp h).1,sub _ _ (mem_filter.mp h).2⟩)))
      rw [erase_insert ht] at nl sd ss
      exact ih _ (erase_ssubset hb) b (notMem_erase _ _) nl S (fun x hx _ => sd x hx) ss
    by_cases uniq : ∀ x ∈ U, G.Adj x t → x = b
    · have nb : ∃ x ∈ U.erase b, G.Adj x b := by
        by_contra! hn
        have le : (insert t U).filter (D b) ⊆ {t} := by
          intro x hx
          obtain ⟨hx,dx⟩ := mem_filter.mp hx
          have ex := (sub _ _ dx).symm
          apply mem_singleton.mpr
          exact (mem_insert.mp hx).resolve_right (fun h => hn x (mem_erase.mpr ⟨ex.ne,h⟩) ex)
        exact (show ¬ 2 ≤ ({t} : Finset V).card by simp) ((nextTwo b hb eb).trans (card_le_card le))
      let S := fun x => (R x).image (fun r => r + (we s(b,t) + wv t))
      refine ih _ (erase_ssubset hb) b (notMem_erase _ _) nb S ?_ ?_
      · intro x hx f
        obtain ⟨xb,xu⟩ := mem_erase.mp hx
        obtain ⟨a,ha⟩ := f
        have d := deg x xu ⟨(we s(b,t) + wv t) + a, fun r hr => by
          rw [← add_assoc]
          exact ha _ (mem_image_of_mem _ hr)⟩
        have dn : ¬ D x t := fun h => xb (uniq x xu (sub _ _ h))
        rw [filter_insert, if_neg dn] at d
        dsimp [S]
        rw [card_image_of_injective _ (add_left_injective _), insert_erase hb]
        exact d
      · intro x hx p hp hs r hr
        rw [insert_erase hb] at hs
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
        have h := safe x (mem_of_mem_erase hx) (p.concat eb)
          (hp.concat (fun h => ht (hs t h)) eb) (by
            simp only [Walk.support_concat,List.mem_append,List.mem_singleton]
            rintro y (hy|rfl)
            · exact mem_insert_of_mem (hs y hy)
            · exact mem_insert_self _ _) u hu
        rw [cost_end] at h
        rwa [add_assoc, add_comm ((we s(b,t) + wv t))]
    have pick : ∃ v ∈ U, ∀ y ∈ U, D y v →
        (∃ a, ∀ r ∈ R v, r + a ∈ C) →
        (R y).card < (R y ∪ (R v).image (fun r => r + (we s(v,y) + wv y))).card := by
      by_cases fit : ∀ x ∈ U, ∃ a, ∀ r ∈ R x, r + a ∈ C
      · push Not at empty
        obtain ⟨x,hx,h⟩ := empty
        obtain ⟨v,hv,hg⟩ := sink wv we C hc free nz D sub anti U R
          ⟨x,hx,h⟩ fit
        exact ⟨v,hv,fun y hy d _ => hg y hy d⟩
      · rw [not_forall] at fit
        obtain ⟨v,h⟩ := fit
        rw [Classical.not_imp] at h
        exact ⟨v,h.1,fun _ _ _ f => (h.2 f).elim⟩
    obtain ⟨v,hv,hg⟩ := pick
    have link' : ∃ x ∈ U.erase v, G.Adj x t := by
      by_cases bv : b = v
      · subst v
        push Not at uniq
        obtain ⟨x,hx,e,xb⟩ := uniq
        exact ⟨x,mem_erase.mpr ⟨xb,hx⟩,e⟩
      exact ⟨b,mem_erase.mpr ⟨bv,hb⟩,eb⟩
    let S := fun x => if D x v then R x ∪ (R v).image (fun r => r + (we s(v,x) + wv x)) else R x
    refine ih _ (erase_ssubset hv) t (fun h => ht (mem_of_mem_erase h)) link' S ?_ ?_
    · intro x hx f
      have xu := mem_of_mem_erase hx
      obtain ⟨a,ha⟩ := f
      have de := deg x xu ⟨a, fun r hr => ha _ (by by_cases d : D x v <;> simp [S,d,hr])⟩
      have vt : v ≠ t := fun e => ht (e ▸ hv)
      rw [← erase_insert_of_ne vt.symm,filter_erase]
      by_cases d : D x v
      · have h := hg x xu d ⟨(we s(v,x) + wv x) + a, fun r hr => by
          rw [← add_assoc]
          apply ha
          simp only [S,if_pos d]
          exact mem_union_right _ (mem_image_of_mem _ hr)⟩
        have drop := card_erase_add_one (mem_filter.mpr ⟨mem_insert_of_mem hv,d⟩ :
          v ∈ (insert t U).filter (D x))
        simp only [S,if_pos d]
        omega
      · rw [erase_eq_of_notMem (by simp [d])]
        simpa [S,d] using de
    · intro x hx p hp hs r hr
      have hs' : ∀ u ∈ p.support, u ∈ insert t U := by
        intro u hu
        exact insert_subset_insert t (erase_subset _ _) (hs u hu)
      have old := safe x (mem_of_mem_erase hx) p hp hs'
      by_cases d : D x v
      · simp only [S,if_pos d,mem_union,mem_image] at hr
        rcases hr with hr | ⟨a,ha,rfl⟩
        · exact old _ hr
        have vn : v ∉ p.support := by
          intro h
          have eq := (mem_insert.mp (hs v h)).resolve_right (notMem_erase _ _)
          exact ht (eq ▸ hv)
        have h := safe v hv (.cons (sub _ _ d).symm p) (hp.cons vn) (by
          simp only [Walk.support_cons,List.mem_cons]
          rintro u (rfl|hu)
          · exact mem_insert_of_mem hv
          · exact hs' u hu) a ha
        rwa [cost_step,← add_assoc] at h
      · exact old _ (by simpa [S,d] using hr)

/- Peel vertices in the order in which neutral edges to later vertices can be lost.
All vertices outside T are ranked zero. -/
lemma peel (T : Finset V) (k : ℕ)
    (h : ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S,
      k ≤ (univ.filter (fun y => G.Adj x y ∧ ((we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 ∨ y ∉ S))).card) :
    ∃ f : V → ℕ, (∀ x ∉ T, f x = 0) ∧ ∀ x ∈ T,
      k ≤ (univ.filter (fun y => G.Adj x y ∧ ((we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 ∨ f y < f x))).card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨x,hx,dx⟩ := h T (Subset.refl _) ne
      obtain ⟨f,hf,df⟩ := ih _ (erase_ssubset hx)
        (fun S hs => h S (hs.trans (erase_subset _ _)))
      let g := fun y => if y ∈ T then f y + 1 else 0
      refine ⟨g,fun y hy => by simp [g,hy],?_⟩
      intro y hy
      by_cases yx : y = x
      · subst y
        refine dx.trans (card_le_card ?_)
        intro z hz
        obtain ⟨m,e,dis⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨m,e,dis.imp_right (fun hn => by simp [g,hn,hx])⟩
      · refine (df y (mem_erase.mpr ⟨yx,hy⟩)).trans (card_le_card ?_)
        intro z hz
        obtain ⟨m,e,dis⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨m,e,dis.imp_right ?_⟩
        intro lt
        by_cases zt : z ∈ T <;> simp [g,zt,hy,lt]
    · exact ⟨fun _ => 0,fun _ _ => rfl, fun y hy => (ne ⟨y,hy⟩).elim⟩

include hc free nz in
lemma obstruction {a b : V} (e : G.Adj a b) (db : 2 ≤ G.degree b) :
    ∃ T : Finset V, T.Nonempty ∧ a ∉ T ∧ b ∉ T ∧
      ∀ x ∈ T, G.degree x ≤ C.card + 1 +
        (T.filter (fun y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0)).card := by
  classical
  let U := ((univ : Finset V).erase a).erase b
  by_contra! fail
  have h : ∀ S ⊆ U, S.Nonempty → ∃ x ∈ S,
      C.card + 2 ≤ (univ.filter (fun y => G.Adj x y ∧ ((we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 ∨ y ∉ S))).card := by
    intro S hs ns
    obtain ⟨x,hx,dx⟩ := fail S ns
      (fun ha => notMem_erase _ _ (mem_of_mem_erase (hs ha)))
      (fun hb => notMem_erase _ _ (hs hb))
    refine ⟨x,hx,?_⟩
    let P := fun y => (we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 ∨ y ∉ S
    have eq := card_filter_add_card_filter_not (s := G.neighborFinset x) P
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      filter_filter, filter_filter] at eq
    have oth : univ.filter (fun y => G.Adj x y ∧ ¬ P y) =
        S.filter (fun y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0) := by
      ext y
      simp [P]
      tauto
    rw [oth] at eq
    rw [← eq] at dx
    change C.card + 2 ≤ (univ.filter (fun y => G.Adj x y ∧ P y)).card
    omega
  obtain ⟨f,_,df⟩ := peel wv we (G := G) U _ h
  let E := fun x y => G.Adj x y ∧ ((we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 ∨ f y < f x)
  have se : ∀ x y, E x y → G.Adj x y := fun _ _ d => d.1
  have an : ∀ x y, E x y → E y x → (we s(x,y) + wv y) + (we s(y,x) + wv x) ≠ 0 := by
    intro x y d d' eq
    have lt := d.2.resolve_left (not_not.mpr eq)
    have gt := d'.2.resolve_left (not_not.mpr (by rw [add_comm,eq]))
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at db
  obtain ⟨nl,R,dr,sr⟩ := seed wv we C hc E se univ (mem_univ _) (mem_univ _) e
    (fun x hx xa xb => df x (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩)) db
  exact process wv we C hc free nz E se an U b (notMem_erase _ _) nl R (fun x hx _ => dr x hx) sr

variable [Fintype A]

include nz in
lemma prime_free (pr : (Fintype.card A).Prime) (r g : A)
    (h : ∀ n : ℕ, r + n • g ∈ C) : g = 0 := by
  have lt : C.card < Fintype.card A := (card_lt_iff_ne_univ C).mpr
    (fun he => nz (he.symm ▸ mem_univ _))
  rcases pr.eq_one_or_self_of_dvd _ (addOrderOf_dvd_card (x := g)) with e|e
  · simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf g ∣ 1 by rw [e]))
  have le : (range (addOrderOf g)).card ≤ C.card := by
    apply card_le_card_of_injOn (fun n : ℕ => r + n • g)
    · exact fun n _ => h n
    · intro i hi j hj eq
      exact nsmul_injOn_Iio_addOrderOf (x := g) (mem_range.mp hi) (mem_range.mp hj)
        (add_left_cancel eq)
  rw [card_range,e] at le
  omega

include free in
lemma full_prime (hk : 3 ≤ Fintype.card A) (h : ∀ g : A, g ≠ 0 → g ∈ C) :
    (Fintype.card A).Prime := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show Fintype.card A ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_addOrderOf_dvd_card p d
  by_cases ep : p = Fintype.card A
  · exact ep ▸ hp
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d) ep
  let S := (range p).image (fun n : ℕ => -(n • g))
  have sc : S.card < Fintype.card A := card_image_le.trans_lt (by rwa [card_range])
  have nr : ∃ r, r ∉ S := by
    by_contra! hn
    exact (card_lt_iff_ne_univ S).mp sc (eq_univ_of_forall hn)
  obtain ⟨r,hr⟩ := nr
  have gz : g = 0 := by
    apply free r
    intro n
    apply h
    intro eq
    apply hr
    have en : (n % p) • g = n • g := by
      rw [nsmul_eq_nsmul_iff_modEq,hg]
      exact Nat.mod_modEq _ _
    exact mem_image.mpr ⟨n % p,mem_range.mpr (Nat.mod_lt _ hp.pos),by
      rw [en,← eq_neg_of_add_eq_zero_left eq]⟩
  subst g
  simp at hg
  exact (hp.ne_one hg.symm).elim

/-- The sharp prime case. Away from each edge there is a nonempty set T
where every vertex needs its neutral neighbors in T to exceed degree p. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → (Fintype.card A).Prime →
    G.minDegree = Fintype.card A + 1 →
    (∀ g : A, g ≠ 0 → ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = g) →
    (∀ a b, G.Adj a b → ∃ T : Finset (Fin n), T.Nonempty ∧ a ∉ T ∧ b ∉ T ∧
      ∀ x ∈ T, G.degree x ≤ Fintype.card A +
        (T.filter (fun y => G.Adj x y ∧ (we s(x,y) + wv y) + (we s(y,x) + wv x) = 0)).card) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

/-- In composite order the spectrum must contain an entire nontrivial
cyclic coset, or a cycle weight of order two. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (wv : Fin n → A) (we : Sym2 (Fin n) → A),
    G.Connected → 3 ≤ Fintype.card A → ¬ (Fintype.card A).Prime →
    Fintype.card A + 1 ≤ G.minDegree → G.minDegree + 2 ≤ 2 * Fintype.card A →
    ((∃ r g : A, g ≠ 0 ∧ ∀ i : ℕ, ∃ u, ∃ c : G.Walk u u,
        c.IsCycle ∧ cycleWeight G wv we c = r + i • g) ∨
      (∃ g : A, g ≠ 0 ∧ g + g = 0 ∧ ∃ u, ∃ c : G.Walk u u,
        c.IsCycle ∧ cycleWeight G wv we c = g)) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = 0

theorem main : H1 → H2 → OMA.R_arxiv_2407_01198_R1.H2 := by
  classical
  intro sharp composite A _ _ n G _ wv we conn hk lo hi
  by_contra no
  let C : Finset A := univ.filter (fun g =>
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = g)
  have mem : ∀ g, g ∈ C ↔ ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ cycleWeight G wv we c = g :=
    fun _ => by simp [C]
  have hc : ∀ x (c : G.Walk x x), c.IsCycle → cycleWeight G wv we c ∈ C :=
    fun x c h => (mem _).mpr ⟨x,c,h,rfl⟩
  have nz : (0 : A) ∉ C := fun h => no ((mem _).mp h)
  have free : ∀ r g : A, (∀ i : ℕ, r + i • g ∈ C) → g = 0 := by
    by_cases pr : (Fintype.card A).Prime
    · exact prime_free C nz pr
    intro r g h
    by_contra gn
    exact no (composite A n G wv we conn hk pr lo hi
      (.inl ⟨r,g,gn,fun i => (mem _).mp (h i)⟩))
  have two : ∀ g ∈ C, g + g ≠ 0 := by
    intro g hg eq
    have gn : g ≠ 0 := fun e => nz (e ▸ hg)
    by_cases pr : (Fintype.card A).Prime
    · have dv : addOrderOf g ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simpa [two_nsmul])
      rcases pr.eq_one_or_self_of_dvd _ (addOrderOf_dvd_card (x := g)) with e|e
      · apply gn
        simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf g ∣ 1 by rw [e]))
      rw [e] at dv
      have := Nat.le_of_dvd (by decide : 0 < 2) dv
      omega
    exact no (composite A n G wv we conn hk pr lo hi
      (.inr ⟨g,gn,eq,(mem _).mp hg⟩))
  have deg : ∀ b, 2 ≤ G.degree b := fun b =>
    le_trans (by omega : 2 ≤ G.minDegree) (G.minDegree_le_degree b)
  obtain ⟨b⟩ := conn.nonempty
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.neighborFinset b).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by decide : 0 < 2) (deg b))
  have e := (G.mem_neighborFinset _ _ |>.mp ha).symm
  obtain ⟨T,nt,_,_,d⟩ := obstruction wv we C hc free nz e (deg b)
  obtain ⟨x,hx,leafx⟩ := leaf wv we C hc two T nt
  have dx := d x hx
  have mx := G.minDegree_le_degree x
  have lt : C.card < Fintype.card A := (card_lt_iff_ne_univ C).mpr
    (fun he => nz (he.symm ▸ mem_univ _))
  have sz : C.card + 1 = Fintype.card A := by omega
  have all : ∀ g : A, g ≠ 0 → g ∈ C := by
    have eq : C = univ.erase (0 : A) := by
      refine eq_of_subset_of_card_le (fun g h => mem_erase.mpr
        ⟨fun eq => nz (eq ▸ h),mem_univ _⟩) ?_
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega
    intro g gn
    rw [eq]
    exact mem_erase.mpr ⟨gn,mem_univ _⟩
  apply no
  apply sharp A n G wv we conn hk (full_prime C free hk all) (by omega)
    (fun g h => (mem g).mp (all g h))
  intro u v uv
  have h := obstruction wv we C hc free nz uv (deg v)
  rw [sz] at h
  exact h

end OMA.R_arxiv_2407_01198_R1_H2_R1
