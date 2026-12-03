import OMAStatements.S_mo_82810
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.Tactic

namespace D8Nonassoc
noncomputable section

inductive Tree where
  | leaf : Bool → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

def Tree.weight : Tree → ℕ
  | .leaf _ => 1
  | .fork a b => a.weight + b.weight + 1

def Normal : Tree → Prop
  | .leaf _ => True
  | .fork a b => Normal a ∧ Normal b ∧
    ¬(a = .leaf false ∧ b = .leaf false) ∧ ¬(a = .leaf true ∧ b = .leaf true)

abbrev Word := {t : Tree // Normal t}

def xWord : Word := ⟨.leaf false, trivial⟩
def yWord : Word := ⟨.leaf true, trivial⟩

lemma normal_fork (a b : Word) (hx : ¬(a = xWord ∧ b = xWord))
    (hy : ¬(a = yWord ∧ b = yWord)) : Normal (.fork a.val b.val) := by
  refine ⟨a.property,b.property,?_,?_⟩
  · rintro ⟨ha,hb⟩
    exact hx ⟨Subtype.ext ha,Subtype.ext hb⟩
  · rintro ⟨ha,hb⟩
    exact hy ⟨Subtype.ext ha,Subtype.ext hb⟩

def combine (a b : Word) : Word :=
  if hx : a = xWord ∧ b = xWord then xWord else
    if hy : a = yWord ∧ b = yWord then yWord else
      ⟨.fork a.val b.val,normal_fork a b hx hy⟩

instance : Mul Word := ⟨combine⟩

lemma xWord_mul : xWord*xWord = xWord := rfl
lemma yWord_mul : yWord*yWord = yWord := rfl

lemma combine_children (a b : Tree) (h : Normal (.fork a b)) :
    (⟨a,h.1⟩ : Word) * ⟨b,h.2.1⟩ = ⟨.fork a b,h⟩ := by
  change combine _ _ = _
  unfold combine
  split_ifs with hx hy
  · exact False.elim (h.2.2.1 ⟨congrArg Subtype.val hx.1,congrArg Subtype.val hx.2⟩)
  · exact False.elim (h.2.2.2 ⟨congrArg Subtype.val hy.1,congrArg Subtype.val hy.2⟩)
  · rfl

lemma weight_pos (t : Tree) : 0 < t.weight := by
  cases t <;> simp [Tree.weight]

lemma word_induction {P : Word → Prop} (hx : P xWord) (hy : P yWord)
    (hm : ∀ a b : Word, P a → P b → P (a*b)) : ∀ w : Word, P w := by
  suffices h : ∀ t (ht : Normal t), P ⟨t,ht⟩ by
    rintro ⟨t,ht⟩
    exact h t ht
  intro t
  induction t with
  | leaf b =>
    intro ht
    cases b
    · exact hx
    · exact hy
  | fork a b iha ihb =>
    intro ht
    rw [← combine_children a b ht]
    exact hm _ _ (iha ht.1) (ihb ht.2.1)

abbrev F2 := ZMod 2
abbrev A := MonoidAlgebra F2 Word

def bx : A := MonoidAlgebra.single xWord 1
def byy : A := MonoidAlgebra.single yWord 1

lemma f2_cases : ∀ c : F2, c = 0 ∨ c = 1 := by decide

lemma bx_idem : bx*bx = bx := by
  simp [bx,MonoidAlgebra.single_mul_single,xWord_mul]
lemma by_idem : byy*byy = byy := by
  simp [byy,MonoidAlgebra.single_mul_single,yWord_mul]

lemma basis_product (w : Word) : ∃ a b : A, MonoidAlgebra.single w 1 = a*b := by
  obtain ⟨t,ht⟩ := w
  cases t with
  | leaf b =>
    cases b
    · exact ⟨bx,bx,bx_idem.symm⟩
    · exact ⟨byy,byy,by_idem.symm⟩
  | fork a b =>
    refine ⟨MonoidAlgebra.single (⟨a,ht.1⟩ : Word) 1,
      MonoidAlgebra.single (⟨b,ht.2.1⟩ : Word) 1,?_⟩
    rw [MonoidAlgebra.single_mul_single,combine_children a b ht,one_mul]

lemma subgroup_all (S : AddSubgroup A) (hS : ∀ w : Word, MonoidAlgebra.single w 1 ∈ S) :
    ∀ a : A, a ∈ S := by
  intro a
  refine Finsupp.induction_linear (motive := fun f : Word →₀ F2 => MonoidAlgebra.ofCoeff f ∈ S)
    a.coeff ?_ ?_ ?_
  · exact S.zero_mem
  · intro f g hf hg
    exact S.add_mem hf hg
  · intro w c
    rcases f2_cases c with he | he
    · subst c
      simpa using S.zero_mem
    · subst c
      exact hS w

lemma finitely_generated : ∃ s : Finset A, NonUnitalSubring.closure (s : Set A) = ⊤ := by
  classical
  let s : Finset A := {bx,byy}
  let K := NonUnitalSubring.closure (s : Set A)
  have hwords : ∀ w : Word, MonoidAlgebra.single w 1 ∈ K := by
    apply word_induction
    · exact NonUnitalSubring.subset_closure (by simp [s,bx])
    · exact NonUnitalSubring.subset_closure (by simp [s,byy])
    · intro a b ha hb
      simpa only [MonoidAlgebra.single_mul_single,one_mul] using K.mul_mem ha hb
  refine ⟨s,?_⟩
  apply top_unique
  intro a _
  exact subgroup_all K.toAddSubgroup hwords a

lemma products_span : AddSubgroup.closure (Set.range fun ab : A × A => ab.1*ab.2) = ⊤ := by
  let S := AddSubgroup.closure (Set.range fun ab : A × A => ab.1*ab.2)
  have hwords : ∀ w : Word, MonoidAlgebra.single w 1 ∈ S := by
    intro w
    obtain ⟨a,b,he⟩ := basis_product w
    exact AddSubgroup.subset_closure ⟨(a,b),he.symm⟩
  apply top_unique
  intro a _
  exact subgroup_all S hwords a

section Evaluation
variable {B : Type} [NonUnitalNonAssocRing B]

def rawEval (x y : B) : Tree → B
  | .leaf false => x
  | .leaf true => y
  | .fork a b => rawEval x y a * rawEval x y b

def evalMagma (x y : B) (hx : x*x=x) (hy : y*y=y) : Word →ₙ* B where
  toFun w := rawEval x y w.val
  map_mul' a b := by
    change rawEval x y (combine a b).val = rawEval x y a.val * rawEval x y b.val
    unfold combine
    split_ifs with hxx hyy
    · obtain ⟨rfl,rfl⟩ := hxx
      exact hx.symm
    · obtain ⟨rfl,rfl⟩ := hyy
      exact hy.symm
    · rfl

variable [Module F2 B] [IsScalarTower F2 B B] [SMulCommClass F2 B B]

def evalAlgebra (x y : B) (hx : x*x=x) (hy : y*y=y) : A →ₙₐ[F2] B :=
  MonoidAlgebra.liftMagma F2 (evalMagma x y hx hy)

lemma eval_single (x y : B) (hx : x*x=x) (hy : y*y=y) (w : Word) (c : F2) :
    evalAlgebra x y hx hy (MonoidAlgebra.single w c) = c • rawEval x y w.val := by
  simp [evalAlgebra,MonoidAlgebra.liftMagma_apply_apply,MonoidAlgebra.coeffAddEquiv,
    evalMagma]

end Evaluation

abbrev Vec := Word →₀ F2

def bilinear (v : Word → Word → Vec) : Vec →ₗ[F2] Vec →ₗ[F2] Vec :=
  Finsupp.linearCombination F2 (fun a => Finsupp.linearCombination F2 (v a))

lemma bilinear_single (v : Word → Word → Vec) (a b : Word) :
    bilinear v (Finsupp.single a 1) (Finsupp.single b 1) = v a b := by
  simp [bilinear]

def replacement (p : Vec) (m : Word) : Vec := -(p-Finsupp.single m 1)
def rootVal (p : Vec) (m a b : Word) : Vec :=
  if a*b=m then replacement p m else Finsupp.single (a*b) 1

structure Modified (p : Vec) (m : Word) where
  coeff : Vec

def modifiedEquiv (p : Vec) (m : Word) : Modified p m ≃ Vec where
  toFun := Modified.coeff
  invFun := Modified.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl

lemma modified_ext {p : Vec} {m : Word} {a b : Modified p m} (h : a.coeff=b.coeff) : a=b := by
  cases a
  cases b
  cases h
  rfl

instance modifiedAddGroup (p : Vec) (m : Word) : AddCommGroup (Modified p m) :=
  (modifiedEquiv p m).addCommGroup
instance modifiedModule (p : Vec) (m : Word) : Module F2 (Modified p m) :=
  Equiv.module F2 (modifiedEquiv p m)

instance modifiedRing (p : Vec) (m : Word) : NonUnitalNonAssocRing (Modified p m) where
  toAddCommGroup := modifiedAddGroup p m
  mul a b := ⟨bilinear (rootVal p m) a.coeff b.coeff⟩
  left_distrib a b c := by
    apply modified_ext
    change bilinear (rootVal p m) a.coeff (b.coeff+c.coeff) = _
    exact (bilinear (rootVal p m) a.coeff).map_add _ _
  right_distrib a b c := by
    apply modified_ext
    change bilinear (rootVal p m) (a.coeff+b.coeff) c.coeff = _
    rw [map_add]
    rfl
  zero_mul a := by
    apply modified_ext
    change bilinear (rootVal p m) 0 a.coeff = 0
    rw [map_zero]
    rfl
  mul_zero a := by
    apply modified_ext
    exact (bilinear (rootVal p m) a.coeff).map_zero

instance modifiedTower (p : Vec) (m : Word) : IsScalarTower F2 (Modified p m) (Modified p m) where
  smul_assoc c a b := by
    apply modified_ext
    change bilinear (rootVal p m) (c • a.coeff) b.coeff = c • bilinear (rootVal p m) a.coeff b.coeff
    rw [map_smul]
    rfl

instance modifiedComm (p : Vec) (m : Word) : SMulCommClass F2 (Modified p m) (Modified p m) where
  smul_comm c a b := by
    apply modified_ext
    change c • bilinear (rootVal p m) a.coeff b.coeff = bilinear (rootVal p m) a.coeff (c • b.coeff)
    exact ((bilinear (rootVal p m) a.coeff).map_smul c b.coeff).symm

def wrap (p : Vec) (m : Word) : Vec →ₗ[F2] Modified p m where
  toFun := Modified.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basis (p : Vec) (m w : Word) : Modified p m := wrap p m (Finsupp.single w 1)

lemma modified_single (p : Vec) (m a b : Word) :
    basis p m a * basis p m b = wrap p m (rootVal p m a b) := by
  apply modified_ext
  exact bilinear_single _ _ _

lemma large_ne_leaves (m : Word) (hm : 2 ≤ m.val.weight) : m ≠ xWord ∧ m ≠ yWord := by
  constructor
  · intro he
    have hh := congrArg (fun w : Word => w.val.weight) he
    simp [xWord,Tree.weight] at hh
    omega
  · intro he
    have hh := congrArg (fun w : Word => w.val.weight) he
    simp [yWord,Tree.weight] at hh
    omega

lemma modified_x_idem (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) :
    basis p m xWord * basis p m xWord = basis p m xWord := by
  rw [modified_single]
  rw [rootVal,xWord_mul,if_neg (Ne.symm (large_ne_leaves m hm).1)]
  rfl

lemma modified_y_idem (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) :
    basis p m yWord * basis p m yWord = basis p m yWord := by
  rw [modified_single]
  rw [rootVal,yWord_mul,if_neg (Ne.symm (large_ne_leaves m hm).2)]
  rfl

def modifiedEval (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) : A →ₙₐ[F2] Modified p m :=
  evalAlgebra _ _ (modified_x_idem p m hm) (modified_y_idem p m hm)

lemma raw_bounded (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) :
    ∀ t (ht : Normal t), t.weight ≤ m.val.weight →
      rawEval (basis p m xWord) (basis p m yWord) t =
        if (⟨t,ht⟩ : Word)=m then wrap p m (replacement p m) else basis p m ⟨t,ht⟩ := by
  intro t
  induction t with
  | leaf b =>
    intro ht hle
    cases b
    · change basis p m xWord = if xWord=m then _ else _
      rw [if_neg (Ne.symm (large_ne_leaves m hm).1)]
      rfl
    · change basis p m yWord = if yWord=m then _ else _
      rw [if_neg (Ne.symm (large_ne_leaves m hm).2)]
      rfl
  | fork a b iha ihb =>
    intro ht hle
    have ha : a.weight < m.val.weight := by
      have hh := weight_pos b
      simp only [Tree.weight] at hle
      omega
    have hb : b.weight < m.val.weight := by
      have hh := weight_pos a
      simp only [Tree.weight] at hle
      omega
    have hna : (⟨a,ht.1⟩ : Word) ≠ m := by
      intro he
      have hh := congrArg (fun w : Word => w.val.weight) he
      simp only at hh
      omega
    have hnb : (⟨b,ht.2.1⟩ : Word) ≠ m := by
      intro he
      have hh := congrArg (fun w : Word => w.val.weight) he
      simp only at hh
      omega
    rw [rawEval,iha ht.1 (Nat.le_of_lt ha),ihb ht.2.1 (Nat.le_of_lt hb),if_neg hna,if_neg hnb]
    rw [modified_single]
    simp only [rootVal,combine_children a b ht]
    split_ifs <;> rfl

lemma modifiedEval_single (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) (w : Word)
    (hw : w.val.weight ≤ m.val.weight) :
    modifiedEval p m hm (MonoidAlgebra.single w 1) =
      if w=m then wrap p m (replacement p m) else basis p m w := by
  rw [modifiedEval,eval_single,one_smul]
  exact raw_bounded p m hm w.val w.property hw

lemma basis_ne_zero (p : Vec) (m w : Word) : basis p m w ≠ 0 := by
  intro he
  have hh := congrArg Modified.coeff he
  change Finsupp.single w (1 : F2) = 0 at hh
  have hc := congrArg (fun f : Vec => f w) hh
  exact (one_ne_zero : (1 : F2) ≠ 0) (by simpa using hc)

lemma modifiedEval_rest (p : Vec) (m : Word) (hm : 2 ≤ m.val.weight) (q : A)
    (hq : ∀ w ∈ q.coeff.support, w.val.weight ≤ m.val.weight ∧ w ≠ m) :
    modifiedEval p m hm q = wrap p m q.coeff := by
  let e := modifiedEval p m hm
  calc
    e q = e (q.coeff.sum MonoidAlgebra.single) := congrArg e (MonoidAlgebra.sum_coeff_single q).symm
    _ = ∑ w ∈ q.coeff.support, e (MonoidAlgebra.single w (q.coeff w)) := by
      simp only [Finsupp.sum,map_sum]
    _ = ∑ w ∈ q.coeff.support, wrap p m (Finsupp.single w (q.coeff w)) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hc : q.coeff w = 1 := (f2_cases _).resolve_left (Finsupp.mem_support_iff.mp hw)
      rw [hc]
      exact (modifiedEval_single p m hm w (hq w hw).1).trans (if_neg (hq w hw).2)
    _ = wrap p m (∑ w ∈ q.coeff.support, Finsupp.single w (q.coeff w)) := by
      rw [map_sum]
    _ = wrap p m q.coeff := by
      congr 1
      exact Finsupp.sum_single _

lemma modifiedEval_zero (p : A) (m : Word) (hm : 2 ≤ m.val.weight) (hc : p.coeff m = 1)
    (hmax : ∀ w ∈ p.coeff.support, w.val.weight ≤ m.val.weight) :
    modifiedEval p.coeff m hm p = 0 := by
  let q : A := p-MonoidAlgebra.single m 1
  have hqm : q.coeff m = 0 := by
    simp [q,MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_single,hc]
  have hq : ∀ w ∈ q.coeff.support, w.val.weight ≤ m.val.weight ∧ w ≠ m := by
    intro w hw
    have hne : w ≠ m := by
      intro he
      subst w
      exact (Finsupp.mem_support_iff.mp hw) hqm
    have hcw : q.coeff w = p.coeff w := by
      simp [q,MonoidAlgebra.coeff_sub,MonoidAlgebra.coeff_single,Finsupp.single_apply,Ne.symm hne]
    have hpw : w ∈ p.coeff.support := Finsupp.mem_support_iff.mpr
      (by rw [← hcw]; exact Finsupp.mem_support_iff.mp hw)
    exact ⟨hmax w hpw,hne⟩
  have heq := modifiedEval_rest p.coeff m hm q hq
  have hdecomp : p = MonoidAlgebra.single m 1 + q := by
    dsimp [q]
    abel
  let e := modifiedEval p.coeff m hm
  calc
    e p = e (MonoidAlgebra.single m 1+q) := congrArg e hdecomp
    _ = e (MonoidAlgebra.single m 1) + e q := map_add _ _ _
    _ = wrap p.coeff m (replacement p.coeff m) + wrap p.coeff m q.coeff := by
      rw [modifiedEval_single _ _ _ _ le_rfl,if_pos rfl,heq]
    _ = wrap p.coeff m (replacement p.coeff m+q.coeff) := (map_add _ _ _).symm
    _ = 0 := by
      have hqc : q.coeff = p.coeff-Finsupp.single m 1 := rfl
      rw [hqc]
      simp [replacement]

lemma proper_kernel {B : Type} [NonUnitalNonAssocRing B] [Module F2 B]
    (p : A) (e : A →ₙₐ[F2] B) (hp : e p=0) (hne : ∃ a : A, e a ≠ 0) :
    ∃ I : TwoSidedIdeal A, p ∈ I ∧ I ≠ ⊤ := by
  refine ⟨TwoSidedIdeal.ker e,(TwoSidedIdeal.mem_ker e).mpr hp,?_⟩
  intro he
  obtain ⟨a,ha⟩ := hne
  have hm : a ∈ TwoSidedIdeal.ker e := by rw [he]; trivial
  exact ha ((TwoSidedIdeal.mem_ker e).mp hm)

lemma high_proper (p : A) (m : Word) (hm : 2 ≤ m.val.weight) (hc : p.coeff m=1)
    (hmax : ∀ w ∈ p.coeff.support, w.val.weight ≤ m.val.weight) :
    ∃ I : TwoSidedIdeal A, p ∈ I ∧ I ≠ ⊤ := by
  apply proper_kernel p (modifiedEval p.coeff m hm) (modifiedEval_zero p m hm hc hmax)
  refine ⟨bx,?_⟩
  have hx : xWord.val.weight ≤ m.val.weight := by
    simp only [xWord,Tree.weight]
    omega
  have he := modifiedEval_single p.coeff m hm xWord hx
  rw [if_neg (Ne.symm (large_ne_leaves m hm).1)] at he
  change modifiedEval p.coeff m hm bx = basis p.coeff m xWord at he
  rw [he]
  exact basis_ne_zero _ _ _

lemma xWord_ne_yWord : xWord ≠ yWord := by decide
lemma f2_idem : ∀ a : F2, a*a=a := by decide
lemma f2_symmetric_zero : ∀ a b : F2, a*b+b*a=0 := by decide

lemma small_word (w : Word) (h : w.val.weight < 2) : w=xWord ∨ w=yWord := by
  obtain ⟨t,ht⟩ := w
  cases t with
  | leaf b => cases b; exact Or.inl rfl; exact Or.inr rfl
  | fork a b =>
    have ha := weight_pos a
    have hb := weight_pos b
    simp only [Tree.weight] at h
    omega

lemma leaf_decomp (p : A) (h : ∀ w ∈ p.coeff.support, w=xWord ∨ w=yWord) :
    p = (p.coeff xWord) • bx + (p.coeff yWord) • byy := by
  apply MonoidAlgebra.coeff_injective
  ext w
  by_cases hx : w=xWord
  · subst w
    simp [bx,byy,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_single,xWord_ne_yWord,Ne.symm xWord_ne_yWord]
  by_cases hy : w=yWord
  · subst w
    simp [bx,byy,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_single,xWord_ne_yWord,Ne.symm xWord_ne_yWord]
  have hpw : p.coeff w=0 := by
    by_contra hn
    rcases h w (Finsupp.mem_support_iff.mpr hn) with he | he
    · exact hx he
    · exact hy he
  simp [bx,byy,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_single,Finsupp.single_apply,hpw,Ne.symm hx,Ne.symm hy]

lemma eval_f2_x (x y : F2) : evalAlgebra x y (f2_idem x) (f2_idem y) bx = x := by
  simp [bx,eval_single,rawEval,xWord]
lemma eval_f2_y (x y : F2) : evalAlgebra x y (f2_idem x) (f2_idem y) byy = y := by
  simp [byy,eval_single,rawEval,yWord]

lemma low_proper (p : A) (h : ∀ w ∈ p.coeff.support, w=xWord ∨ w=yWord) :
    ∃ I : TwoSidedIdeal A, p ∈ I ∧ I ≠ ⊤ := by
  by_cases hp : p=0
  · let e := evalAlgebra (1 : F2) 0 (f2_idem 1) (f2_idem 0)
    apply proper_kernel p e (by rw [hp,map_zero])
    exact ⟨bx,by simpa only [e,eval_f2_x] using (one_ne_zero : (1 : F2) ≠ 0)⟩
  have hd := leaf_decomp p h
  have hab : p.coeff xWord ≠ 0 ∨ p.coeff yWord ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hp
    rw [hd,hh.1,hh.2,zero_smul,zero_smul,zero_add]
  let e := evalAlgebra (p.coeff yWord) (p.coeff xWord) (f2_idem _) (f2_idem _)
  have hz : e p=0 := by
    calc
      e p = e ((p.coeff xWord) • bx+(p.coeff yWord) • byy) := congrArg e hd
      _ = p.coeff xWord * p.coeff yWord+p.coeff yWord*p.coeff xWord := by
        simp only [map_add,map_smul,e,eval_f2_x,eval_f2_y,smul_eq_mul]
      _ = 0 := f2_symmetric_zero _ _
  apply proper_kernel p e hz
  rcases hab with hx | hy
  · exact ⟨byy,by simpa only [e,eval_f2_y] using hx⟩
  · exact ⟨bx,by simpa only [e,eval_f2_x] using hy⟩

lemma every_proper (p : A) : ∃ I : TwoSidedIdeal A, p ∈ I ∧ I ≠ ⊤ := by
  by_cases hh : ∃ w ∈ p.coeff.support, 2 ≤ w.val.weight
  · obtain ⟨w,hw,hwlarge⟩ := hh
    obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image p.coeff.support (fun v : Word => v.val.weight) ⟨w,hw⟩
    exact high_proper p m (hwlarge.trans (hmax w hw))
      ((f2_cases _).resolve_left (Finsupp.mem_support_iff.mp hm)) hmax
  · apply low_proper p
    intro w hw
    apply small_word
    have hn : ¬2 ≤ w.val.weight := fun hlarge => hh ⟨w,hw,hlarge⟩
    omega

lemma not_generation : ¬ OMA.S_mo_82810.NonassociativeGeneration A := by
  intro h
  obtain ⟨p,hp⟩ := h finitely_generated products_span
  obtain ⟨I,hpI,hI⟩ := every_proper p
  exact hI (hp I hpI)

end
end D8Nonassoc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82810.main) := by
  intro h
  exact D8Nonassoc.not_generation (h.2.2 D8Nonassoc.A)
