import OMAStatements.S_mo_503402
import Mathlib.CategoryTheory.PUnit
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Adjunction.Basic

namespace D8Groth
open scoped ZeroObject
open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_503402
noncomputable section

def start : Chn where
  base := op (Grpd.of (Discrete PUnit))
  fiber := (Functor.const _).obj (0 : ChAb)

def two : Chn where
  base := op (Grpd.of (Discrete Bool))
  fiber := (Functor.const _).obj (0 : ChAb)

def from_start (X : Chn) : start ⟶ X where
  base := Quiver.Hom.op (show X.base.unop ⟶ Grpd.of (Discrete PUnit) from
    (Functor.const _).obj (Discrete.mk PUnit.unit))
  fiber := by
    let T : X.base.unop ⥤ ChAb := X.fiber
    change NatTrans ((Functor.const X.base.unop).obj (0 : ChAb)) T
    exact { app := fun x => (isZero_zero ChAb).to_ (T.obj x)
            naturality := fun x y f => (isZero_zero ChAb).eq_of_src _ _ }

lemma from_start_unique (X : Chn) (f : start ⟶ X) : f = from_start X := by
  have hb : f.base = (from_start X).base := by
    apply Quiver.Hom.unop_inj
    change (Quiver.Hom.unop f.base : X.base.unop ⥤ Discrete PUnit) =
      (Functor.const X.base.unop).obj (Discrete.mk PUnit.unit)
    exact Functor.punit_ext' _ _
  apply Grothendieck.ext f (from_start X) hb
  change (_ : (Functor.const X.base.unop).obj (0 : ChAb) ⟶ X.fiber) = _
  apply NatTrans.ext
  funext x
  exact (isZero_zero ChAb).eq_of_src _ _

def start_initial : IsInitial start := IsInitial.ofUniqueHom from_start from_start_unique

def into_start (b : Bool) : two ⟶ start where
  base := Quiver.Hom.op (show Grpd.of (Discrete PUnit) ⟶ Grpd.of (Discrete Bool) from
    (Functor.const _).obj (Discrete.mk b))
  fiber := by
    change (Functor.const (Discrete PUnit)).obj (0 : ChAb) ⟶
      (Functor.const (Discrete PUnit)).obj (0 : ChAb)
    exact 0

lemma two_maps_ne : into_start false ≠ into_start true := by
  intro h
  have he := congrArg (fun f : two ⟶ start => (Quiver.Hom.unop f.base).obj (Discrete.mk PUnit.unit)) h
  change Discrete.mk false = Discrete.mk true at he
  have hh := congrArg Discrete.as he
  cases hh

lemma collapse [HasFiniteProducts Chn] (I X : Chn) (hI : IsInitial I)
    (h : (prod.functor.obj I).IsLeftAdjoint) (f g : X ⟶ I) : f = g := by
  letI : (prod.functor.obj I).IsLeftAdjoint := h
  let adj := Adjunction.ofIsLeftAdjoint (prod.functor.obj I)
  have hp : (prod.fst : I ⨯ I ⟶ I) = prod.snd :=
    (adj.homEquiv I I).injective (hI.hom_ext _ _)
  calc
    f = prod.lift f g ≫ prod.fst := (prod.lift_fst f g).symm
    _ = prod.lift f g ≫ prod.snd := by rw [hp]
    _ = g := prod.lift_snd f g

lemma whole : ¬ IsCartesianClosed Chn := by
  rintro ⟨hp, hc⟩
  letI : HasFiniteProducts Chn := hp
  exact two_maps_ne (collapse start two start_initial (hc start) (into_start false) (into_start true))
end
end D8Groth

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503402.main) := by
  exact D8Groth.whole
