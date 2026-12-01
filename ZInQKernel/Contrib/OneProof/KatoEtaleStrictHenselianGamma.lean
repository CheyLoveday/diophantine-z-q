module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianSection
public import ZInQKernel.Contrib.OneProof.KatoEtaleClosedSections
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-! Global sections over a strictly henselian local scheme are the stalk at the closed
geometric point.

`isInitialElementsOfSection` is site-theoretic: if the fiber of a point `Φ` at a terminal
object `T` has an element `t` through which every element of every fiber factors, then
`(T, t)` is initial in the category of elements, so the canonical map from sections over
`T` to the fiber of any presheaf is an isomorphism.

For a henselian local ring `A` with separably closed residue field `κ`, the closed
geometric point `Spec κ → Spec A` satisfies this on the small étale site, because every
étale neighbourhood of it has a section through the given point (Stacks 04GK, via
`henselian_exists_section`). Hence the packet's global sections functor `etaleGamma` is
isomorphic to Mathlib's fiber functor `sheafFiber` at that point (Stacks 03QO for a
strictly henselian local ring), it is exact, and its right-derived unit is an isomorphism
on every bounded-below complex: `RΓ(Spec A, K) ≅ Γ(Spec A, K)` termwise. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u u'

section Point

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} (Φ : J.Point.{w})

/-- If every element of every fiber is the image of a fixed element `t` of the fiber at a
terminal object, then `(T, t)` is an initial element. Uniqueness uses only that the
category of elements is cofiltered and that `T` is terminal. -/
def isInitialElementsOfSection {T : C} (hT : IsTerminal T) (t : Φ.fiber.obj T)
    (H : ∀ (X : C) (x : Φ.fiber.obj X), ∃ f : T ⟶ X, Φ.fiber.map f t = x) :
    IsInitial (Φ.fiber.elementsMk T t) := by
  have key : ∀ (Y : Φ.fiber.Elements) (f g : Φ.fiber.elementsMk T t ⟶ Y), f = g := by
    intro Y f g
    let W := IsCofiltered.eq f g
    let h : W ⟶ Φ.fiber.elementsMk T t := IsCofiltered.eqHom f g
    obtain ⟨s, hs⟩ := H W.obj W.val
    let s' : Φ.fiber.elementsMk T t ⟶ W := Functor.Elements.homMk s hs
    have hsh : s' ≫ h = 𝟙 _ := Functor.Elements.hom_ext (hT.hom_ext _ _)
    calc f = (s' ≫ h) ≫ f := by rw [hsh, Category.id_comp]
      _ = (s' ≫ h) ≫ g := by rw [Category.assoc, Category.assoc, IsCofiltered.eq_condition]
      _ = g := by rw [hsh, Category.id_comp]
  exact IsInitial.ofUniqueHom
    (fun Y => Functor.Elements.homMk (H Y.obj Y.val).choose (H Y.obj Y.val).choose_spec)
    (fun Y m => key Y _ _)

variable {A : Type*} [Category A] [HasColimitsOfSize.{w, w} A]

/-- Under the section hypothesis, sections over the terminal object map isomorphically to
the fiber, for every presheaf. -/
theorem isIso_toPresheafFiber_of_section {T : C} (hT : IsTerminal T) (t : Φ.fiber.obj T)
    (H : ∀ (X : C) (x : Φ.fiber.obj X), ∃ f : T ⟶ X, Φ.fiber.map f t = x)
    (P : Cᵒᵖ ⥤ A) : IsIso (Φ.toPresheafFiber T t P) := by
  unfold GrothendieckTopology.Point.toPresheafFiber
  exact isIso_ι_of_isTerminal (isInitialElementsOfSection Φ hT t H).op _

/-- Under the section hypothesis, sections over the terminal object are the fiber functor
on sheaves, by the canonical germ maps. -/
def sheafSectionsIsoSheafFiberOfSection {T : C} (hT : IsTerminal T) (t : Φ.fiber.obj T)
    (H : ∀ (X : C) (x : Φ.fiber.obj X), ∃ f : T ⟶ X, Φ.fiber.map f t = x) :
    (sheafSections J A).obj (op T) ≅ Φ.sheafFiber :=
  NatIso.ofComponents
    (fun F => @asIso _ _ _ _ (Φ.toPresheafFiber T t F.obj)
      (isIso_toPresheafFiber_of_section Φ hT t H F.obj))
    (fun a => (Φ.toPresheafFiber_naturality a.hom T t).symm)

@[simp] theorem sheafSectionsIsoSheafFiberOfSection_hom_app {T : C} (hT : IsTerminal T)
    (t : Φ.fiber.obj T) (H : ∀ (X : C) (x : Φ.fiber.obj X), ∃ f : T ⟶ X, Φ.fiber.map f t = x)
    (F : Sheaf J A) :
    (sheafSectionsIsoSheafFiberOfSection (A := A) Φ hT t H).hom.app F =
      Φ.toPresheafFiber T t F.obj := rfl

end Point

section Henselian

variable (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]

/-- The closed geometric point of a strictly henselian local scheme, as a point of the
small étale site (Mathlib's `pointSmallEtale`). -/
abbrev henselianPoint : (Spec (.of A)).smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (henselianClosedPoint A)

/-- The unique element of the fiber at the terminal étale scheme. -/
def henselianPointTerminalElement : (henselianPoint A).fiber.obj (⊤_ (Spec (.of A)).Etale) :=
  (henselianPoint A).uniqueFiberObj (⊤_ _) terminalIsTerminal |>.default

/-- Every element of every fiber of the closed geometric point comes from the terminal
étale scheme: this is the existence of sections of étale neighbourhoods. -/
theorem henselianPoint_section (X : (Spec (.of A)).Etale)
    (x : (henselianPoint A).fiber.obj X) :
    ∃ f : ⊤_ (Spec (.of A)).Etale ⟶ X,
      (henselianPoint A).fiber.map f (henselianPointTerminalElement A) = x := by
  have : Etale X.hom := X.prop
  have hx : x.left ≫ X.hom = henselianClosedPoint A := Over.w x
  obtain ⟨σ, hσ, hxσ⟩ := henselian_exists_section A X.hom x.left hx
  let Tm := ⊤_ (Spec (.of A)).Etale
  refine ⟨MorphismProperty.Over.homMk (Tm.hom ≫ σ)
    (by rw [Category.assoc, hσ]; exact Category.comp_id _) trivial, ?_⟩
  let t := henselianPointTerminalElement A
  have ht : t.left ≫ Tm.hom = henselianClosedPoint A := Over.w t
  apply Over.OverMorphism.ext
  change t.left ≫ Tm.hom ≫ σ = x.left
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) ht)).trans hxσ

/-- Global sections over a strictly henselian local scheme are the stalk at the closed
geometric point (Stacks 03QO). -/
def henselianGammaIsoSheafFiber :
    etaleGamma (Spec (.of A)) ≅ (henselianPoint A).sheafFiber :=
  sheafSectionsIsoSheafFiberOfSection (henselianPoint A) terminalIsTerminal
    (henselianPointTerminalElement A) (henselianPoint_section A)

/-- Global sections over a strictly henselian local scheme preserve finite limits. -/
instance henselianGamma_preservesFiniteLimits :
    PreservesFiniteLimits (etaleGamma (Spec (.of A))) :=
  preservesFiniteLimits_of_natIso (henselianGammaIsoSheafFiber A).symm

/-- Global sections over a strictly henselian local scheme preserve finite colimits, so
they are exact. -/
instance henselianGamma_preservesFiniteColimits :
    PreservesFiniteColimits (etaleGamma (Spec (.of A))) :=
  preservesFiniteColimits_of_natIso (henselianGammaIsoSheafFiber A).symm

local instance henselianGammaDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance henselianGammaDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- On a strictly henselian local scheme the canonical right-derived unit of global
sections is an isomorphism on every bounded-below complex: derived global sections are
computed termwise. -/
theorem henselianGamma_rightDerivedUnit_isIso
    (K : CochainComplex.Plus (EtaleAb (Spec (.of A)))) :
    IsIso ((etaleGamma (Spec (.of A))).rightDerivedFunctorPlusUnit.app K) :=
  rightDerivedFunctorPlusUnit_isIso_of_exact (etaleGamma (Spec (.of A))) K

/-- Derived global sections of a sheaf in degree zero over a strictly henselian local
scheme: the canonical map from its sections in degree zero is an isomorphism. -/
def henselianDerivedGammaDegreeZeroIso (G : EtaleAb (Spec (.of A))) :
    DerivedCategory.Plus.Q.obj
        ((etaleGamma (Spec (.of A))).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero (Spec (.of A)) G)) ≅
      (etaleDerivedGamma (Spec (.of A))).obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero (Spec (.of A)) G)) :=
  @asIso _ _ _ _ ((etaleGamma (Spec (.of A))).rightDerivedFunctorPlusUnit.app
    (etaleSheafInDegreeZero (Spec (.of A)) G))
    (henselianGamma_rightDerivedUnit_isIso A (etaleSheafInDegreeZero (Spec (.of A)) G))

end Henselian

end ZInQ.Manuscript.RC.KatoSupport
