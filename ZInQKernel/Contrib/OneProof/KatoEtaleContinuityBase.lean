module

public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.RingTheory.RingHom.Etale

/-! Shared definitions for the continuity of étale cohomology along cofiltered limits
(Stacks 03Q6, 09YQ, used in 03Q9): base change from the affine étale site of `X` to the small
étale site of `Y`, the left Kan extension presheaf pullback along it, and presentations of étale
`Y`-schemes as cofiltered limits of affine étale `X`-schemes. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance etaleContinuityHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance etaleContinuityStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

/-- Base change of affine étale `X`-schemes to étale `Y`-schemes. -/
abbrev etaleAffineBaseChange : X.AffineEtale ⥤ Y.Etale :=
  Scheme.AffineEtale.Spec X ⋙ etaleBaseChange p

/-- The underlying scheme of an affine étale `X`-scheme. -/
abbrev affineEtaleToScheme (X : Scheme.{u}) : X.AffineEtale ⥤ Scheme.{u} :=
  Scheme.AffineEtale.Spec X ⋙ MorphismProperty.Over.forget _ _ _ ⋙ Over.forget X

/-- A presentation of an étale `Y`-scheme `T` as a cofiltered limit of affine étale
`X`-schemes over the map `p`. -/
structure EtaleProPresentation (J : Type u) [SmallCategory J] [IsCofiltered J] (T : Y.Etale) where
  D : J ⥤ X.AffineEtale
  π : (Functor.const J).obj T.left ⟶ D ⋙ affineEtaleToScheme X
  isLimit : IsLimit (Cone.mk _ π)
  w : ∀ j, π.app j ≫ ((Scheme.AffineEtale.Spec X).obj (D.obj j)).hom = T.hom ≫ p

instance {T : Y.Etale} : EssentiallySmall.{u}
    (CostructuredArrow (etaleAffineBaseChange p).op (op T)) := inferInstance


instance etaleAffineBaseChange_hasColimitsOfShape (T : Y.Etaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (etaleAffineBaseChange p).op T) AddCommGrpCat.{u} :=
  hasColimitsOfShape_of_essentiallySmall _ _

instance (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (etaleAffineBaseChange p).op.HasLeftKanExtension F' := inferInstance

instance etaleAffineBaseChange_isContinuous : Functor.IsContinuous (etaleAffineBaseChange p)
    (Scheme.AffineEtale.topology X) Y.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ X.smallEtaleTopology _

/-- Presheaf pullback (left Kan extension) of an affine-site presheaf. -/
abbrev etaleLanPullback (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (etaleAffineBaseChange p).op.lan.obj F'

/-- Restriction of étale sheaves to the affine étale site. -/
abbrev etaleAffineRestrict (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf (Scheme.AffineEtale.topology X) AddCommGrpCat.{u} :=
  (Scheme.AffineEtale.Spec X).sheafPushforwardContinuous AddCommGrpCat.{u} _ _

variable {p}

/-- A morphism of presentations over the same index category lying over `f : T ⟶ T'`. -/
structure EtaleProPresentation.Hom {J : Type u} [SmallCategory J] [IsCofiltered J] {T T' : Y.Etale}
    (P : EtaleProPresentation p J T) (P' : EtaleProPresentation p J T') (f : T ⟶ T') where
  τ : P.D ⟶ P'.D
  w : ∀ j, P.π.app j ≫ (affineEtaleToScheme X).map (τ.app j) = f.left ≫ P'.π.app j

/-- Reindex a presentation along `Over.forget j₀` (initial for cofiltered `J`). -/
def EtaleProPresentation.reindex {J : Type u} [SmallCategory J] [IsCofiltered J] {T : Y.Etale}
    (P : EtaleProPresentation p J T) (j₀ : J) : EtaleProPresentation p (Over j₀) T where
  D := Over.forget j₀ ⋙ P.D
  π := Functor.whiskerLeft (Over.forget j₀) P.π
  isLimit := (Functor.Initial.isLimitWhiskerEquiv (Over.forget j₀) (Cone.mk _ P.π)).symm P.isLimit
  w j := P.w j.left

end ZInQ.Manuscript.RC.KatoSupport
