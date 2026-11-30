module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Pullback

/-! Direct image on small étale sites. These are sheaf functors induced by
base change of actual étale schemes, not chosen maps on cohomology groups. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

universe u v w

local instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- An étale scheme over `Y` is pulled back to an étale scheme over `X`. -/
abbrev etaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  MorphismProperty.Over.pullback @Etale ⊤ f

/-- For an arrow of étale schemes, the map between their base changes is
itself the pullback of the original arrow. This is a square of schemes,
not a claim that the forgetful functor to sets preserves pullbacks. -/
theorem etaleBaseChange_isPullback_fst {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Y.Etale} (g : A ⟶ B) :
    IsPullback ((etaleBaseChange f).map g).left (pullback.fst A.hom f)
      (pullback.fst B.hom f) g.left := by
  change IsPullback (pullback.lift (pullback.fst A.hom f ≫ g.left)
      (pullback.snd A.hom f) _) (pullback.fst A.hom f) (pullback.fst B.hom f) g.left
  refine IsPullback.of_right (h₁₂ := pullback.snd B.hom f) (v₁₃ := f) (h₂₂ := B.hom)
    ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback B.hom f).flip
  · let h := (IsPullback.of_hasPullback A.hom f).flip
    erw [pullback.lift_snd, CategoryTheory.Over.w]
    exact h

/-- Base change of étale schemes preserves jointly surjective coverings. -/
theorem etaleBaseChange_coverPreserving {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology (etaleBaseChange f) := by
  constructor
  intro W S hS
  obtain ⟨ι, V, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp hS
  apply Set.eq_univ_of_forall
  intro p
  let x : W.left := pullback.fst W.hom f p
  have hx : x ∈ ⋃ i, Set.range (g i).left := by rw [hc]; trivial
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨q, hq, _⟩ := Scheme.exists_preimage_of_isPullback
    (etaleBaseChange_isPullback_fst f (g i)) p y hy.symm
  exact Set.mem_iUnion.mpr ⟨i, q, hq⟩

instance etaleBaseChange_isContinuous {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Functor.IsContinuous (etaleBaseChange f) Y.smallEtaleTopology X.smallEtaleTopology := by
  let _ : PreservesFiniteLimits (etaleBaseChange f) := by
    exact MorphismProperty.Over.instPreservesFiniteLimitsTopPullback
      (P := (@Etale : MorphismProperty Scheme.{u})) f
  let _ : RepresentablyFlat (etaleBaseChange f) :=
    flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_iff_coverPreserving.mpr (etaleBaseChange_coverPreserving f)

/-- The genuine direct image `f_*` on the small étale sites. -/
def etaleDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) (C : Type v) [Category.{w} C] :
    Sheaf X.smallEtaleTopology C ⥤ Sheaf Y.smallEtaleTopology C :=
  (etaleBaseChange f).sheafPushforwardContinuous C _ _

/-- Direct image evaluates at the fiber product over the actual scheme map. -/
@[simp] theorem etaleDirectImage_eval {X Y : Scheme.{u}} (f : X ⟶ Y)
    {C : Type v} [Category.{w} C] (F : Sheaf X.smallEtaleTopology C) (V : Y.Etale) :
    ((etaleDirectImage f C).obj F).obj.obj (Opposite.op V) =
      F.obj.obj (Opposite.op ((etaleBaseChange f).obj V)) := rfl

/-- The chosen scheme pullbacks compose by their canonical isomorphism. -/
def etaleBaseChangeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    etaleBaseChange (f ≫ g) ≅ etaleBaseChange g ⋙ etaleBaseChange f :=
  MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g

/-- Functoriality of ordinary direct image, using the canonical composition
isomorphism of the scheme pullbacks. -/
def etaleDirectImageComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : Type v) [Category.{w} C] :
    etaleDirectImage f C ⋙ etaleDirectImage g C ≅ etaleDirectImage (f ≫ g) C :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeComp f g).symm C _ _ _

instance etaleDirectImage_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleDirectImage f AddCommGrpCat.{u}).Additive where
  map_add := by
    intro F G a b
    ext V x
    rfl

local instance (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasDerivedCategory.standard _

/-- The bounded-below right derived direct image on the actual small étale site.
In particular this defines the `Rj_*` used for the arithmetic open immersion. -/
def etaleDerivedDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory.Plus (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
  (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus

/-- A sheaf concentrated in degree zero in the bounded-below cochain category. -/
def etaleSheafInDegreeZero (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    CochainComplex.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ⟨(CochainComplex.singleFunctor _ 0).obj F, ⟨0, inferInstance⟩⟩

/-- The canonical comparison from applying `f_*` to the one-term complex
of `F` to `Rf_* F`. This specializes to the arrow whose cofiber occurs
in the ordinary-to-full-support localization triangle. -/
def etaleDirectImageToDerived {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (DerivedCategory.Plus.Q.obj
      ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        (etaleSheafInDegreeZero X F))) ⟶
      (etaleDerivedDirectImage f).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
  (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero X F)

/-- Coefficient maps on the one-term complexes used to define the
localization arrow. -/
def etaleSheafInDegreeZeroMap (X : Scheme.{u})
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G) :
    etaleSheafInDegreeZero X F ⟶ etaleSheafInDegreeZero X G :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map a)

/-- The canonical comparison is natural under actual sheaf coefficient
maps; it is not an arbitrary arrow between isomorphic derived objects. -/
theorem etaleDirectImageToDerived_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (a : F ⟶ G) :
    DerivedCategory.Plus.Q.map ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map
      (etaleSheafInDegreeZeroMap X a)) ≫ etaleDirectImageToDerived f G =
      etaleDirectImageToDerived f F ≫ (etaleDerivedDirectImage f).map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a)) :=
  (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    (etaleSheafInDegreeZeroMap X a)

/-- Applying the ordinary direct image to `F[0]` is the single complex of
`f_*F`, using the canonical comparison for an additive functor. -/
def etaleDirectImageDegreeZeroIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj (etaleSheafInDegreeZero X F) ≅
      etaleSheafInDegreeZero Y ((etaleDirectImage f AddCommGrpCat.{u}).obj F) :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    (((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexSingleFunctor 0).app F)

/-- The localization arrow with source literally the ordinary direct image
sheaf in degree zero. -/
def etaleLocalizationArrow {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage f AddCommGrpCat.{u}).obj F)) ⟶
      (etaleDerivedDirectImage f).obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
  DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso f F).inv ≫
    etaleDirectImageToDerived f F

/-- The actual localization arrow extends to a derived distinguished
triangle. No assertion about the cofiber's support is included. -/
theorem etaleLocalizationArrow_triangle {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ∃ (C : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}))
      (g : _ ⟶ C) (h : C ⟶ _),
      Triangle.mk (etaleLocalizationArrow f F) g h ∈ distTriang _ :=
  distinguished_cocone_triangle (etaleLocalizationArrow f F)

end ZInQ.Manuscript.RC.KatoSupport
