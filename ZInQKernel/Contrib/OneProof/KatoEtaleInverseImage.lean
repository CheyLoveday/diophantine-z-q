module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma
public import ZInQKernel.Contrib.OneProof.KatoEtaleStalkSupport
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Point.Category

/-! The étale inverse image along an arbitrary morphism of schemes, as the
left adjoint of the actual direct image; its stalk at a geometric point is the
stalk at the image point; hence it is exact, direct images preserve injectives,
and derived sections of a derived direct image are derived sections. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u w

local instance etaleInverseImageHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance etaleInverseImageStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

local instance etaleInverseImageDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance etaleInverseImageDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- Étale direct image preserves limits: after forgetting to presheaves it is
precomposition with base change, and forgetting creates limits. -/
instance etaleDirectImage_preservesLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesLimitsOfSize.{u, u} ((etaleBaseChange f).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology) where
  preservesLimitsOfShape {Jc} _ := by
    constructor
    intro K
    let D := (etaleBaseChange f).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology
    let e : D ⋙ sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ≅
        sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
          (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (etaleBaseChange f).op :=
      Iso.refl _
    have : PreservesLimit K (D ⋙ sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
      preservesLimit_of_natIso K e.symm
    exact preservesLimit_of_reflects_of_preserves D
      (sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u})

/-- The special adjoint functor theorem gives the inverse image: the sheaf
category is Grothendieck abelian, hence complete, well-powered and has a
coseparator. -/
instance etaleDirectImage_isRightAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((etaleBaseChange f).sheafPushforwardContinuous
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint := by
  have hX : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}
  have hY : IsGrothendieckAbelian.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Y AddCommGrpCat.{u}
  have : LocallySmall.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) := hY.locallySmall
  have : LocallySmall.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := hX.locallySmall
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating.{u} (isCoseparator_coseparator _) _

/-- The étale inverse image along `f`: Mathlib's sheaf pullback along base change. -/
abbrev etaleInverseImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (etaleBaseChange f).sheafPullback AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology

/-- Inverse image is left adjoint to the actual direct image. -/
def etaleInverseImageAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleInverseImage f ⊣ etaleDirectImage f AddCommGrpCat.{u} :=
  (etaleBaseChange f).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _

/-- Elements of naturally isomorphic functors form equivalent categories. -/
def elementsEquivOfIso {C : Type*} [Category C] {F G : C ⥤ Type w} (e : F ≅ G) :
    F.Elements ≌ G.Elements where
  functor := NatTrans.mapElements e.hom
  inverse := NatTrans.mapElements e.inv
  unitIso := NatIso.ofComponents (fun x => Functor.Elements.isoMk (Iso.refl _) (by
    simp [NatTrans.mapElements])) (by
      intro x y g
      apply Functor.Elements.hom_ext
      simp [NatTrans.mapElements])
  counitIso := NatIso.ofComponents (fun x => Functor.Elements.isoMk (Iso.refl _) (by
    simp [NatTrans.mapElements])) (by
      intro x y g
      apply Functor.Elements.hom_ext
      simp [NatTrans.mapElements])

/-- Geometric points of `X` give geometric points of `Y`: the base-changed
neighborhoods of `s` are the neighborhoods of `s ≫ f`. -/
def etaleComapFiberIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) :
    etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).fiber :=
  NatIso.ofComponents (fun V => Equiv.toIso
    { toFun := fun t => Over.homMk (t.left ≫ pullback.fst V.hom f)
        ((Category.assoc _ _ _).trans ((congrArg (fun k => t.left ≫ k) pullback.condition).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ f) (Over.w t)))))
      invFun := fun t => Over.homMk (pullback.lift t.left s (Over.w t)) (pullback.lift_snd _ _ _)
      left_inv := fun t => by
        have ht : t.left ≫ pullback.snd V.hom f = s := Over.w t
        apply Over.OverMorphism.ext
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · exact (pullback.lift_snd _ _ _).trans ht.symm
      right_inv := fun t => by
        apply Over.OverMorphism.ext
        exact pullback.lift_fst _ _ _ }) (by
    intro V V' g
    ext t
    apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => t.left ≫ k)
      (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))

/-- Isomorphic fiber functors give isomorphic stalk functors. -/
def pointSheafFiberIsoOfFiberIso {C : Type*} [Category C] {J : GrothendieckTopology C}
    {Φ₁ Φ₂ : J.Point.{w}} (e : Φ₁.fiber ≅ Φ₂.fiber) (A : Type*) [Category A]
    [HasColimitsOfSize.{w, w} A] : Φ₁.sheafFiber (A := A) ≅ Φ₂.sheafFiber := by
  let a : Φ₂ ⟶ Φ₁ := ⟨e.hom⟩
  let b : Φ₁ ⟶ Φ₂ := ⟨e.inv⟩
  have hba : b ≫ a = 𝟙 Φ₁ := GrothendieckTopology.Point.hom_ext (by
    rw [GrothendieckTopology.Point.comp_hom, GrothendieckTopology.Point.id_hom]
    exact e.hom_inv_id)
  have hab : a ≫ b = 𝟙 Φ₂ := GrothendieckTopology.Point.hom_ext (by
    rw [GrothendieckTopology.Point.comp_hom, GrothendieckTopology.Point.id_hom]
    exact e.inv_hom_id)
  exact
    { hom := a.sheafFiber
      inv := b.sheafFiber
      hom_inv_id := by
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, hba,
          GrothendieckTopology.Point.Hom.sheafFiber_id]
      inv_hom_id := by
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, hab,
          GrothendieckTopology.Point.Hom.sheafFiber_id] }

instance etaleBaseChange_representablyFlat {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RepresentablyFlat (etaleBaseChange f) := by
  let _ : PreservesFiniteLimits (etaleBaseChange f) := by
    exact MorphismProperty.Over.instPreservesFiniteLimitsTopPullback
      (P := (@Etale : MorphismProperty Scheme.{u})) f
  exact flat_of_preservesFiniteLimits _

instance etaleComap_initiallySmall {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    InitiallySmall.{u} (etaleBaseChange f ⋙ (Scheme.pointSmallEtale s).fiber).Elements :=
  initiallySmall_of_initial_of_initiallySmall (elementsEquivOfIso (etaleComapFiberIso f s)).inverse

/-- The stalk of the inverse image at a geometric point is the stalk at its
image point, through Mathlib's comap of points along base change. -/
def etaleInverseImageStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    etaleInverseImage f ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u}) ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber :=
  ((Scheme.pointSmallEtale s).sheafFiberComapIso (etaleBaseChange f)
      (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u}).symm ≪≫
    pointSheafFiberIsoOfFiberIso (etaleComapFiberIso f s) AddCommGrpCat.{u}

/-- The étale inverse image preserves monomorphisms: check on Mathlib's
conservative family of geometric points, where it is a stalk functor. -/
instance etaleInverseImage_preservesMonomorphisms {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleInverseImage f).PreservesMonomorphisms where
  preserves {G G'} φ _ := by
    rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectMonomorphisms
      AddCommGrpCat.{u}).mono_iff]
    rintro ⟨Φ, ⟨x⟩⟩
    let s := etaleResiduePoint X x
    let e := etaleInverseImageStalkIso f s
    change Mono ((Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseImage f).map φ))
    have h : (Scheme.pointSmallEtale s).sheafFiber.map ((etaleInverseImage f).map φ) =
        e.hom.app G ≫ (Scheme.pointSmallEtale (s ≫ f)).sheafFiber.map φ ≫ e.inv.app G' := by
      rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
      rfl
    rw [h]
    infer_instance

/-- Hence the actual direct image preserves injective sheaves. -/
theorem etaleDirectImage_injective {X Y : Scheme.{u}} (f : X ⟶ Y) (I : EtaleAb X)
    (hI : Injective I) : Injective ((etaleDirectImage f AddCommGrpCat.{u}).obj I) :=
  Injective.injective_of_adjoint (etaleInverseImageAdjunction f) I

/-- Leray's derived composition for an arbitrary morphism of schemes:
derived sections of the derived direct image are derived sections. -/
def etaleDerivedDirectImageGammaIsoGeneral {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleDerivedDirectImage f ⋙ etaleDerivedGamma Y ≅ etaleDerivedGamma X := by
  let J := etaleDirectImage f AddCommGrpCat.{u}
  let P := etaleGamma Y
  let e := etaleDirectImageGammaIso f
  let i := rightDerivedPlusCompIsoOfInjective J P (etaleDirectImage_injective f)
  let ec : (J ⋙ P).mapCochainComplexPlus ≅ (etaleGamma X).mapCochainComplexPlus :=
    { hom := e.hom.mapCochainComplexPlus
      inv := e.inv.mapCochainComplexPlus
      hom_inv_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id]
      inv_hom_id := by rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id] }
  exact i.symm ≪≫ Functor.rightDerivedNatIso (J ⋙ P).rightDerivedFunctorPlus
    (etaleGamma X).rightDerivedFunctorPlus (J ⋙ P).rightDerivedFunctorPlusUnit
    (etaleGamma X).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso (EtaleAb X))
    (isoWhiskerRight ec DerivedCategory.Plus.Q)

end ZInQ.Manuscript.RC.KatoSupport
