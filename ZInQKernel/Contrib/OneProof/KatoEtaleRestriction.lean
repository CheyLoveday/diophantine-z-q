module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma
public import ZInQKernel.Contrib.OneProof.KatoEtaleExactness
public import ZInQKernel.Contrib.OneProof.KatoEtaleH2Comparison

/-! Restriction of derived global sections along an arbitrary morphism of
schemes, and the degree-two kernel statement from a commutative square.

The restriction `RΓ(Y, −) ⟶ RΓ(T, g^* −)` is the natural transformation
induced, by the universal property of right-derived functors, from pullback of
sections `Γ(Y, −) ⟶ Γ(T, g^* −)` (adjunction unit followed by `Γ(Y, g_* −) ≅ Γ(T, −)`).
The kernel statement needs only a commuting square on the second arrows with an
isomorphism on the boundary term, not a full morphism of triangles. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Square

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

open DerivedCategory CochainComplex.mappingCone

/-- Degree-two exactness from a commutative square into the local inflation
cone: for a distinguished triangle `G`, a map `φ₂` from its middle term to the
local cochains and an isomorphism `φ₃` from its boundary term to the cone of
inflation, compatible with the second arrows, the image of `H²(G.mor₁)` is the
kernel of `H²(φ₂)`. -/
theorem H2_exact_of_square {G : Triangle (DerivedCategory C)} (hG : G ∈ distTriang _)
    {A L : CochainComplex C ℤ} (infl : A ⟶ L)
    (φ₂ : G.obj₂ ⟶ Q.obj L) (φ₃ : G.obj₃ ⟶ Q.obj (CochainComplex.mappingCone infl)) [IsIso φ₃]
    (hc : G.mor₂ ≫ φ₃ = φ₂ ≫ Q.map (inr infl))
    (h₂ : IsZero ((homologyFunctor C 2).obj (Q.obj A)))
    (h₃ : IsZero ((homologyFunctor C 3).obj (Q.obj A))) :
    ∃ hzero : (homologyFunctor C 2).map G.mor₁ ≫ (homologyFunctor C 2).map φ₂ = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  let H := homologyFunctor C 2
  have hI : IsIso (H.map (Q.map (inr infl))) := isIso_H2_localInflationCone infl h₂ h₃
  let e : H.obj G.obj₃ ≅ H.obj (Q.obj L) :=
    asIso (H.map φ₃) ≪≫ (asIso (H.map (Q.map (inr infl)))).symm
  have he : H.map G.mor₂ ≫ e.hom = H.map φ₂ := by
    change H.map G.mor₂ ≫ H.map φ₃ ≫ inv (H.map (Q.map (inr infl))) = H.map φ₂
    rw [← Category.assoc, ← H.map_comp, hc, H.map_comp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hz : H.map G.mor₁ ≫ H.map φ₂ = 0 := by
    rw [← he, ← Category.assoc, ← H.map_comp, comp_distTriang_mor_zero₁₂ _ hG, H.map_zero,
      zero_comp]
  refine ⟨hz, ShortComplex.exact_of_iso ?_ (HomologySequence.exact₂ G hG 2)⟩
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_
  · simp
  · change 𝟙 _ ≫ H.map φ₂ = H.map G.mor₂ ≫ e.hom
    rw [Category.id_comp, he]

end Square

section Composition

variable {A B C : Type*} [Category A] [Category B] [Category C]
  [Preadditive A] [Preadditive B] [Preadditive C] (J : A ⥤ B) (P : B ⥤ C) [J.Additive] [P.Additive]

/-- The bounded-below chain-map functor of a composite is the composite, degreewise. -/
def etaleRestrictionMapCochainComplexPlusCompIso :
    J.mapCochainComplexPlus ⋙ P.mapCochainComplexPlus ≅ (J ⋙ P).mapCochainComplexPlus := by
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)
  refine NatIso.ofComponents
    (fun K => (CochainComplex.Plus.fullyFaithfulι C).preimageIso (e.app K.obj)) ?_
  intro X Y f
  apply (CochainComplex.Plus.fullyFaithfulι C).map_injective
  exact e.hom.naturality f.hom

end Composition

local instance etaleRestrictionDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance etaleRestrictionDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

/-- Pullback of sections along `g`: the adjunction unit followed by
`Γ(Y, g_* −) ≅ Γ(T, −)`. -/
def etaleGammaPullback {T Y : Scheme.{u}} (g : T ⟶ Y) :
    etaleGamma Y ⟶ etaleInverseImage g ⋙ etaleGamma T :=
  (Functor.leftUnitor _).inv ≫ whiskerRight (etaleInverseImageAdjunction g).unit (etaleGamma Y) ≫
    (Functor.associator _ _ _).hom ≫
      whiskerLeft (etaleInverseImage g) (etaleDirectImageGammaIso g).hom

/-- The derived inverse image on bounded-below complexes. -/
abbrev etaleDerivedInverseImage {T Y : Scheme.{u}} (g : T ⟶ Y) :
    DerivedCategory.Plus (EtaleAb Y) ⥤ DerivedCategory.Plus (EtaleAb T) :=
  (etaleInverseImage g).rightDerivedFunctorPlus

/-- The complex-level comparison inducing the derived restriction. -/
def etaleDerivedPullbackSectionsUnit {T Y : Scheme.{u}} (g : T ⟶ Y) :
    (etaleGamma Y).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙
        (etaleDerivedInverseImage g ⋙ (etaleGamma T).rightDerivedFunctorPlus) :=
  whiskerRight (NatTrans.mapCochainComplexPlus (etaleGammaPullback g)) DerivedCategory.Plus.Q ≫
    whiskerRight (etaleRestrictionMapCochainComplexPlusCompIso (etaleInverseImage g) (etaleGamma T)).inv
      DerivedCategory.Plus.Q ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (etaleInverseImage g).mapCochainComplexPlus
      (etaleGamma T).rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (etaleInverseImage g).rightDerivedFunctorPlusUnit
      (etaleGamma T).rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

/-- Restriction of derived global sections along an arbitrary morphism of
schemes: `RΓ(Y, −) ⟶ RΓ(T, g^* −)`. -/
def etaleDerivedPullbackSections {T Y : Scheme.{u}} (g : T ⟶ Y) :
    (etaleGamma Y).rightDerivedFunctorPlus ⟶
      etaleDerivedInverseImage g ⋙ (etaleGamma T).rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc _ (etaleGamma Y).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso (EtaleAb Y)) _ (etaleDerivedPullbackSectionsUnit g)

/-- On a complex, the derived restriction is the pullback of sections followed
by the canonical maps to derived sections on `T`. -/
theorem etaleDerivedPullbackSections_fac {T Y : Scheme.{u}} (g : T ⟶ Y)
    (K : CochainComplex.Plus (EtaleAb Y)) :
    (etaleGamma Y).rightDerivedFunctorPlusUnit.app K ≫
      (etaleDerivedPullbackSections g).app (DerivedCategory.Plus.Q.obj K) =
      (etaleDerivedPullbackSectionsUnit g).app K :=
  Functor.rightDerived_fac_app _ _ _ _ _ K

/-- Restriction is compatible with every map of complexes on `Y`, in particular
with the second arrow of the localization triangle. -/
theorem etaleDerivedPullbackSections_naturality {T Y : Scheme.{u}} (g : T ⟶ Y)
    {X₁ X₂ : DerivedCategory.Plus (EtaleAb Y)} (f : X₁ ⟶ X₂) :
    (etaleGamma Y).rightDerivedFunctorPlus.map f ≫ (etaleDerivedPullbackSections g).app X₂ =
      (etaleDerivedPullbackSections g).app X₁ ≫
        (etaleGamma T).rightDerivedFunctorPlus.map ((etaleDerivedInverseImage g).map f) :=
  (etaleDerivedPullbackSections g).naturality f

/-- The degree-two kernel statement on the actual global localization triangle,
from a square on its second arrow. -/
theorem etaleGlobalLocalization_H2_exact_of_square {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {A L : CochainComplex AddCommGrpCat.{u} ℤ} (infl : A ⟶ L)
    (φ₂ : (etaleGlobalLocalizationTriangleD j F g h).obj₂ ⟶ DerivedCategory.Q.obj L)
    (φ₃ : (etaleGlobalLocalizationTriangleD j F g h).obj₃ ⟶
      DerivedCategory.Q.obj (CochainComplex.mappingCone infl)) [IsIso φ₃]
    (hc : (etaleGlobalLocalizationTriangleD j F g h).mor₂ ≫ φ₃ =
      φ₂ ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr infl))
    (h₂ : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj
      (DerivedCategory.Q.obj A)))
    (h₃ : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 3).obj
      (DerivedCategory.Q.obj A))) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD j F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map φ₂ = 0,
      (ShortComplex.mk _ _ hzero).Exact :=
  H2_exact_of_square (G := etaleGlobalLocalizationTriangleD j F g h)
    (DerivedCategory.Plus.ι.map_distinguished _ (etaleGlobalLocalization_triangle j F g h hT))
    infl φ₂ φ₃ hc h₂ h₃

end ZInQ.Manuscript.RC.KatoSupport
