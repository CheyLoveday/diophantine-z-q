module

public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma
public import ZInQKernel.Contrib.OneProof.KatoLocalInflationCone

/-! The degree-two kernel computation on the exact global étale
localization triangle. The arithmetic comparison with the local term is
supplied by the closed-support and henselian-trait identifications. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} := HasDerivedCategory.standard _

/-- The original global étale triangle, viewed in the derived category
in which the degree-two local inflation computation is made. -/
def etaleGlobalLocalizationTriangleD {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : (etaleDerivedDirectImage j).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Y
      ((etaleDirectImage j AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧) :
    Triangle (DerivedCategory AddCommGrpCat.{u}) :=
  DerivedCategory.Plus.ι.mapTriangle.obj (etaleGlobalLocalizationTriangle j F g h)

/-- The checked local inflation argument applies to the actual first arrow
on global étale cohomology. `c` must be constructed by the supported
comparison with the ordinary local cochains. `c.hom₂` is the map to
identify with ordinary local restriction, not an assumed kernel equality. -/
theorem etaleGlobalLocalization_H2_exact {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hT : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
    {A L : CochainComplex AddCommGrpCat.{u} ℤ} (infl : A ⟶ L)
    (c : etaleGlobalLocalizationTriangleD j F g h ⟶ localInflationTriangle infl)
    [IsIso c.hom₃]
    (h₂ : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj
      (DerivedCategory.Q.obj A)))
    (h₃ : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 3).obj
      (DerivedCategory.Q.obj A))) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD j F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map c.hom₂ = 0,
      (ShortComplex.mk _ _ hzero).Exact :=
  H2_exact_at_ordinaryRestriction (G := etaleGlobalLocalizationTriangleD j F g h)
    (DerivedCategory.Plus.ι.map_distinguished _ (etaleGlobalLocalization_triangle j F g h hT))
    infl c h₂ h₃

end ZInQ.Manuscript.RC.KatoSupport
