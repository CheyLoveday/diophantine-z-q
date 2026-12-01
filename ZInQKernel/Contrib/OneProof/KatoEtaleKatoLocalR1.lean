import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2Lim
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficientGlobal
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalLayer

/-! # Reduction of R1 to a sheaf identity on `Spec ℚ₂`

Notation as in `KatoEtaleLocalCoefficient` and `KatoEtaleGenericPointAt2`: `Y = Spec ℤ[1/2]`,
`π = katoTowPi n : Y_n ⟶ Y`, `g = katoGPg : Spec ℚ₂ ⟶ Y`, `ε = ε_n : Spec L'_n ⟶ Spec ℚ₂`,
`F = j_* galoisSheaf N`.

* `katoKLR1Left M n N`: the sheaf map `g^* j_* (N ⊗ ℤ[G_n])~ ⟶ E^{-1}(M₂ ⊗ ℤ[G_n])` obtained from
  `g^*` of the global induced-sheaf isomorphism `katoLCGlobalIso`, finite base change
  `g^* π_* π^{-1} F ≅ ε_* g'^* π^{-1} F ⟶ ε_* ε^{-1} g^* F` and the local induced-sheaf isomorphism
  `katoLCLocalCoeffIso`.
* `katoKLLocalRes_eq`, `katoKLGPLocRes_eq`: both local restrictions through `katoGPDerivedLoc`.
* `katoKLR1_left_eq`: the left side of R1 is `katoGPDerivedLoc` followed by `RΓ(Spec ℚ₂, -)` of
  `katoKLR1Left` and of `katoGPIso ⊗ ℤ[G_n]`; `katoKLR1_iff`: R1 in this normal form. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- The sheaf part of the left side of R1: `g^*` of the global induced-sheaf isomorphism, finite
base change and the local induced-sheaf isomorphism,
`g^* j_* (N ⊗ ℤ[G_n])~ ⟶ E^{-1}(M₂ ⊗ ℤ[G_n])`, `M₂ = E(g^* j_* Ñ)`. -/
def katoKLR1Left (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ⟶
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
          (katoLCLocalModule ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) :=
  (etaleInverseImage katoGPg).map ((katoLCGlobalIso n M).inv.app N) ≫
    (etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
      (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
        (S := Localization.Away (2 : 𝓞 (Kn n))))
      (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
        (katoLCPadic_isPullback n)).app
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
    (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom

/-- `katoGPDerivedLoc` unfolded. -/
theorem katoKL_derivedLoc_eq (B : EtaleAb katoTowY) :
    (etaleDerivedPullbackSections katoGPg).app
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero katoTowY B)) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (etaleFBCInverseImageDegreeZero katoGPg B).hom = katoGPDerivedLoc B :=
  rfl

/-- **The Shapiro-route local restriction through `katoGPDerivedLoc`.** -/
theorem katoKLLocalRes_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) =
      katoGPDerivedLoc ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
            ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
              ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n)
              (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
                (S := Localization.Away (2 : 𝓞 (Kn n))))
              (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
                ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
                  ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
                    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
            (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
              ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n)).app
                  ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
                    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
            (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
              ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom))) := by
  rw [katoLCLocalRes, etaleLG_shapiroRes_eq]
  simp only [Functor.map_comp, Category.assoc, etaleSheafInDegreeZeroMap_comp]
  rw [← Category.assoc ((etaleDerivedPullbackSections katoGPg).app _), katoKL_derivedLoc_eq]

/-- `katoGPLocRes` through `katoGPDerivedLoc`. -/
theorem katoKLGPLocRes_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoGPLocRes M N =
      katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoGPSheafIso M).hom.app N))) := by
  rw [katoGPLocRes, Functor.map_comp, ← Category.assoc, katoKL_derivedLoc_eq]
  rfl

/-- The left side of R1 in normal form, for an arbitrary map `h` out of
`RΓ(Spec ℚ₂, E^{-1}(M₂ ⊗ ℤ[G_n]))`. -/
theorem katoKLR1_left_eq_gen (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    {Z : DerivedCategory.Plus AddCommGrpCat.{0}}
    (h : (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
            (katoLCLocalModule ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
              ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))))) ⟶ Z) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫ h =
    katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoKLR1Left M n N))) ≫ h := by
  have hN := katoGPDerivedLoc_naturality ((katoLCGlobalIso n M).inv.app N)
  dsimp only [Functor.comp_obj] at hN
  rw [katoKLLocalRes_eq, Category.assoc (katoGPDerivedLoc _),
    ← Category.assoc ((etaleGamma katoTowY).rightDerivedFunctorPlus.map _), hN, Category.assoc]
  congr 1
  simp only [katoKLR1Left, etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Category.assoc]

/-- The left side of R1 in normal form. -/
theorem katoKLR1_left_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoKLR1Left M n N))) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) :=
  katoKLR1_left_eq_gen M n N (katoLCCoeffFun.map
    ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)))

/-- **R1 in normal form.** The statement R1 (agreement of the Shapiro-route local restriction with
`katoGPLocResT` up to the translation by `τ`) is equivalent to the identity
`katoGPDerivedLoc ≫ RΓ(katoKLR1Left) ≫ RΓ(katoGPIso ⊗ ℤ[G_n]) = katoGPLocResT ≫ RΓ(τ)`, in which the
left side is a single sheaf map on `Spec ℚ₂` after `katoGPDerivedLoc`. -/
theorem katoKLR1_iff (τ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ((etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
        (katoLCResDecomp.obj N))) ↔
    (katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoKLR1Left M n N))) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
        (katoLCResDecomp.obj N))) := by
  rw [katoKLR1_left_eq]

end ZInQ.Manuscript.RC.KatoSupport
