import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1SheafUnif
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Proper

/-! # R1

The identity R1 of `katoKLR1_iff`, in the form "`H^*(katoLCGlobalIso⁻¹)` followed by the local
restriction and `katoGPIso ⊗ ℤ[G_n]` equals `katoGPLocResT` followed by a translation", from the sheaf
identity `katoR1_sheaf` and the re-association `katoR1_of_sheaf_exists`.

`katoR1_R1_tau`: the same with the translation `katoR1Tau n`, uniform in `N`. -/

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

/-- **R1.** -/
theorem katoR1_R1 (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ∃ τ : katoTowG n,
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
        katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
          ((katoGPIso M).hom.app N)) =
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
          (katoLCResDecomp.obj N)) :=
  katoR1_of_sheaf_exists M n N (katoR1_sheaf M n N)

/-- **R1 with the uniform translation `katoR1Tau n`.** -/
theorem katoR1_R1_tau (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (katoR1Tau n)).app
        (katoLCResDecomp.obj N)) :=
  katoR1_of_sheaf M n N (katoR1Tau n) (katoR1_sheaf_tau M n N)

end ZInQ.Manuscript.RC.KatoSupport
