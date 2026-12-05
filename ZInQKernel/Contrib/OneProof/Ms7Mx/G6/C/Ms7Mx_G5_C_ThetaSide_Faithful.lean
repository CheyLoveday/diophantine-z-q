import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_AtkinPin_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.ThetaSide_Faithful` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin
section GenusData

open GenusData OddStagedLeaf
/-- The genus instance from the leaves has a rational scale (PROVED). -/
theorem hr_genusDataNBNC (Lv : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalizationNC (Ecurve ℓ)) :
    ∃ c : ℚ, (c : ℂ) = (genusOddInstance_of_leavesNBNC Lv hℓ W hW N).κ :=
  (paramInputsNBNC Lv hℓ W hW N).hr

/-- The genus instance from the leaves selects a datum at every prepared parameter, without a
rank condition (PROVED). -/
theorem sel_genusDataNBNC (Lv : GenusLeavesNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalizationNC (Ecurve ℓ)) :
    ∀ D, (genusDataNBNC Lv hℓ W hW N).prepared D →
      ((genusOddInstance_of_leavesNBNC Lv hℓ W hW N).selG D).isSome := fun D hD =>
  Gz34Instance.selectGenus_isSome _ _ (CMScope.genusValuesNBNC (paramInputsNBNC Lv hℓ W hW N))
    ((genusOddInstance_of_leavesNBNC Lv hℓ W hW N).hprep D hD)

end GenusData

end ZInQ.Manuscript.RC.ThetaBound
