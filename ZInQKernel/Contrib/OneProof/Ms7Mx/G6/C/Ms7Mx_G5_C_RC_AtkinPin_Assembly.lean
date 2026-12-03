import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AtkinPin_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Gz34Instance_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_OddModels

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AtkinPin_Assembly` (generated): its declarations over the central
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

set_option autoImplicit false
noncomputable section
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.AtkinPin

/-- The existing shared modularity input suffices; no further newform
comparison is required. -/
def consumerNewformNBNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W)
    [NeZero (newformLevel (Ecurve ℓ))] (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) :
    ConsumerNewformNC I := by
  letI := I.hE
  let H := ElkikMD.curveNewform_eq_assemblyFormNB hM I.f I.hf
  exact ⟨H.choose, H.choose_spec.1.1, DFunLike.coe_injective
    ((H.choose.coe_toCuspFormGamma0 _).trans H.choose_spec.2.symm)⟩

open O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose SelectorTotal
end ZInQ.Manuscript.RC.AtkinPin
