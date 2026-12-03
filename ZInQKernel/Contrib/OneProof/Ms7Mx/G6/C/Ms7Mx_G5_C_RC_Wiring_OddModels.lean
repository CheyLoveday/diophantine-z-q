import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_GenusOdd34

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd Filter Topology
/-- **(O.8)'s inputs from the odd instance** (PROVED: lane RC23's `visibilityInputs_of_modelsNB`;
admissible parameters are prepared, `PreparedGlue`, and prepared parameters are GenusOdd's,
`GenusOddInstanceNC.hprep`; `j_gen` is the selection's, `GenusOddInstanceNC.hjg`). -/
theorem visibilityInputs_of_oddInstanceNBNC {ℓ : ℕ} {W : WData ℓ} (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hArtin : ArtinFactorization) (I : OddInstanceNC W) (hglue : PreparedGlue W) :
    VisibilityInputs W.toRCData := by
  have := I.hE
  exact Visibility.visibilityInputs_of_modelsNB W.toRCData P hArtin I.hf I.hLat I.hNC I.hκ I.hgp
    I.selG (fun _ Dd _ => congrFun I.hjg Dd) I.hL I.ev
    (fun θ Dd hD => I.hprep Dd (hglue θ Dd hD)) I.hsign I.ω I.T I.hcore

end ZInQ.Manuscript.RC.Wiring
