import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.GlueSweep.Even

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
/-- **`L_*(h) ≠ 0` exactly when `ord_{s=1} L(E^{(h)}, s) = 0`, with no continuation given**
(tex 1825–1830, 1841–1843; PROVED from `PoleS12.BCDTThmA` (`Prints.bcdt`) and lane RC8's GLUE
`HasseConvergence`). Consumer: lane RC11's `CentralNormalization.lstar_ne_zero_iff` (hypothesis
`hF : IsLContinuation (qtwist E h) F` removed; discharger `twistContinuation_of_bcdtNB`). -/
theorem lstar_ne_zero_iff_of_bcdtNBNC (hH : PrintsAnalytic.HasseConvergence)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (L : ZInQ.Manuscript.RC.Even.CentralNormalizationNC E)
    (hAM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) {h : ℤ} (hh : h ≠ 0) (hho : Odd h) :
    L.Lstar h ≠ 0 ↔ AnalyticRank (qtwist E (h : ℚ)) 0 := by
  obtain ⟨F, hF⟩ := twistContinuation_of_bcdtNB hH E hAM h hh hho
  exact L.lstar_ne_zero_iff hh (hTM h hho) hF

end ZInQ.Manuscript.RC.GlueSweep.Even
