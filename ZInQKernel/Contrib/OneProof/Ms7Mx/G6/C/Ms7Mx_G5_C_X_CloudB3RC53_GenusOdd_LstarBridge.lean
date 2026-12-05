import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge` (generated): its declarations over the central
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
open NumberField
namespace ZInQ.Contrib.CloudB3RC53.GenusOdd

open ZInQ.Contrib.CloudB3RC53.CST
/-- **`Even.CentralNormalizationNC.Lstar` is a scaled `L_*`** (PROVED), given entire continuations of
the twists by negative integers (modularity with Hecke's theory, GLUE in the RC tree). -/
theorem lstarScaled_of_centralNormalizationNBNC {E : WeierstrassCurve ℚ}
    (N : ZInQ.Manuscript.RC.Even.CentralNormalizationNC E)
    (hcont : ∀ d : ℤ, d < 0 → Odd d → ∃ F, IsLContinuation (qtwist E d) F)
    (hTM : ZInQ.Manuscript.RC.BirchManin.TwistOddModel E) :
    LstarScaledOdd E N.Lstar := by
  refine ⟨N.Ωm, N.Ωm_pos.ne', fun d hd hdo => ?_⟩
  obtain ⟨F, hF⟩ := hcont d hd hdo
  have := N.anchor d hd.ne (hTM d hdo) F hF
  rw [ite_eq_right (by omega)] at this
  rw [Lval_eq hF]
  have hc : (((N.Lstar d : ℚ) : ℝ) : ℂ) = ((N.Lstar d : ℚ) : ℂ) := by push_cast; rfl
  rw [← hc, this]

end ZInQ.Contrib.CloudB3RC53.GenusOdd
