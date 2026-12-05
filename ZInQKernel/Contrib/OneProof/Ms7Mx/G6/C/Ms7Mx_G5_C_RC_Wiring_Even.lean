import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even` (generated): its declarations over the central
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

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
/-- **`lstar_ne_zero_iff`** (PROVED from lane RC11's `CentralNormalization.lstar_ne_zero_iff`). -/
theorem lstarTarget_ofNBNC {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hRN : Nonvanishing.FromRC8.RootNumberExistsM)
    {D : RCData ℓ} (hN : LstarNormalizedNC D) (hMod : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) :
    LstarTargetOdd D := by
  obtain ⟨N, hN⟩ := hN
  intro h hh hho
  have hE : (Etw ℓ h).IsElliptic := by
    rw [Etw_eq_curve]
    exact PoleRC.curve_isElliptic (by exact_mod_cast mul_ne_zero hh (by exact_mod_cast hℓ.1.ne'))
  obtain ⟨w, -, -, F, hF, -⟩ := hRN _ hE
    (hMod.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hh hho)
  rw [← hN]
  exact N.lstar_ne_zero_iff hh
    (ZInQ.Manuscript.RC.BirchManin.qtwist_ecurve_odd (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hho) hF

end ZInQ.Manuscript.RC.Wiring
