import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_X_CloudB3RC53_EvenUpper_Cubes

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3` (generated): its declarations over the central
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
/-- **(3.3b) from RC11's inputs** (PROVED: batch 3's `evenUpperInputsAt_of'NB` and
`evenUpper33b_of_inputsAtNB`, with the Kummer sequence in rank zero proved). -/
theorem evenUpper33b_of_RC11InputsNBNC {ℓ : ℕ} (W : WData ℓ) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hL : LstarTargetOdd W.toRCData) (hN : LstarNormalizedNC W.toRCData)
    (h : EvenUpperRC11InputsNC W) : ∃ C₁ : ℤ, EvenUpper33b W C₁ := by
  obtain ⟨unitSym, C₀, N₀, h33a, h32, hcubes⟩ := h
  obtain ⟨L, hLW⟩ := hN
  exact EvenUpper.evenUpper33b_of_inputsAtNB W P
    ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hℓ hL
    (EvenUpper.evenUpperInputsAt_of'NBNC W unitSym C₀ h33a L hLW (h32 L hLW) hcubes)

end ZInQ.Manuscript.RC.Wiring
