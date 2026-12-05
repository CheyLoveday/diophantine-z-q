import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms5Final_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Canonical

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Core` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms6Final

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms2Calibration (GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.OneProof.Ms5Final (etaF_eq_one_of_unusedAt_eq_empty analyticRank_zero_of_lstarNBNC)
section Addr

variable {kSel : ℕ → ℤ → ℤ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
/-- **The companion fact of the index datum from the companion leaf of a final datum**
(PROVED): the first eight conjuncts read only `k`, the support and `h_*`; the ninth, analytic rank
`0` of the twist, comes from `L_*(k) ≠ 0` with `L_*` that of a normalization `C` of `E_ℓ`, `ℓ > 0`
(`analyticRank_zero_of_lstarNBNC`). -/
theorem idx_companionFactK_of_leafNBNC (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    {X : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (C : CentralNormalizationNC (Ecurve ℓ)) (hC : (X ℓ h).Lstar = C.Lstar)
    (hodd : ¬ ((canonDataK X kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK X kSel ℓ h).withChoices h δ)) :
    CompanionFact (idxDataK D₀ kSel ℓ h).toRCData := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := companion hodd
  have hko : Odd ((canonDataK X kSel ℓ h).withChoices h δ).kfin := Int.odd_iff.mpr (by omega)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    analyticRank_zero_of_lstarNBNC hM C hℓ h1.ne hko ?_⟩
  have e : ((canonDataK X kSel ℓ h).withChoices h δ).toRCData.Lstar = C.Lstar := hC
  rw [e] at h9
  exact h9

end Addr

end ZInQ.Contrib.OneProof.Ms6Final
