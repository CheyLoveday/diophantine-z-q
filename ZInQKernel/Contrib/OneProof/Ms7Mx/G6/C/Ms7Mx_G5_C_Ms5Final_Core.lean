import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms5Final_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddMin_Canonical
import ZInQKernel.Contrib.OneProof.BirchManin.Normalization

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms5Final_Core` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms5Final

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
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB)
open ZInQ.Contrib.OneProof.Ms2Calibration (GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
section Addr

/-- **Analytic rank `0` from a nonzero central value** (PROVED): the twist is elliptic, so it has
an `L`-continuation (the modular newform print, through its root number); the normalized central
value is a nonzero multiple of its value at `1`, so that value is nonzero and the order of
vanishing at `1` is `0`. -/
theorem analyticRank_zero_of_lstarNBNC (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    {ℓ : ℕ} (C : CentralNormalizationNC (Ecurve ℓ)) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) {k : ℤ} (hk : k ≠ 0)
    (hko : Odd k) (hL : C.Lstar k ≠ 0) : AnalyticRank (Etw ℓ k) 0 := by
  obtain ⟨w, N, -, F, hF, -⟩ := ZInQ.Manuscript.RC.PrintsAnalytic.exists_rootNumberNB hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (ellA_of hℓ.1 hk)
    (hM.2.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hk hko)
  have ha := C.anchor k hk (ZInQ.Manuscript.RC.BirchManin.qtwist_ecurve_odd (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hko) F hF
  have hF1 : F 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at ha
    exact hL (by exact_mod_cast ha)
  refine ⟨F, hF.1, hF.2, ?_⟩
  have := analyticOrderAt_eq_zero.mpr (Or.inr hF1)
  simpa using this

end Addr

end ZInQ.Contrib.OneProof.Ms5Final
