import ZInQKernel.Contrib.OneProof.Ms4Final.Final
import ZInQKernel.Contrib.OneProof.Ms4Repair.Regular

/-!
# Theorem 5.3 over the corrected address package, with the regularity input reduced

Manuscript `diophantine_zq.tex`, Theorem 5.3 (tex 2403–2446, 2584–2603), Lemma
`ex:arith-common-coordinate` (tex 4142–4155).

The address package and the address cores now ask only that the indices be finite, so an address
with no unused prime (where the text has no chain, tex 4150) carries a package and a core
(`Ms4Repair.addressPackageEmpty`, `Ms4Repair.addrCoreEmpty`). The final theorem of the combined
tree is unchanged in its statement and is rebuilt over the corrected package.

* **`restrictedConverseGenuine_of_leavesMS4R`** (PROVED): the final theorem with its input
  `hreg : CoreRegular core` replaced by `CorePrimRegular core` (the primitive coordinate is regular
  at `t = 0`, the hypothesis of tex 4153) and `CoreUnitIdentity core` (the unit identity
  `ũ_x = ε_x u_{prim,x}` of tex 4150–4152), through `coreRegular_of_unit`.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.MsAppFLocal (MiyakeThm4617)
open ZInQ.Manuscript.RC.Ms2AppFLocal (CasselmanOldspacePS)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3Clearing (ClrLeafS3 clrLeafS3_target)
open ZInQ.Contrib.OneProof.Ms3Calibration (PostLeavesTC TwistTorsionUniform cal3_calibrationTarget
  ms3_rankOne KcEmbeddingComparison KcPlaceComparisonS)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta)
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs appEOfT3)
open ZInQ.Contrib.OneProof.Ms3OddAppF (RefsOdd extraRows_hSunit SievedConstituentInputs
  intrinsicData)
open ZInQ.Contrib.OneProof.Ms4Final

/-- **Theorem 5.3 with the regularity input reduced to the text's hypothesis and unit identity**
(tex 2403–2446, 4150–4155). PROVED. -/
theorem restrictedConverseGenuine_of_leavesMS4R (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : CoreFamily C₀ T D₀ serre Lv.cmJ milne iwasawa)
    (hP : CorePrimRegular core) (hε : CoreUnitIdentity core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ,
      ThetaSetup ((dataM (base3 Lv (coordBase C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3 Lv (coordBase C₀ T core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS4 Lv hWN hW hR (coordBase C₀ T core) C₀ T Θ pins serre milne iwasawa hES
      (fun ℓ h δ hℓ hodd hS2N c =>
        ms4_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core (coreRegular_of_unit core hP hε) Θ hℓ
          hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS4 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hES core
    (coreRegular_of_unit core hP hε) Θ pins hTa L

end ZInQ.Contrib.OneProof.Ms4Repair
