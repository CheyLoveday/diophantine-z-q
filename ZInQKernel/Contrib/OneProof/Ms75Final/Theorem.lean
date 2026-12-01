import ZInQKernel.Contrib.OneProof.Ms75Final.Core

/-!
# Theorem 5.3, edition MS7.5: the theorem

**`restrictedConverseGenuine_of_leavesMS75`** (PROVED): Theorem 5.3 (the restricted converse)
from the inputs of edition MS7.5. Against `Ms74Final.restrictedConverseGenuine_of_leavesMS74`:

* the binder `core` is replaced by the inputs `K : CoreInputsMS75 …` of its producer
  (`coreMS75`); the prints the producer reads (`rloc`, `rglob`, `p51`, `B`) are binders, and the
  leaves no longer ask them;
* `p21`, `p23`, `p28` are replaced by Milne ADT Thm I.2.1, Cor. I.2.3 and Thm I.2.8 over the
  hypothesis of p. 26 (`q21`, `q23`, `q28`; `Ms7E24.milneADT_I_2_x_printed_of_p26`);
* `iwasawa` is PROVED from `jw` (Jannsen–Wingberg, Thm 2) and `nsw` (the tame structure,
  Neukirch–Schmidt–Wingberg (7.5.1)–(7.5.2)) (`Ms7E23.iwasawa_of_JW`);
* the leaves are `RCLeavesMS75`.

The conclusion is the one of edition MS7.4: `RestrictedConverseGenuine`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74)

/-- **Theorem 5.3, edition MS7.5** (PROVED). The binders of
`Ms74Final.restrictedConverseGenuine_of_leavesMS74` with `core` produced from `K` (`coreMS75`),
the Milne prints over the hypothesis of p. 26, the Iwasawa generators from `jw` and `nsw`, and the
leaves `RCLeavesMS75`; `hES` is `Ms72Final.eichlerShimuraReduction_of_intertwining hHF hTI hFNS`
and the slot address data `Ms7E6.w6hAddrData_ofCore6R` at `hP`, `hε`, as in edition MS7.4. -/
theorem restrictedConverseGenuine_of_leavesMS75 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTI : TateRepIntertwining) (hFNS : Ms7HK.FrobNonScalarPrime)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookProps)
    (K : CoreInputsMS75 D₀ (kSelectionG C₀ T) serre Lv.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.P.bcdt (hM3 Lv) B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6
        (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (hε : UnitFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (pins : SetupPins74 Lv (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K))
      C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS75 Lv hWN hW hR
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins serre
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51 B
      (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K)
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6
            (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS75gen Lv hBFH hWN hW hR
    (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins hTa serre
    (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
    (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
    (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51 B
    (eichlerShimuraReduction_of_intertwining hHF hTI hFNS) _ L

end ZInQ.Contrib.OneProof.Ms75Final
