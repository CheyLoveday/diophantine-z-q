import ZInQKernel.Contrib.OneProof.Ms75Final.WithE9
import ZInQKernel.Contrib.OneProof.Ms76Final.Theorem

/-!
# Theorem 5.3, edition MS7.6, variant with the genuine no-chain cores (separate variant)

The theorem of edition MS7.6 (`restrictedConverseGenuine_of_leavesMS76`) at the core inputs
`K.toCore` of `Ms75Final.CoreInputsMS75WithE9`: the producer's no-chain cores are the genuine
no-chain cores `Ms7Mx.E9.noChainProducer` (from `hsplit`, `pins` and the print `hS`, Milne ADT I
Lemma 3.3, p. 41). This variant is kept apart from the main theorem: its no-chain cores are built
over the companion field of the core coefficients, so their construction reads that field's
definitions. Every other binder is that of edition MS7.6.

* **`restrictedConverseGenuine_of_leavesMS76WithE9`** (PROVED).
-/


noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Final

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

open ZInQ.Contrib.OneProof.Ms75Final (CoreInputsMS75WithE9 coreMS75 RCLeavesMS75)

/-- **Theorem 5.3, edition MS7.6, with the genuine no-chain cores** (PROVED): the theorem
`restrictedConverseGenuine_of_leavesMS76` at the core inputs `K.toCore`. -/
theorem restrictedConverseGenuine_of_leavesMS76WithE9 (Lv : GenusLeaves)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2) (h5 : 𝒜.WaldspurgerThm5)
    (hπ : 𝒜.PiOfNewform)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTI : TateRepIntertwining) (hFNS : Ms7HK.FrobNonScalarPrime)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookPropsMS76)
    (K : CoreInputsMS75WithE9 D₀ (kSelectionG C₀ T) serre Lv.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.P.bcdt (hM3 Lv) B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6
        (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore) Θ)
    (hε : UnitFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore) Θ)
    (pins : SetupPins74 Lv (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore))
      C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS75 Lv hWN hW hR
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T Θ pins serre
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      (B.toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6
            (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS76 Lv hWN hW hR 𝒜 h5 hπ C₀ T D₀ serre q21 q23 q28 jw nsw hHF
    hTI hFNS rloc rglob p51 B K.toCore Θ hP hε pins hTa L

end ZInQ.Contrib.OneProof.Ms76Final
