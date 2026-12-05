import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN6ERG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FinalN6RGPA
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_MQ_RepPNNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.SwitchFinalS8

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN6ERG` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms78Final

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
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNCS8 UnitFinalNBNCS8 w6hAddrData_ofCore6RNBS8)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNBS8 coreMS77NNBS8)
/-- **Theorem 5.3, edition MS7.7, second part, over the genus leaves with Shimura's rows at their
consumed instances, with Serre's theorem at the curves `E_ℓ` and the restored leaf at the canonical
package data** (PROVED): the assembly of edition MS7.5 on the leaves `RCLeavesMS78N6RGS8PA`
(`restrictedConverseGenuine_of_leavesMS78N6RgenGS8PA`), with the package condition PROVED, at the guarded core
`coreMS77NNBS8` (the empty-support models PROVED), the book inputs from the four of the first part with the Poitou–Tate tail row, and
the Eichler–Shimura reduction PROVED. -/
theorem restrictedConverseGenuine_of_leavesMS78N6ERGS8PA (Lv : GenusLeaves77NB)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : Ms7Mx.G3a.CalibrationBookPropsU4L)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hML : Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign)
    (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (K : CoreInputsMS77GNNBS8 D₀ (kSelectionGNC C₀ T) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.oddModular (hM3NB Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NBS8
        (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T) C₀ T ℓ h).withHstar h))
    (swC : Ms7E6.SwitchFinalNBNCS8 Lv.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf) Θ)
    (hε : UnitFinalNBNCS8 Lv.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf) Θ)
    (pins : SetupPins74NBNC Lv.toGenusLeaves
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N6RGS8PA Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (Ms7E6.primRegularFinal_of_switchS8 swC ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)
          ((Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).cp, (Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).emb,
            (Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).κ))) :
    RestrictedConverseGenuine :=
  hA.elim fun 𝒜 h𝒜 =>
    restrictedConverseGenuine_of_leavesMS78N6RgenGS8PA Lv.toGenusLeaves
      (bfhNonvanishing_of_waldspurgerNB Lv.toGenusLeaves 𝒜 h𝒜.2 h𝒜.1) hWN hW hR
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T Θ pins hTa serre
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT _
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        Ms7Mx.MQ.packageSlotPk_ofCoreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) K hPT hML Lf)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (Ms7E6.primRegularFinal_of_switchS8 swC ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG) hodd hS2N c
          (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
            Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved)
          ((Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).cp, (Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).emb,
            (Ms7Mx.CCLIQ.cclAt K.ccl ℓ h hadm hcf).κ))
      (fun ℓ h δ hadm hcf hSel hG _ _ _ Co Ce F hF x =>
        have : (Ecurve ℓ).IsElliptic := pkg2_elliptic hadm.1
        (ZInQ.Contrib.OneProof.Ms7Mx.S8.slotSource_toSlot_iffS8 _ _ _).2
          (swC ℓ h δ hadm hcf hSel hG Co Ce F hF hF.1 _ x)) L

end ZInQ.Contrib.OneProof.Ms78Final
