import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FitN6ERGPA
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

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREG` (generated): its declarations over the slot views, the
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
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNBS8 torsionExclusion_subset_avoidSet)
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic
theorem restrictedConverseGenuine_of_leavesMS78N6QEREGS8PA (Lv : GenusLeaves77NB)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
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
    (Kq : CoreInputsMS77GQNNBS8 (ThetaE.baseE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE) (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion) (serreSL2At_of_hSerreE hSerre) Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.oddModular (hM3NB Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (swC : Ms7E6.SwitchFinalNBNCS8 Lv.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) (ThetaE.thetaE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)))
    (hε : UnitFinalNBNCS8 Lv.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) (ThetaE.thetaE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)))
    (L : RCLeavesMS78N6RGS8PA Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)) (ThetaE.pinsE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde))
      (serreSL2At_of_hSerreE hSerre) (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf)
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)) hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv))
          rfl rfl hadm hcf (Ms7E6.primRegularFinal_of_switchS8 swC ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)
          ((Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).cp,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).emb,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).κ))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QERGS8PA Lv hWN hW hR hA (ThetaE.baseE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE) (serreSL2At_of_hSerreE hSerre) q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hML Lf hDT Kq (ThetaE.thetaE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)) swC hε (ThetaE.pinsE Lv.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT hML Lf) ℓ h).uTilde)) L

end ZInQ.Contrib.OneProof.Ms78Final
