import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6ERE
import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN6RF

/-!
# Theorem 5.3, edition MS7.7, second part, edition F: `cmField` and `mglR` filled inside

* **`restrictedConverseGenuine_of_leavesMS78N6QEREF`** (PROVED): edition E's
  `restrictedConverseGenuine_of_leavesMS78N6QERE` with the genus-leaf field `cmField` (`CMBranch.cmField_proved`) and
  the leaf field `mglR` (`EisensteinWt2.eisensteinBasisWt2_proved`) PROVED inside: its binders `Lv` and `L` are the
  genus leaves `GenusLeaves77NBF` and the leaves `RCLeavesMS78N6RF`, and every other binder is edition E's at the
  filled genus leaves `Lv.toNB`. The statement is generated from edition E's (`Ms78Final.FitN6ERE`).
* **`restrictedConverseGenuine_of_leavesMS78N6QERE_of_N6QEREF`** (PROVED): edition E's headline, at its own binders,
  from edition F's (the forgetful maps `GenusLeaves77NB.toF`, `RCLeavesMS78N6R.toRF`).
-/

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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNC UnitFinalNBNC w6hAddrData_ofCore6RNB)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB GenusLeaves77NBF CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNB coreMS77NNB)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNB torsionExclusion_subset_avoidSet)


-- Appendix E states `hSerre` with this instance; `hSerre` below is that statement verbatim.
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- **Theorem 5.3, edition MS7.7, second part, edition F** (PROVED): edition E's headline over genus
leaves without `cmField` and leaves without `mglR`, both filled inside (`GenusLeaves77NBF.toNB`, `RCLeavesMS78N6RF.toR`). -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREF (Lv : GenusLeaves77NBF)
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
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (Kq : CoreInputsMS77GQNNB (ThetaE.baseE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE) (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion) (serreSL2At_of_hSerreE hSerre) Lv.toNB.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toNB.toGenusLeaves.P.oddModular (hM3NB Lv.toNB.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (hP : PrimRegularFinalNBNC Lv.toNB.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) (ThetaE.thetaE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)))
    (hε : UnitFinalNBNC Lv.toNB.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) (ThetaE.thetaE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)))
    (L : RCLeavesMS78N6RF Lv.toNB.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)) (ThetaE.pinsE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde))
      (serreSL2At_of_hSerreE hSerre) (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)
          (D := pinLstarGNC (thetaAtNBNC Lv.toNB.toGenusLeaves (EmptyChain.coordBase6NB
            (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)) hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNB))
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QERE Lv.toNB hWN hW hR hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT Kq hP hε L.toR

/-- **Edition E's headline from edition F's** (PROVED), at the genus leaves `Lv.toF` and the leaves `L.toRF`. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QERE_of_N6QEREF :
    type_of% @restrictedConverseGenuine_of_leavesMS78N6QERE :=
  fun Lv hWN hW hR hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq hP hε L =>
    restrictedConverseGenuine_of_leavesMS78N6QEREF Lv.toF hWN hW hR hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc
      rglob p51 B hPT hD hDT Kq hP hε L.toRF

end ZInQ.Contrib.OneProof.Ms78Final
