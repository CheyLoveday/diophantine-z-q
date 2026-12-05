import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN6E
import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.SigmaBN

/-!
# Theorem 5.3, edition MS7.7, second part, edition D, at the witnessed binders

* **`restrictedConverseGenuine_of_leavesMS78N6QE`** (PROVED): edition C's
  `restrictedConverseGenuine_of_leavesMS78N6Q` with the core inputs `Kq : MQ.CoreInputsMS77GQNNB`
  (the fields `ccl` and `pins`; no `EM`, the empty-support models are PROVED) and the core
  `EMN.coreMS77NNB iw Kq.toMS77GN`; every other binder and the conclusion verbatim, read at that core.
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
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNB coreMS77NNB)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNB torsionExclusion_subset_avoidSet)

/-- **Theorem 5.3, edition MS7.7, second part, edition D, at the witnessed binders** (PROVED):
`restrictedConverseGenuine_of_leavesMS78N6E` with the torsion exclusion `T := MQ.torsionExclusion`
and its inclusion in the avoidance set (lane (d)'s witnesses) and the core inputs
`K := Kq.toMS77GN` without the orientation (`MQ.coreSigmaBNB`) and without the empty-support
models (PROVED, `EMN.coreEMNB`). -/
theorem restrictedConverseGenuine_of_leavesMS78N6QE (Lv : GenusLeaves77NB)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : Ms7Mx.G3a.CalibrationBookPropsU4L)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (Kq : CoreInputsMS77GQNNB D₀ (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.oddModular (hM3NB Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NB
        (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion ℓ h).withHstar h))
    (hP : PrimRegularFinalNBNC Lv.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) Θ)
    (hε : UnitFinalNBNC Lv.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) Θ)
    (pins : SetupPins74NBNC Lv.toGenusLeaves
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion Θ)
    (L : RCLeavesMS78N6 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NB
            (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) Ms7Mx.MQ.torsionExclusion Θ hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv))
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6E (T := Ms7Mx.MQ.torsionExclusion)
    (K := Kq.toMS77GN)
    (hTa := torsionExclusion_subset_avoidSet) Lv hWN hW hR hA (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv) D₀ serre q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT Θ hP hε pins L

end ZInQ.Contrib.OneProof.Ms78Final
