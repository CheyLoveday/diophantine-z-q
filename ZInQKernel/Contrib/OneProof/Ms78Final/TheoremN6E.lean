import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN6
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepPNNB

/-!
# Theorem 5.3, edition MS7.7, second part, edition D

* **`restrictedConverseGenuine_of_leavesMS78N6E`** (PROVED): edition C's theorem
  (`restrictedConverseGenuine_of_leavesMS78N6`) at the core `EMN.coreMS77NNB`, whose empty-support
  models are PROVED (lane (c)'s route C): the core inputs `EMN.CoreInputsMS77GNNB` have no `EM`;
  every other binder and the conclusion verbatim, read at that core.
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

/-- **Theorem 5.3, edition MS7.7, second part, over the genus leaves with Shimura's rows at their
consumed instances, with Serre's theorem at the curves `E_ℓ` and the restored leaf at the canonical
package data** (PROVED): the assembly of edition MS7.5 on the leaves `RCLeavesMS78N6`
(`restrictedConverseGenuine_of_leavesMS78N6gen`), with the package condition PROVED, at the guarded core
`coreMS77NNB` (the empty-support models PROVED), the book inputs from the four of the first part with the Poitou–Tate tail row, and
the Eichler–Shimura reduction PROVED. -/
theorem restrictedConverseGenuine_of_leavesMS78N6E (Lv : GenusLeaves77NB)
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
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (K : CoreInputsMS77GNNB D₀ (kSelectionGNC C₀ T) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.oddModular (hM3NB Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NB
        (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinalNBNC Lv.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (hε : UnitFinalNBNC Lv.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (pins : SetupPins74NBNC Lv.toGenusLeaves
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N6 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NB
            (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  hA.elim fun 𝒜 h𝒜 =>
    restrictedConverseGenuine_of_leavesMS78N6gen Lv.toGenusLeaves
      (bfhNonvanishing_of_waldspurgerNB Lv.toGenusLeaves 𝒜 h𝒜.2 h𝒜.1) hWN hW hR
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins hTa serre
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT _
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        Ms7Mx.MQ.packageSlotPk_ofCoreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K
          (D := pinLstarGNC (thetaAtNBNC Lv.toGenusLeaves (EmptyChain.coordBase6NB
            (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG) hodd hS2N c
          (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
            Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved)) L

end ZInQ.Contrib.OneProof.Ms78Final
