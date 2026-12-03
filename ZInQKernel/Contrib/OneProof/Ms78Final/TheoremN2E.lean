import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN2
import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN2E
import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledRestV218

/-!
# Theorem 5.3, edition MS7.7, second part, with Waldspurger's input at the instances read,
Milne's identity at the finiteness of Ш, and (3.2) supplied by App E

The theorem `restrictedConverseGenuine_of_leavesMS78N2` with its leaf field `h3` ((3.2) at `3ℓ`)
supplied by the assembled App E theorem (version 2.18), through the remaining App E inputs
`Ms7E1.AppERestV218`. The file is add-only: no statement of the edition changes.

* **`restrictedConverseGenuine_of_leavesMS78N2E`** (PROVED).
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
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurger)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77 CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CoreInputsMS77G coreMS77)

/-- **Theorem 5.3, edition MS7.7, second part, with Waldspurger's input at the instances read,
Milne's identity at the finiteness of Ш, and (3.2) supplied by App E** (PROVED):
`restrictedConverseGenuine_of_leavesMS78N2` on the leaves `RCLeavesMS78N2E` (the leaves
`RCLeavesMS78N2` without `h3`) and the remaining App E inputs `AppERestV218`. App E's rows `hD`,
`ddtThm31ae` and `tateThm2` are this theorem's `Lv.cmDict`, `hD` and `Lv.tate1974Thm2`, so each is
asked once. Every other binder and the conclusion are those of
`restrictedConverseGenuine_of_leavesMS78N2`, verbatim. -/
theorem restrictedConverseGenuine_of_leavesMS78N2E (Lv : GenusLeaves77)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookPropsU4)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (K : CoreInputsMS77G D₀ (kSelectionG C₀ T) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv.toGenusLeaves (EmptyChain.coordBase6
        (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (hε : UnitFinal Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K) Θ)
    (pins : SetupPins74 Lv.toGenusLeaves
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N2E Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K)
          (D := pinLstarG (thetaAt Lv.toGenusLeaves (EmptyChain.coordBase6
            (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) K)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)))
    (R : ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.AppERestV218 C₀ Lv.cmDict hD
      Lv.tate1974Thm2) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N2 Lv hWN hW hR hA C₀ T D₀ serre q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT K Θ hP hε pins hTa
    (L.toN2 (ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.evenScalar32_three_of_appERestV218 R))

end ZInQ.Contrib.OneProof.Ms78Final
