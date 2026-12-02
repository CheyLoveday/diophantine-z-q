import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN4
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Fit

/-!
# Theorem 5.3, edition MS7.7, second part, edition A, at the witnessed binders

* **`restrictedConverseGenuine_of_leavesMS78N4Q`** (PROVED): `restrictedConverseGenuine_of_leavesMS78N4`
  at the torsion exclusion `T := MQ.torsionExclusion` (its inclusion in the avoidance set PROVED,
  `MQ.torsionExclusion_subset_avoidSet`) and the core inputs `K := Kq.toMS77G`
  (`MQ.CoreInputsMS77GQG4`, the core inputs without the orientation; the orientation is PROVED,
  `MQ.coreSigmaBG4`). Its binders are generated from `Ms78Final.TheoremN4`.

The fit of edition A to the headline of G3a (`restrictedConverseGenuine_of_leavesMS78N3Q`) is per
field: Serre's theorem is a weakening (`G3b.serreSL2At_of_serreThm3`: the printed theorem gives the
narrowed binder; `G3b.cEE'_of_serreThm3`, `G3b.tateImageEcurveS'_of_serreThm3`: the moving
constant and the Tate image agree by definition), and the restored leaf is a re-formulation at the
canonical package data (new ⇒ old: `MQ.PostLeavesMS75MFPG4.toMF` at the package condition;
satisfiability at the headline: `MQ.packageSlotPk_ofCoreMS77G4` at the guarded core, applied in
`restrictedConverseGenuine_of_leavesMS78N4`).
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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalG4 UnitFinalG4 w6hAddrData_ofCore6RG4)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74G4)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerG4)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77G4 CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CoreInputsMS77GG4 coreMS77G4)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQG4 torsionExclusion_subset_avoidSet)

/-- **Theorem 5.3, edition MS7.7, second part, edition A, at the witnessed binders** (PROVED):
`restrictedConverseGenuine_of_leavesMS78N4` with the torsion exclusion `T := MQ.torsionExclusion`
and its inclusion in the avoidance set (lane (d)'s witnesses) and the core inputs
`K := Kq.toMS77G` without the orientation (`MQ.coreSigmaBG4`). -/
theorem restrictedConverseGenuine_of_leavesMS78N4Q (Lv : GenusLeaves77G4)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ))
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
    (Kq : CoreInputsMS77GQG4 D₀ (kSelectionG C₀ Ms7Mx.MQ.torsionExclusion) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3G4 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG4 Lv.toGenusLeaves (EmptyChain.coordBase6G4
        (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion) C₀ Ms7Mx.MQ.torsionExclusion ℓ h).withHstar h))
    (hP : PrimRegularFinalG4 Lv.toGenusLeaves (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (hε : UnitFinalG4 Lv.toGenusLeaves (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (pins : SetupPins74G4 Lv.toGenusLeaves
      (EmptyChain.coordBase6G4 (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ)
    (L : RCLeavesMS78N4 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6G4 (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RG4 (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)
          (D := pinLstarG (thetaAtG4 Lv.toGenusLeaves (EmptyChain.coordBase6G4
            (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N4 (T := Ms7Mx.MQ.torsionExclusion)
    (K := Kq.toMS77G)
    (hTa := torsionExclusion_subset_avoidSet) Lv hWN hW hR hA C₀ D₀ serre q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT Θ hP hε pins L

end ZInQ.Contrib.OneProof.Ms78Final
