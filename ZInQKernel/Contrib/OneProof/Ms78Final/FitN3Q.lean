import ZInQKernel.Contrib.OneProof.Ms78Final.FitN3

/-!
# Theorem 5.3, edition MS7.7, second part: N3Q ⇒ N3 ⇒ N2 at the witnessed instance

The statement of `restrictedConverseGenuine_of_leavesMS78N3Q` (the headline at lane (d)'s
witnessed binders) implies, at the instance `T := MQ.torsionExclusion`, `K := Kq.toMS77G`:

* **`restrictedConverseGenuine_of_leavesMS78N3_of_N3Q`** (PROVED): the statement of
  `restrictedConverseGenuine_of_leavesMS78N3`;
* **`restrictedConverseGenuine_of_leavesMS78N2_of_N3Q`** (PROVED): the statement of
  `restrictedConverseGenuine_of_leavesMS78N2`, with the moving-constant condition `hcE`.

The orientation `σB` of `CoreInputsMS77G` is data read by `coreMS77`, so the instance fixes
`K` to `Kq.toMS77G` (orientation `MQ.coreSigmaB`); `T` is fixed because the other binders are
stated at it. Conversely, `restrictedConverseGenuine_of_leavesMS78N3Q` is the instance of
`restrictedConverseGenuine_of_leavesMS78N3` (`FitN3`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

section N3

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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalG3 UnitFinalG3 w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74G3)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerG3)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77G3 CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CoreInputsMS77G coreMS77)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQ)

/-- **N3Q ⇒ N3 at the witnessed instance** (PROVED): `restrictedConverseGenuine_of_leavesMS78N3`'s
binders, verbatim, at `T := MQ.torsionExclusion` and `K := Kq.toMS77G`, from the statement of
`restrictedConverseGenuine_of_leavesMS78N3Q` (`hTa` is not needed). -/
theorem restrictedConverseGenuine_of_leavesMS78N3_of_N3Q
    (hQ : type_of% @restrictedConverseGenuine_of_leavesMS78N3Q)
    (Lv : GenusLeaves77G3)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ))
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : Ms7Mx.G3a.CalibrationBookPropsU4L)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (Kq : CoreInputsMS77GQ D₀ (kSelectionG C₀ Ms7Mx.MQ.torsionExclusion) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3G3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3GG3 Lv.toGenusLeaves (EmptyChain.coordBase6
        (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion) C₀ Ms7Mx.MQ.torsionExclusion ℓ h).withHstar h))
    (hP : PrimRegularFinalG3 Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (hε : UnitFinalG3 Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (pins : SetupPins74G3 Lv.toGenusLeaves
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, Ms7Mx.MQ.torsionExclusion ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N3 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)
          (D := pinLstarG (thetaAtG3 Lv.toGenusLeaves (EmptyChain.coordBase6
            (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)))
    : RestrictedConverseGenuine :=
  have _ := hTa
  hQ Lv hWN hW hR hA C₀ D₀ serre q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq Θ hP hε pins L

end N3

section N2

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
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQ)

/-- **N3Q ⇒ N2 at the witnessed instance** (PROVED): `restrictedConverseGenuine_of_leavesMS78N2`'s
binders, verbatim, at `T := MQ.torsionExclusion` and `K := Kq.toMS77G`, with the moving-constant
condition `hcE` of `restrictedConverseGenuine_of_leavesMS78N2_of_N3`, from the statement of
`restrictedConverseGenuine_of_leavesMS78N3Q` (through the builders of `FitN3`). -/
theorem restrictedConverseGenuine_of_leavesMS78N2_of_N3Q
    (hQ : type_of% @restrictedConverseGenuine_of_leavesMS78N3Q)
    (Lv : GenusLeaves77)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ))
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
    (Kq : CoreInputsMS77GQ D₀ (kSelectionG C₀ Ms7Mx.MQ.torsionExclusion) serre Lv.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toGenusLeaves.P.bcdt (hM3 Lv.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv.toGenusLeaves (EmptyChain.coordBase6
        (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion) C₀ Ms7Mx.MQ.torsionExclusion ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (hε : UnitFinal Lv.toGenusLeaves (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ)
    (pins : SetupPins74 Lv.toGenusLeaves
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, Ms7Mx.MQ.torsionExclusion ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS78N2 Lv.toGenusLeaves hWN hW hR
      (EmptyChain.coordBase6 (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)
          (D := pinLstarG (thetaAt Lv.toGenusLeaves (EmptyChain.coordBase6
            (coreMS77 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G)) C₀ Ms7Mx.MQ.torsionExclusion Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)))
    (hcE : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      (@Eq35InputsMS77MF.cE ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG)) ≤
        ZInQ.Contrib.OneProof.Ms2Calibration.cEE serre Lv.toGenusLeaves.cmJ hadm.1) :
    RestrictedConverseGenuine :=
  have _ := hTa
  hQ Lv.toG3 hWN hW hR hA C₀ D₀ serre q21 q23 q28 jw nsw rloc rglob p51 B.toL hPT hD hDT Kq Θ hP hε
    pins.toG3 (L.toN3 hcE)

end N2

end ZInQ.Contrib.OneProof.Ms78Final
