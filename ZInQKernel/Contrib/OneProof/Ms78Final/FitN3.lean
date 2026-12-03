import ZInQKernel.Contrib.OneProof.Ms78Final.TheoremN3
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Fit

/-!
# Theorem 5.3, edition MS7.7, second part: the fits of G3a

* `GenusLeaves.toG3`, `GenusLeaves77.toG3` (PROVED): the printed Shimura rows 6 / 9 give the
  narrowed ones (`G3a.shimuraMatchingRational_of_embedded`, `G3a.shimuraThm1AtCurve_of_thm1`),
  every other field copied; `SetupPins74.toG3` (PROVED);
* `RCLeavesMS78N2Core.toN3`, `RCLeavesMS78N2.toN3` (definitions): the leaves of G2″ whose moving
  constants are at most that of the fixed Tate image give those of G3a (`eq35` through lane (d)'s
  `Eq35InputsMS77MF.toQ` and `MQ.Eq35InputsMS77MFQ.toCQ`, the odd App F leaves through their row
  references, every other field copied);
* **`restrictedConverseGenuine_of_leavesMS78N2_of_N3`** (PROVED): G2″'s theorem, its binders
  verbatim with the moving-constant condition `hcE`, from
  `restrictedConverseGenuine_of_leavesMS78N3` (the book inputs through
  `CalibrationBookPropsU4.toL`);
* **`restrictedConverseGenuine_of_leavesMS78N3Q`** (PROVED): the headline at lane (d)'s witnessed
  binders (`T`, `hTa`, `K := Kq.toMS77G`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevel neZero_level isElliptic_EcurveZ)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subset)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms7E1 (Scalar32Family LowerBoundFamily scalar32Family_of_three
  lowerBoundFamily_of_three)
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms7Final (hstar_withChoices_ne_zero)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.OneProof.Ms75Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}
  {hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins74 Lv D₀ C₀ T Θ} {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {rloc : MilneLocalFiniteness} {rglob : MilneGlobalFiniteness}
  {p51 : Ms7E20.MilneADT_I_5_1_tc} {B : CalibrationBookProps}
  {hES : EichlerShimuraReduction}
  {hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae} {hPT : Ms7Mx.E6.PoitouTateH2Tail}
  {hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K)}
  {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionG C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionG C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataE
        ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm.1 (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionG C₀ T) ℓ h δ)}

open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77 GenusLeaves77G3 CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CoreInputsMS77G coreMS77)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3)

/-! ## Builders -/

/-- **The genus leaves with the printed rows give the narrowed ones** (PROVED). -/
theorem _root_.ZInQ.Manuscript.RC.GenusData.GenusLeaves.toG3 (L : GenusLeaves) :
    GenusLeavesG3 where
  P := L.P
  shimuraEmbeddings := Ms7Mx.G3a.shimuraMatchingRational_of_embedded L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  shimuraRational := Ms7Mx.G3a.shimuraThm1AtCurve_of_thm1 L.shimuraRational
  faltingsIsogeny := L.faltingsIsogeny
  elkik := L.elkik
  cmField := L.cmField
  cmJ := L.cmJ

/-- **The genus leaves of edition MS7.7 with the printed rows give the narrowed ones** (PROVED). -/
theorem _root_.ZInQ.Contrib.OneProof.Ms77Final.GenusLeaves77.toG3 (L : GenusLeaves77) :
    GenusLeaves77G3 where
  P := L.P
  shimuraEmbeddings := Ms7Mx.G3a.shimuraMatchingRational_of_embedded L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  shimuraRational := Ms7Mx.G3a.shimuraThm1AtCurve_of_thm1 L.shimuraRational
  faltingsKor2 := L.faltingsKor2
  tate1974Thm2 := L.tate1974Thm2
  elkik := L.elkik
  cmField := L.cmField
  cmDict := L.cmDict

/-- **The setup pins over the narrowed leaves** (PROVED, field by field). -/
theorem _root_.ZInQ.Contrib.OneProof.Ms74Final.SetupPins74.toG3 {Lv : GenusLeaves}
    {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {Θ : ThetaFamG Lv D₀ C₀ T}
    (p : SetupPins74 Lv D₀ C₀ T Θ) : SetupPins74G3 Lv.toG3 D₀ C₀ T Θ :=
  ⟨p.hI, p.hB⟩

/-! ## The leaves of G2″ give those of G3a -/

/-- **The core leaves of G2″ give those of G3a, when their moving constants are at most that of
the fixed Tate image** (definition): `eq35` through lane (d)'s `Eq35InputsMS77MF.toQ` (the
moving inputs monotone in the constant) and `MQ.Eq35InputsMS77MFQ.toCQ`, every other field
copied. -/
def RCLeavesMS78N2Core.toN3
    (L : RCLeavesMS78N2Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hcE : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      (@Eq35InputsMS77MF.cE ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG)) ≤
        ZInQ.Contrib.OneProof.Ms2Calibration.cEE serre Lv.cmJ hadm.1) :
    RCLeavesMS78N3Core Lv.toG3 hWN hW hR D₀ C₀ T Θ pins.toG3 serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD hPT hDT addrF where
  hlPrint := L.hlPrint
  hWeil := L.hWeil
  mglR := L.mglR
  miyake := L.miyake
  h3 := L.h3
  p38 := L.p38
  milne65 := L.milne65
  hIn := L.hIn
  rows := L.rows
  eq35 ℓ hadm hSel h hG :=
    @Ms7Mx.MQ.Eq35InputsMS77MFQ.toCQ ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ _
      (@Eq35InputsMS77MF.toQ ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG) _
        (hcE ℓ hadm hSel h hG))
  eq35I := L.eq35I

/-- **The leaves of G2″ give those of G3a** (definition): the core through
`RCLeavesMS78N2Core.toN3`, the post leaves copied, the odd App F leaves through their row
references. -/
def RCLeavesMS78N2.toN3
    (L : RCLeavesMS78N2 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hcE : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      (@Eq35InputsMS77MF.cE ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG)) ≤
        ZInQ.Contrib.OneProof.Ms2Calibration.cEE serre Lv.cmJ hadm.1) :
    RCLeavesMS78N3 Lv.toG3 hWN hW hR D₀ C₀ T Θ pins.toG3 serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES hD hPT hDT addrF where
  toRCLeavesMS78N3Core := L.toRCLeavesMS78N2Core.toN3 hcE
  post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS :=
    ⟨(L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).1,
      (L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).2.map fun x => ⟨x.refsOdd⟩⟩

section FitG2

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

/-- **G2″'s theorem from G3a's** (PROVED): every G2″ leaf whose moving constants are at most
that of the fixed Tate image (`hcE`, lane (d)'s condition) gives a G3a leaf
(`GenusLeaves77.toG3`, `CalibrationBookPropsU4.toL`, `SetupPins74.toG3`,
`RCLeavesMS78N2.toN3`). The binders are those of `restrictedConverseGenuine_of_leavesMS78N2`,
verbatim, and `hcE`. -/
theorem restrictedConverseGenuine_of_leavesMS78N2_of_N3 (Lv : GenusLeaves77)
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
    (L : RCLeavesMS78N2 Lv.toGenusLeaves hWN hW hR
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
    (hcE : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      (@Eq35InputsMS77MF.cE ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ (L.eq35 ℓ hadm hSel h hG)) ≤
        ZInQ.Contrib.OneProof.Ms2Calibration.cEE serre Lv.toGenusLeaves.cmJ hadm.1) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N3 Lv.toG3 hWN hW hR hA C₀ T D₀ serre q21 q23 q28 jw nsw
    rloc rglob p51 B.toL hPT hD hDT K Θ hP hε pins.toG3 hTa (L.toN3 hcE)

end FitG2

/-! ## The headline at the witnessed binders -/

section HeadlineQ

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
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQ torsionExclusion_subset_avoidSet)

/-- **Theorem 5.3, edition MS7.7, second part, over the narrowed genus leaves, at the witnessed
binders** (PROVED): `restrictedConverseGenuine_of_leavesMS78N3` with the torsion exclusion
`T := MQ.torsionExclusion` and its inclusion in the avoidance set (lane (d)'s witnesses) and the
core inputs `K := Kq.toMS77G` without the orientation (`MQ.coreSigmaB`, PROVED count). -/
theorem restrictedConverseGenuine_of_leavesMS78N3Q (Lv : GenusLeaves77G3)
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
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N3 (T := Ms7Mx.MQ.torsionExclusion)
    (K := Kq.toMS77G)
    (hTa := torsionExclusion_subset_avoidSet) Lv hWN hW hR hA C₀ D₀ serre q21 q23 q28 jw nsw rloc
    rglob p51 B hPT hD hDT Θ hP hε pins L

end HeadlineQ

end ZInQ.Contrib.OneProof.Ms78Final
