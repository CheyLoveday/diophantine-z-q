import ZInQKernel.Contrib.OneProof.Ms75Final.Final
import ZInQKernel.Contrib.OneProof.Ms77Final.Leaves
import ZInQKernel.Contrib.OneProof.Ms78Final.Eq35M
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3.Nos

/-!
# The inputs of edition MS7.7 over `RIPrintsM` at the consumer of the (3.5) inputs

The only consumer of the field `eq35` of `Ms75Final.RCLeavesMS75Core` is
`Ms75Final.RCLeavesMS75Core.preAt`, whose field `eq35` is the stagewise leaf
`Eq35InputsMS75.toLeaf L.hMW (L.eq35 ℓ hadm hSel h hG) : Eq35LeafS3V ℓ W`. The leaves
`Ms77Final.RCLeavesMS77Core` carry the same field `eq35`, and `Ms77Final.RCLeavesMS77.toMS75`
copies it. The examples below, at the parameters of that call site, check:

* the inputs `Eq35InputsMS77M` at the same `W`, `hN`, `hℓ`, at the printed inputs
  `RSV.riPrintsM_of_book` of the book statements `B` and the six printed rows (no Silverman
  VII.6.3), with the global dimension row of `B`, a Poitou–Tate tail `hPT` and the inertia row
  PROVED from the leaf `DivTowersUnramifiedGoodOdd` (`Ms7Mx.G3.nosInertiaTwoPower_of_divTowers`,
  with the level support PROVED from the genus leaves), give the value the consumer reads, and
  the pre leaves of `preAt` with that value in place of the old one;
* the inputs of edition MS7.5, at the leaves of editions MS7.5 and MS7.7, give inputs over
  `RIPrintsM` at those printed inputs (`Eq35InputsMS75.toMS77M`; the printed inputs are
  propositions, so the two proofs of `RSV.RIPrintsM` agree).

Kinds: examples (checks only).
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
  {hWN : PrintsAnalytic.WaldspurgerNonvanishing}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamG Lv D₀ C₀ T}
  {pins : SetupPins74 Lv D₀ C₀ T Θ} {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {rloc : MilneLocalFiniteness} {rglob : MilneGlobalFiniteness}
  {p51 : Ms7E20.MilneADT_I_5_1_tc} {B : CalibrationBookProps}
  {hES : EichlerShimuraReduction} {hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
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

/-- The inputs over `RIPrintsM` at the call site of `preAt`, at the printed inputs without
Silverman VII.6.3, give the value its field `eq35` reads, and the pre leaves at the guarded index
with that value. -/
example (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ' : ℕ) (hadm' : Adm ℓ'), letI := pre2_isElliptic hadm'
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ').baseChange K))
    (I : @Eq35InputsMS77M ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
        milne h23 hlcd rloc rglob)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1 B.milneGlobalDimensionTwo hPT
      (@Ms7Mx.G3.nosInertiaTwoPower_of_divTowers ℓ (pre2_isElliptic hadm)
        (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeaves Lv)) hadm (hDT ℓ hadm))) :
    PreLeavesT Eq35LeafS3V ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { L.preAt hadm hSel hG with
    eq35 := @Eq35InputsMS77M.toLeaf ℓ (pre2_isElliptic hadm) _ _ _ _ _ _ _ L.hMW I }

/-- The inputs of edition MS7.5 at the leaves of edition MS7.5 give inputs over `RIPrintsM` at
the printed inputs without Silverman VII.6.3, for every choice of the rows. -/
example (L : RCLeavesMS75Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob
      p51 B hES addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hNOS : @Ms7E6.NOSInertiaTwoPower ℓ (pre2_isElliptic hadm)) :
    @Eq35InputsMS77M ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
        milne h23 hlcd rloc rglob)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1 B.milneGlobalDimensionTwo hPT hNOS :=
  letI := pre2_isElliptic hadm
  (L.eq35 ℓ hadm hSel h hG).toMS77M B.milneGlobalDimensionTwo hPT hNOS

/-- The same at the leaves of edition MS7.7. -/
example (L : Ms77Final.RCLeavesMS77Core Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd
      rloc rglob p51 B hES hD addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hNOS : @Ms7E6.NOSInertiaTwoPower ℓ (pre2_isElliptic hadm)) :
    @Eq35InputsMS77M ℓ (pre2_isElliptic hadm)
      ((dataMG (thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (Ms7Mx.RSV.riPrintsM_of_book B (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
        milne h23 hlcd rloc rglob)
      (Ms3Eq35.level_ne_zero_of_prints Lv.P hadm) hadm.1 B.milneGlobalDimensionTwo hPT hNOS :=
  letI := pre2_isElliptic hadm
  (L.eq35 ℓ hadm hSel h hG).toMS77M B.milneGlobalDimensionTwo hPT hNOS

end ZInQ.Contrib.OneProof.Ms78Final
