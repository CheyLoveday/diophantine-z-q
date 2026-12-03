import ZInQKernel.Contrib.OneProof.Ms78Final.LeavesN6R
import ZInQKernel.Contrib.OneProof.Ms78Final.PartitionTransferNC
import ZInQKernel.Contrib.OneProof.Ms78Final.FinalN2
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Selection
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.All

/-!
# Theorem 5.3, edition MS7.7, second part, edition R, from the leaves

Generated from edition C's proof from the leaves (`Ms78Final.FinalN6`) over the leaves
`RCLeavesMS78N6R` (no field `eq35`): the (3.5) leaf of the assembly is the target `Eq35Target` itself,
PROVED at the final datum from the field `eq35I` and counted inputs (`RCLeavesMS78N6RCore.eq35At`, by the
partition transfer); every other declaration verbatim.

* **`restrictedConverseGenuine_of_leavesMS78N6Rgen`** (PROVED).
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
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.ThetaBound (withTheta neZero_newformLevelNB neZero_levelNB isElliptic_EcurveZ)
open ZInQ.Contrib.OneProof.GenuineSelmerW (hS2N_of_avoidSet_subsetNB)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNBNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E7
open ZInQ.Contrib.OneProof.Ms7E1 (Scalar32FamilyNC LowerBoundFamilyNC scalar32Family_of_threeNC
  lowerBoundFamily_of_threeNBNC)
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNC UnitFinalNBNC w6hAddrData_ofCore6RNB)
open ZInQ.Contrib.OneProof.Ms7Final (hstar_withChoices_ne_zero)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final
open ZInQ.Contrib.OneProof.Ms75Final
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

variable {Lv : GenusLeavesNB} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ}
  {hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt}
  {hW : PrintsAnalytic.WaldspurgerCor2} {hR : AppE.RamseyAlgebraicModel}
  {Θ : ThetaFamGNBNC Lv D₀ C₀ T}
  {pins : SetupPins74NBNC Lv D₀ C₀ T Θ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators} {h23 : MilneADT_I_2_3_trivial}
  {hlcd : MilneLocalDimensionTwo} {rloc : MilneLocalFiniteness} {rglob : MilneGlobalFiniteness}
  {p51 : Ms7E20.MilneADT_I_5_1_tc} {B : CalibrationBookProps}
  {hES : EichlerShimuraReduction}
  {hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae} {hPT : Ms7Mx.E6.PoitouTateH2Tail}
  {hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K)}
  {addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ)}

/-- **Mordell–Weil over number fields** (PROVED from `hWeil`,
`Ms7MW.mordellWeilNumberFieldPrint_of_weil`). -/
theorem RCLeavesMS78N6RCore.hMW
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil L.hWeil

/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, PROVED from the genus leaves (`Ms7Mx.Small.hmb3_of_genusLeavesNB`,
`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS78N6RCore.S
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    Scalar32FamilyNC C₀ :=
  scalar32Family_of_threeNC (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeavesNB Lv)) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS78N6RCore.h9
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    LowerBoundFamilyNC C₀ :=
  lowerBoundFamily_of_threeNBNC Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS78N6RCore.X
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2LeavesNBNC Lv.P (hM3NB Lv) hadm (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms74Final.RCLeavesMS74Core.auxEvenP`). -/
def RCLeavesMS78N6RCore.auxEvenP
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (r : ℕ → ℤ → ℤ) : Ms7Mx.WaldNV.W2fInputsGWNBNC (thetaPt (base3GNBNC Lv D₀ C₀ T) r) C₀ T where
  prints := Lv.P
  modular := hM3NB Lv
  waldNV := hWN
  waldCor := hW
  ramsey := hR
  scalar32 := L.S
  joint := (L.mglR.toE hD).toMGL.carayol
  miyake := L.miyake
  oldspacePS := Ms7Mx.R1.casselmanOldspacePS_proved
  partition := fun _ hadm h _ => partitionPtNBNC r hadm.1 h

/-- **The constants and the estimates (F.3), (3.5) on the intrinsic filter at the fixed support,
at a guarded index** (definition; as `Ms74Final.RCLeavesMS74Core.oddPreE7`, with (3.5) the field
`eq35I`). -/
def RCLeavesMS78N6RCore.oddPreE7
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    OddPreLeavesE7 ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC (Θ ℓ h hadm hSel hG) hadm.1) :=
  oddPreLeavesE7_of_targets
    (Ms7Mx.WaldNV.f3_intrinsic_atE7AtNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hWN hW hR
      (L.S ℓ hadm) (L.mglR.toE hD).toMGL.carayol
      L.miyake Ms7Mx.R1.casselmanOldspacePS_proved
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curveNB
        (TwistDictionary.hoffsteinLuoCurve_of_printNB L.hlPrint (hM3NB Lv)
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)))
    (L.eq35I ℓ hadm hSel h hG)

/-- **(3.5) at the final datum** (PROVED): from the field `eq35I` ((3.5) on the intrinsic odd filter
at the fixed support) and counted inputs, by the partition transfer
(`PartitionTransfer.eq35Target_transferNC`); the source family from
`Ms7Mx.WaldNV.exists_family_with_originAtNBNC`, its rules from the scoped realizations. -/
theorem RCLeavesMS78N6RCore.eq35At
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    Eq35Target ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  (Ms7Mx.WaldNV.exists_family_with_originAtNBNC (hSANC (Θ ℓ h hadm hSel hG) hadm.1)
      (pinLstarG_LstarNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ hadm.1 h).symm hadm hWN hW hR
      Lv.P.oddModular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
      (ZInQ.Manuscript.RC.EvenAuxFaithful.hcond_of_supportNB (hSANC (Θ ℓ h hadm hSel hG) hadm.1) hadm
        (hM3NB Lv))
      (ZInQ.Manuscript.RC.EvenAuxFaithful.evenLowerBound_of_scalar32NBNC hadm Lv.P
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (L.S ℓ hadm))).elim
    fun Q hO => PartitionTransfer.eq35Target_transferNC (hSANC (Θ ℓ h hadm hSel hG) hadm.1) _
      Finset.subset_union_left
      (partitionPtNBNC (Lv := Lv) (D₀ := D₀) (C₀ := C₀) (T := T) (Θ ℓ h hadm hSel hG).rep hadm.1 h)
      (pinLstarG_LstarNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ hadm.1 h).symm Q
      (ZInQ.Manuscript.RC.EvenAuxFaithful.sourceRules_of_scopedNC (hSANC (Θ ℓ h hadm hSel hG) hadm.1) Q _
        (ZInQ.Manuscript.RC.Ms2AppFLocal.scopedRealizations_of_jointNC (hSANC (Θ ℓ h hadm hSel hG) hadm.1)
          Q hO (L.mglR.toE hD).toMGL.carayol L.miyake Ms7Mx.R1.casselmanOldspacePS_proved))
      (fun _ hp => hp) (L.eq35I ℓ hadm hSel h hG)

/-- **The pre leaves at a guarded index, at the reduction** (PROVED; as
`Ms74Final.RCLeavesMS74Core.preAt`, the (3.5) leaf the target at the final datum,
`RCLeavesMS78N6RCore.eq35At`). -/
theorem RCLeavesMS78N6RCore.preAt
    (L : RCLeavesMS78N6RCore Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    PreLeavesTNC (fun _ W => Eq35Target W)
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h) :=
  { stage_support := stageSupport_canonDataKNB
      (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSpecMGNBNC Lv.P C₀ T) ℓ h
    aux_factor := Ms7Mx.WaldNV.w2f_aux_factorGWNBNC (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    even_upper := Ms7Mx.WaldNV.w2f_even_upperGWNBNC (L.auxEvenP (Θ ℓ h hadm hSel hG).rep) ℓ hadm hSel h hG
    odd_staged := ⟨odd2_oddPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
      Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩
    eq35 := L.eq35At hadm hSel hG }

/-- **The post leaves at a guarded index, at the reduction** (PROVED; the proof of
`Ms74Final.RCLeavesMS74.postAt`, with the narrowed post leaves read through
`Ms7Mx.CalN.PostLeavesMS75MFNBNC.toPostLeavesTCEAt`, Milne I.3.8 from its form over `K_v`
(`Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv`) and the local completion print PROVED
(`Ms7E20.hLC_proof`)). -/
theorem RCLeavesMS78N6R.postAt
    (L : RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionGNC C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c)))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) (δ : ℤ)
    (hδ : IsLeast (AppGEndpoints.DepthSet
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).stages
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar h).aθ
        θ Dd))
      (oddI_canonPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
        Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG))) δ)
    (hU : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit) :
    EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) ∧
      IntrinsicFinalLeaves
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (oddI_canonPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
          Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)) := by
  have hM := hM3NB Lv
  have hBp : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ (Θ ℓ h hadm hSel hG).s.B :=
    hB74NBNC (Θ ℓ h hadm hSel hG) (pins.hB ℓ h hadm hSel hG)
  have c : CompanionLeaf
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ) :=
    companionLeaf_canonDataKNBNC
      (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSpecMGNBNC Lv.P C₀ T)
      (Nonvanishing.FromRC8.hoffsteinLuo_of_curveNB
        (TwistDictionary.hoffsteinLuoCurve_of_printNB L.hlPrint hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
      (Nonvanishing.FromRC8.bfhTwistSign_of_curveNB
        (TwistDictionary.twistedRootNumberCurve_of_printNB
          PrintsAnalytic.twistedFunctionalEquation_proved hM
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
        (GlueSweep.Ana.levelSupport_of_modularNewformNB hM))
      Lv.P.oddModular
      (fun _ hA => PrintsAnalytic.exists_rootNumberNB hM
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA)
      hadm (rootNumberNode_proofNB Lv.P ℓ hadm hSel) hG
      ⟨odd2_oddPNBNC Lv.P hM Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity
        (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)⟩ δ
  have hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S :=
    hS2N_of_avoidSet_subsetNB Lv.P.oddModular hadm
      (avoidSet_subset_supportOfK (kSelectionGNC C₀ T) ℓ h)
  obtain ⟨hA, hkS, -⟩ := Ms7Mx.WaldNV.exists_selection_kSelectionGAtNBNC (C₀ := C₀) (T := T) (h := h) hadm
    (rootNumberNode_proofNB Lv.P ℓ hadm hSel) hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hBFH hWN hW hR
    (L.h9 ℓ hadm)
    (fun p hp => avoidSet_prime p (hTa ℓ h hp))
  have hC : (C₀ ℓ hadm.1).Lstar =
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).Lstar :=
    dataMG_LstarNC _ C₀ T hadm.1 h δ
  obtain ⟨⟨pP⟩, ⟨oR⟩⟩ := L.post ℓ hadm hSel h hG δ hδ hU hS2N c hA hkS
    (finalSupport_subset_supportOfKGNC (hTa ℓ h) _ hkS)
  let p := pP.toMF (hPk ℓ h δ hadm _ hSel hG hU hS2N c)
  let o := oR.toE7 (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
    (fal := Lv.faltingsRigidity)
  have hmods := oddModels_intrinsicE7NBNC (shim := Lv.shimuraEmbeddings)
    (car := Lv.carayolEulerFactors) (fal := Lv.faltingsRigidity) (kSpecMGNBNC Lv.P C₀ T)
    (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp hU hadm.1 c
    (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35 hδ
    (selOdd3PNBNC Lv.P (Θ ℓ h hadm hSel hG) (pins.hI ℓ h hadm hSel hG) hadm hG)
    (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).refsOdd (o.toBP (L.mglR.toE hD).toMGL hθ₀ hU₀).hdata
  refine ⟨p.toPostLeavesTCEAt (kSpecMGNBNC Lv.P C₀ T)
    (hstar_withChoices_ne_zero (D := pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
      (kSel := kSelectionGNC C₀ T) δ hG) hmods hWN hW hR Lv.P.oddModular hC hθ₀ hU₀
    (Ms7E24.milneADT_I_3_8_GoodReduction_of_Kv L.p38) (L.milne65 _)
    (Ms7E12.hCe_of_print Ms7E20.hLC_proof _)
    (Ms7E12.hCS_of_print Ms7E20.hLC_proof _)
    (Ms7HK.frobeniusTateTracePrint_of_eichlerShimura hES) L.hIn
    ZInQ.Contrib.CloudB3RC53.WeilIsogeny.hasseBoundProved_proof, ?_⟩
  exact
    { vis := ⟨0, vis_intrinsic_atPNBNC (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
        (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) δ
        hadm.1⟩
      sqfree := fun _ _ hd => hd.1.2.1
      address := fun _ =>
        Ms7Mx.WaldNV.addressDensityLeafI_atAtNBNC (hadm := hadm) hWN hW hR Lv.P.oddModular
          ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved
          (GlueSweep.Ana.levelSupport_of_modularNewformNB hM)
          (canonCoordInputsKNBNC (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
            (kSpecMGNBNC Lv.P C₀ T) hadm.1 c hU
            (oddStagedWithChoicesNC δ (odd2_oddPNBNC Lv.P hM Lv.shimuraEmbeddings
              Lv.carayolEulerFactors Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel
              (L.X hadm hSel hG)))
            (odd2_odd_BPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
              Lv.faltingsRigidity
          (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG) hBp))
          (C₀ ℓ hadm.1) hC c hU hmods
          (fun hk G => ⟨w7c_modelsNBNC (kSpecMGNBNC Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKGNC (hTa ℓ h) _ hkS)
              (ms4_postEvenNBNC (kSpecMGNBNC Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _ (Classical.choice hA)
                hkS (finalSupport_subset_supportOfKGNC (hTa ℓ h) _ hkS)) hk G,
            w7c_kSplitSeedNBNC (kSpecMGNBNC Lv.P C₀ T) (L.mglR.toE hD).toMGL hadm.1 hU c _ _
              (Classical.choice hA) hkS (finalSupport_subset_supportOfKGNC (hTa ℓ h) _ hkS)
              (ms4_postHalfNBNC (kSpecMGNBNC Lv.P C₀ T) hθ₀ hU₀ hadm.1 hU c _ _) hk G⟩) }

/-- **The leaves of the assembly from `RCLeavesMS78N6R`** (definition; as
`Ms74Final.RCLeavesMS74.toRCLeavesBrO`, at the (3.5) leaf `Eq35Target` itself). -/
def RCLeavesMS78N6R.toRCLeavesBrO
    (L : RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionGNC C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c))) :
    RCLeavesBrONBNC (fun _ W => Eq35Target W) (fun _ W => EmptyChain.PostLeavesTCE Ms7E3.ClrConstructionE3 W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := Lv.shimuraEmbeddings
  carayolEulerFactors := Lv.carayolEulerFactors
  faltingsRigidity := Lv.faltingsRigidity
  data := dataMGNC (thetaDataNBNC Lv D₀ C₀ T Θ) C₀ T
  pre ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNBNC Θ hadm hSel hG]
    exact L.preAt hadm hSel hG
  oddI ℓ hadm hSel h hG := oddI_canonPNBNC Lv.P (hM3NB Lv) Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_sub ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNBNC Θ hadm hSel hG]
    exact oddI_canon_subPNBNC (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
  odd_F5 ℓ hadm hSel h hG := by
    rw [dataMG_thetaData_atNBNC Θ hadm hSel hG]
    exact ⟨_, f5_intrinsic_atE7NBNC (shim := Lv.shimuraEmbeddings) (car := Lv.carayolEulerFactors)
      (fal := Lv.faltingsRigidity) (Θ ℓ h hadm hSel hG) hadm hSel (L.X hadm hSel hG)
      ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).δo) hadm.1
      (L.oddPreE7 hadm hSel hG).h33 (L.oddPreE7 hadm hSel hG).h35⟩
  post ℓ hadm hSel h hG δ hδ hU := by
    rw [dataMG_thetaData_atNBNC Θ hadm hSel hG] at hδ hU ⊢
    exact L.postAt hBFH hTa hPk hadm hSel hG δ hδ hU

/-- **Theorem 5.3, edition MS7.5, at given slot address data, with Waldspurger's input at the
instances read and Milne's identity at the finiteness of Ш** (PROVED): the pad-free assembly
`EmptyChain.restrictedConverseGenuine_of_leavesBrOENBNC` at `RCLeavesMS78N6R.toRCLeavesBrO`, with the
(3.5) leaf `Eq35Target` itself (`toTarget := id`) and the clearing callback
`Ms7E3.constructionClearingCallback`. -/
theorem restrictedConverseGenuine_of_leavesMS78N6Rgen (Lv : GenusLeavesNB)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC)
    (T : ℕ → ℤ → Finset ℕ) (Θ : ThetaFamGNBNC Lv D₀ C₀ T) (pins : SetupPins74NBNC Lv D₀ C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness) (p51 : Ms7E20.MilneADT_I_5_1_tc)
    (B : CalibrationBookProps) (hES : EichlerShimuraReduction)
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) (hPT : Ms7Mx.E6.PoitouTateH2Tail)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (addrF : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      EmptyChain.W6hAddrDataENB
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ))
    (hPk : ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
      (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
      (hodd : ¬ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ).OddEmptyUnit)
      (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
        p ∈ ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ).toRCData.S)
      (c : CompanionLeaf ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
        δ)),
      letI := pkg2_elliptic hadm.1
      letI := pkg2_full (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
        (kSelectionGNC C₀ T) ℓ h δ) (postSupport3_six hadm.1)
      Ms7Mx.MQ.PackageSlotPk (EmptyChain.w6hPkgENB (companionFactSeven_of_companionLeaf c hodd) hS2N
        serre Lv.cmJ hadm (frobTrace3 hES ℓ) milne iwasawa
        (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀) (kSelectionGNC C₀ T) ℓ h δ)
        (addrF ℓ h δ hadm hcf hSel hG hodd hS2N c)))
    (L : RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
      hES hD hPT hDT addrF) :
    RestrictedConverseGenuine :=
  EmptyChain.restrictedConverseGenuine_of_leavesBrOENBNC Lv.P (L.toRCLeavesBrO hBFH hTa hPk)
    (fun _ _ h => h) Ms7E3.constructionClearingCallback (fun _ _ h => h)

end ZInQ.Contrib.OneProof.Ms78Final
