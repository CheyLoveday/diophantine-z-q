import ZInQKernel.Contrib.OneProof.Ms78Final.FinalN6R
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RPA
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

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms78Final.FinalN6R` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNCS8 UnitFinalNBNCS8 w6hAddrData_ofCore6RNBS8)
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
      ZInQ.Contrib.OneProof.Ms7Mx.S8.W6hAddrDataS8
        ((dataMGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf c hodd) hS2N serre Lv.cmJ hadm (frobTrace3 hES ℓ)
        milne iwasawa (postSupport3 (pinLstarGNC (thetaAtNBNC Lv D₀ C₀ T Θ hadm hSel hG) C₀)
          (kSelectionGNC C₀ T) ℓ h δ)}
/-- **(3.2) at the curve's level `N₀ ℓ`** (PROVED): from (3.2) at `3ℓ` (`h3`) and the level
support, PROVED from the genus leaves (`Ms7Mx.Small.hmb3_of_genusLeavesNB`,
`levelSupport3_of_minimalBad3`). -/
theorem RCLeavesMS78N6RCoreS8PA.S
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    Scalar32FamilyNC C₀ :=
  scalar32Family_of_threeNC (levelSupport3_of_minimalBad3 (Ms7Mx.Small.hmb3_of_genusLeavesNB Lv)) L.h3

/-- **(E.9) at every admissible `ℓ`** (PROVED): from (3.2) at `3ℓ` alone. -/
theorem RCLeavesMS78N6RCoreS8PA.h9
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    LowerBoundFamilyNC C₀ :=
  lowerBoundFamily_of_threeNBNC Lv.P L.h3

/-- The theta-side leaves at a guarded setup, from the rows (definition). -/
abbrev RCLeavesMS78N6RCoreS8PA.X
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) : Odd2LeavesNBNC Lv.P (hM3NB Lv) hadm (Θ ℓ h hadm hSel hG) :=
  (L.rows ℓ hadm hSel h hG).toOdd2Leaves Lv.elkik

/-- The inputs of the auxiliary factor and the even upper estimate over the guarded base bound by
one representative (definition; as `Ms74Final.RCLeavesMS74Core.auxEvenP`). -/
def RCLeavesMS78N6RCoreS8PA.auxEvenP
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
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
def RCLeavesMS78N6RCoreS8PA.oddPreE7
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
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
theorem RCLeavesMS78N6RCoreS8PA.eq35At
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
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
`RCLeavesMS78N6RCoreS8PA.eq35At`). -/
theorem RCLeavesMS78N6RCoreS8PA.preAt
    (L : RCLeavesMS78N6RCoreS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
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

end ZInQ.Contrib.OneProof.Ms78Final
