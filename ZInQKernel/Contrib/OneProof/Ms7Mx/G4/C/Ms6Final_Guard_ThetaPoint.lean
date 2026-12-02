import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.Guard.ThetaPoint`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG4 GenusConventions genusDataG4
  genusOddInstance_of_leavesG4)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusion)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup oddStagedWithChoices canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5_bound f5Const vis_lam f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedOddPackage SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_of sievedOddPackage_of_coords RefsOdd selOdd_genusDataG4 oddFilterCoeff_of_rows')
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
section Odd

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
variable (P hM shim car fal) in
/-- **The odd staged instance at one setup** (definition; as `Ms5Final.odd2_oddPG4`). -/
def odd2_oddPG4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) :
    OddStagedInstance ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h) :=
  odd2_instance X (odd2_hsignG4 P s shim car fal hadm hSel rfl (S0_subset_avoidSet ℓ h))

variable (P hM shim car fal) in
/-- **The prime exclusion of the instance is that of the setup** (PROVED). -/
theorem odd2_odd_BPG4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) :
    supportOfK (kSelectionG C₀ T) ℓ h ⊆ (odd2_oddPG4 P hM shim car fal s hadm hSel X).B :=
  hB

variable (P hM shim car fal) in
/-- **The intrinsic odd filter at one setup** (definition; tex 2016–2029, 9471–9489). -/
def oddI_canonPG4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) : ℕ → ℤ → Prop :=
  fun θ d => Stages.positivePrepared (avoidSet ℓ h) d ∧
    Stages.stageTest (odd2_oddPG4 P hM shim car fal s hadm hSel X).q θ d

/-- **The stage support lies in the intrinsic filter** (PROVED). -/
theorem oddI_canon_subPG4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) :
    ∀ θ d, ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).admissible θ d →
      oddI_canonPG4 P hM shim car fal s hadm hSel X θ d := by
  intro θ d hd
  rw [(odd2_oddPG4 P hM shim car fal s hadm hSel X).hstages.admissible_eq] at hd
  exact ⟨hd.1.1, hd.2⟩

/-- **(O.8) on the intrinsic filter at one setup, at every `δ`** (PROVED). -/
theorem vis_intrinsic_atPG4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (δ : ℤ) (hℓ : 0 < ℓ) :
    ∀ θ Dd, oddI_canonPG4 P hM shim car fal s hadm hSel X θ Dd →
      vZ (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) <
        ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧
        (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).jgen Dd : WithTop ℤ) ≤
          vZ (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) +
            ((0 : ℤ) : WithTop ℤ) :=
  vis_bound _ (MsFinalGlue.setupWithChoices
      (W := dataMG (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetup s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    (OddStagedLeaf.bfhTwistSign_of_fieldsG4 P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h) _ (fun _ _ hn => hn.1)

/-- **(O.7) at the extra indices at one setup** (PROVED from `selOdd` and `refsOdd`). -/
theorem extraRows_oddFilterCoeffPG4 (hK : KSpec (kSelectionG C₀ T))
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (θ : ℕ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
      (extraRows_hSunitP s hadm X) selOdd) :
    OddFilterCoeff (canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X))
        (odd2_odd_BPG4 P hM shim car fal s hadm hSel X hB)).labelData
      (oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X)).T θ :=
  @oddFilterCoeff_of_rows' ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd refsOdd _ _ _ θ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ hd => hd) (fun _ => Iff.rfl)

/-- **The odd App F leaves at one setup** (definition, data; the fields of
`Ms5Final.Ms3OddAppFLeavesBPG4` over the guarded data). -/
structure Ms3OddAppFLeavesBPG4 (hK : KSpec (kSelectionG C₀ T))
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd
  /-- the constituent inputs of the sieved lift, eventually on the ultrafilter for every cutoff -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
      Filter ℕ),
    Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X))
        (odd2_odd_BPG4 P hM shim car fal s hadm hSel X hB)).labelData Wc θ
      (odd2_stage X θ))

end Odd

section Pins

variable {Lv : GenusLeavesG4} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **`Cond3G` at an admissible `ℓ` and a genus partner `h` from one setup** (PROVED). -/
theorem cond3_of_setupPG4 (P : Prints)
    (s : ThetaSetup ((dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) : Cond3G D₀ C₀ T ℓ h :=
  ⟨hℓ, ⟨stageSupport_canonDataK (pinLstarG (pre2BaseG D₀ C₀ T) C₀)
      (kSpecMG P C₀ T) ℓ h, hG,
    ⟨s.I.hk0, s.I.hksq, s.I.hk4, s.I.hk2N, s.I.hkcop⟩⟩⟩

/-- **The rational scale of a pinned setup** (PROVED, `hr_genusDataG4`). -/
theorem hr3PG4 (P : Prints) (s : ThetaSetup ((dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3G D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∃ c : ℚ, (c : ℂ) = s.I.κ :=
  hr_of_heq (base3_pre_eqGG4 Lv D₀ C₀ T (cond3_of_setupPG4 P s hℓ hG))
    (hI (cond3_of_setupPG4 P s hℓ hG))
    (hr_genusDataG4 Lv hℓ _ (cond3_of_setupPG4 P s hℓ hG).2 (C₀ ℓ hℓ))

/-- **The row-total selection of a pinned setup** (PROVED, `sel_genusDataG4`). -/
theorem sel3PG4 (P : Prints) (s : ThetaSetup ((dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3G D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ D, ((dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h).prepared D →
      (s.I.selG D).isSome :=
  sel_of_heq (base3_pre_eqGG4 Lv D₀ C₀ T (cond3_of_setupPG4 P s hℓ hG))
    (hI (cond3_of_setupPG4 P s hℓ hG))
    (sel_genusDataG4 Lv hℓ _ (cond3_of_setupPG4 P s hℓ hG).2 (C₀ ℓ hℓ))

/-- **The genus selection of a pinned setup has a value on the intrinsic odd filter**
(PROVED). -/
theorem selOdd3PG4 (P : Prints)
    (s : ThetaSetup ((dataMG (base3GG4 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3G D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesG4 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome := by
  intro i n hn _
  refine selG_of_heq (base3_pre_eqGG4 Lv D₀ C₀ T (cond3_of_setupPG4 P s hℓ hG))
    (hI (cond3_of_setupPG4 P s hℓ hG)) (Stages.positivePrepared (avoidSet ℓ h))
    (selOdd_genusDataG4 Lv hℓ _ (cond3_of_setupPG4 P s hℓ hG).2 (C₀ ℓ hℓ) ?_ ?_) _ hn
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (AddressLeaf.mem_S0_of_dvd_six hp (dvd_trans h1 (by norm_num))))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h1,
        (Ms2OddSide.newformLevel_eq_level (ℓ := ℓ) ▸ (neZero_level P hℓ).out)⟩)
  · intro p hp hd
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd |>.trans (by rfl), by
        intro h0
        have : (h : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
        exact absurd hG.1 (by omega)⟩))

end Pins

end ZInQ.Contrib.OneProof.Ms6Final
