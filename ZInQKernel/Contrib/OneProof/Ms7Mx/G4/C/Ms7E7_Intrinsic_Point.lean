import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Point`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E7

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup oddStagedWithChoices canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5Const vis_lam f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_of sievedOddPackage_of_coords RefsOdd)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
section Odd

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **(F.5) on the intrinsic filter at one setup, at every `δ`, from (F.3) and (3.5) with the
partitionability of the fixed support** (PROVED; the proof of `Ms6Final.f5_intrinsic_atP` with
`f5_boundP`). -/
theorem f5_intrinsic_atE7G4 (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (δ : ℤ) (hℓ : 0 < ℓ) {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hℓ)) A CE)
    (h35 : Eq35At (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hℓ)) A CR) :
    ∀ j (n : ℤ), oddI_canonPG4 P hM shim car fal s hadm hSel X j n →
      AppGEndpoints.QLe
        (min (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ j :
          ℚ) (AppGEndpoints.omega n -
            f5Const ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ) A CR CE))
        (vZ (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ j n)) :=
  have hRN : Nonvanishing.FromRC8.RootNumberExists := fun _ hA =>
    PrintsAnalytic.exists_rootNumber hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA
  f5_boundP _ (MsFinalGlue.setupWithChoices
      (W := dataMG (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetup s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    hRN (OddStagedLeaf.bfhTwistSign_of_fieldsG4 P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h)
    (lstarTarget_of hℓ hRN (lstarNormalized_of_instance
      (MsFinalGlue.genusOddInstanceWithChoices (W := dataMG (thetaPt D₀ s.rep) C₀ T ℓ h) (h := h)
        δ (rethetaInstance s.I s.rep))))
    (Pt := intrinsicCert ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h) (avoidSet ℓ h)
      (hSA s hℓ)) h33 h35 _
    (fun _ _ hn => hn.1)

/-- **The odd density models at one setup when `δ` is the minimum over the intrinsic filter, with
(F.3) and (3.5) of the fixed support** (PROVED; the proof of `Ms6Final.oddModels_intrinsicP`
with `f5_intrinsic_atE7G4`). -/
theorem oddModels_intrinsicE7G4 (hK : KSpec (kSelectionG C₀ T))
    (s : ThetaSetup ((dataMG D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hℓ)) A CE)
    (h35 : Eq35At (intrinsicDataE7 ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSA s hℓ)) A CR)
    (hmin : IsLeast (AppGEndpoints.DepthSet
      ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).stages
      ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).aθ θ Dd))
      (oddI_canonPG4 P hM shim car fal s hadm hSel X)) δ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
      (extraRows_hSunitP s hadm X) selOdd)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
        Filter ℕ),
      Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
        ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X))
          (odd2_odd_BPG4 P hM shim car fal s hadm hSel X hB)).labelData Wc θ
        (odd2_stage X θ))) :
    OddDensityModels
      ((canonDataK (pinLstarG (thetaPt D₀ s.rep) C₀) (kSelectionG C₀ T) ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstarG (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X))
        (odd2_odd_BPG4 P hM shim car fal s hadm hSel X hB)).labelData := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  let J := oddStagedWithChoices δ (odd2_oddPG4 P hM shim car fal s hadm hSel X)
  let Φ := odd2_faithful X
  have hMt : Tendsto ((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ
      (((dataMG (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact sieved_oddDensityModels _ J.T (fun θ => odd2_stage X θ) Φ.hm
    (w4o_m_pos Φ) (fun θ => Ms2OddSide.stage_m Φ θ) (fun _ _ => rfl) hMt _
    (f5_intrinsic_atE7G4 (shim := shim) (car := car) (fal := fal) s hadm hSel X δ hℓ h33 h35)
    hmin
    (fun θ n hn => ms3_hleg_of Φ J.T θ (fun _ => rfl) rfl rfl n hn)
    (fun θ => w4o_hgood_of Φ _ θ (w4o_unit_dvd_of Φ _ rfl) rfl)
    (fun θ => odd2_stage_ap X θ)
    (fun θ => w4o_hbad_of hM hadm Φ θ)
    (fun θ => w4o_supp_of Φ θ)
    (fun θ n _ hD => odd2_hζ X θ n hD)
    (fun Wc => (hdata Wc).mono fun θ ⟨Ci⟩ =>
      ⟨extraRows_oddFilterCoeffPG4 hK s hadm hSel X hB hodd hℓ c θ selOdd refsOdd,
        ⟨sievedOddPackage_of_coords Ci⟩⟩)

end Odd

end ZInQ.Contrib.OneProof.Ms7E7
