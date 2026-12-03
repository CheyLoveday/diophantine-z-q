import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E7_Intrinsic_Consumers
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E7_Intrinsic_Point

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E7_Intrinsic_Point` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC oddStagedWithChoicesNC canonCoordInputsKNBNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5Const vis_lamNB f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_ofNC sievedOddPackage_of_coords RefsOddNC)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final
section Odd

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **(F.5) on the intrinsic filter at one setup, at every `δ`, from (F.3) and (3.5) with the
partitionability of the fixed support** (PROVED; the proof of `Ms6Final.f5_intrinsic_atP` with
`f5_boundPNBNC (hadm := hadm)`). -/
theorem f5_intrinsic_atE7NBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (δ : ℤ) (hℓ : 0 < ℓ) {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicDataE7 ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC s hℓ)) A CE)
    (h35 : Eq35At (intrinsicDataE7 ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC s hℓ)) A CR) :
    ∀ j (n : ℤ), oddI_canonPNBNC P hM shim car fal s hadm hSel X j n →
      AppGEndpoints.QLe
        (min (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ j :
          ℚ) (AppGEndpoints.omega n -
            f5Const ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ) A CR CE))
        (vZ (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ j n)) :=
  have hRN : Nonvanishing.FromRC8.RootNumberExistsM := fun _ hA hMA =>
    PrintsAnalytic.exists_rootNumberNB hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA hMA
  f5_boundPNBNC (hadm := hadm) _ (MsFinalGlue.setupWithChoicesNC
      (W := dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetupNC s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditionalNB hM)
    hRN (OddStagedLeaf.bfhTwistSign_of_fieldsNB P shim car fal) hadm
    (rootNumberNode_proofNB P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevelNB P hadm).out) (f5_hstar ℓ h)
    (lstarTarget_ofNBNC hadm hRN (lstarNormalized_of_instanceNC
      (MsFinalGlue.genusOddInstanceWithChoicesNC (W := dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h) (h := h)
        δ (rethetaInstanceNC s.I s.rep))) P.oddModular)
    (Pt := intrinsicCert ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h) (avoidSet ℓ h)
      (hSANC s hℓ)) h33 h35 _
    (fun _ _ hn => hn.1)

/-- **The odd density models at one setup when `δ` is the minimum over the intrinsic filter, with
(F.3) and (3.5) of the fixed support** (PROVED; the proof of `Ms6Final.oddModels_intrinsicP`
with `f5_intrinsic_atE7NBNC`). -/
theorem oddModels_intrinsicE7NBNC (hK : KSpecNB (kSelectionGNC C₀ T))
    (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicDataE7 ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC s hℓ)) A CE)
    (h35 : Eq35At (intrinsicDataE7 ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h) (hSANC s hℓ)) A CR)
    (hmin : IsLeast (AppGEndpoints.DepthSet
      ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).stages
      ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).aθ θ Dd))
      (oddI_canonPNBNC P hM shim car fal s hadm hSel X)) δ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOddNC ℓ _ _ _ _ (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm)
      (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) (avoidSet ℓ h)
      (extraRows_hSunitPNBNC s hadm X) selOdd)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
        Filter ℕ),
      Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
        ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c
          hodd (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
          (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData Wc θ
        (odd2_stageNBNC X θ))) :
    OddDensityModels
      ((canonDataK (pinLstarGNC (thetaPt D₀ s.rep) C₀) (kSelectionGNC C₀ T) ℓ h).withChoices h δ)
      (canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
        (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData := by
  have := neZero_newformLevelNB P hadm
  have := neZero_levelNB P hadm
  have := isElliptic_EcurveZ hadm.1
  let J := oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X)
  let Φ := odd2_faithfulNBNC X
  have hMt : Tendsto ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ
      (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact sieved_oddDensityModels _ J.T (fun θ => odd2_stageNBNC X θ) Φ.hm
    (w4o_m_posNC Φ) (fun θ => Ms2OddSide.stage_mNC Φ θ) (fun _ _ => rfl) hMt _
    (f5_intrinsic_atE7NBNC (shim := shim) (car := car) (fal := fal) s hadm hSel X δ hℓ h33 h35)
    hmin
    (fun θ n hn => ms3_hleg_ofNC Φ J.T θ (fun _ => rfl) rfl rfl n hn)
    (fun θ => w4o_hgood_ofNC Φ _ θ (w4o_unit_dvd_ofNC Φ _ rfl) rfl)
    (fun θ => odd2_stage_apNBNC X θ)
    (fun θ => w4o_hbad_ofNBNC hM hadm Φ θ)
    (fun θ => w4o_supp_ofNC Φ θ)
    (fun θ n _ hD => odd2_hζNBNC X θ n hD)
    (fun Wc => (hdata Wc).mono fun θ ⟨Ci⟩ =>
      ⟨extraRows_oddFilterCoeffPNBNC hK s hadm hSel X hB hodd hℓ c θ selOdd refsOdd,
        ⟨sievedOddPackage_of_coords Ci⟩⟩)

end Odd

end ZInQ.Contrib.OneProof.Ms7E7
