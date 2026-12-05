import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddMin_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Base

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_ThetaPoint` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms6Final

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB GenusConventions genusDataNBNC
  genusOddInstance_of_leavesNBNC)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusionNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC oddStagedWithChoicesNC canonCoordInputsKNBNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5_bound f5Const vis_lamNB f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedOddPackage SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_ofNC sievedOddPackage_of_coords RefsOddNC selOdd_genusDataNBNC oddFilterCoeff_of_rows'NC)
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
section Odd

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNGNC}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
variable (P hM shim car fal) in
/-- **The odd staged instance at one setup** (definition; as `Ms5Final.odd2_oddPNB`). -/
def odd2_oddPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s) :
    OddStagedInstanceNC ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h) :=
  odd2_instanceNBNC X (odd2_hsignNBNC P s shim car fal hadm hSel rfl (S0_subset_avoidSet ℓ h))

variable (P hM shim car fal) in
/-- **The prime exclusion of the instance is that of the setup** (PROVED). -/
theorem odd2_odd_BPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B) :
    supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ (odd2_oddPNBNC P hM shim car fal s hadm hSel X).B :=
  hB

variable (P hM shim car fal) in
/-- **The intrinsic odd filter at one setup** (definition; tex 2016–2029, 9471–9489). -/
def oddI_canonPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s) : ℕ → ℤ → Prop :=
  fun θ d => Stages.positivePrepared (avoidSet ℓ h) d ∧
    Stages.stageTest (odd2_oddPNBNC P hM shim car fal s hadm hSel X).q θ d

/-- **The stage support lies in the intrinsic filter** (PROVED). -/
theorem oddI_canon_subPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s) :
    ∀ θ d, ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).admissible θ d →
      oddI_canonPNBNC P hM shim car fal s hadm hSel X θ d := by
  intro θ d hd
  rw [(odd2_oddPNBNC P hM shim car fal s hadm hSel X).hstages.admissible_eq] at hd
  exact ⟨hd.1.1, hd.2⟩

/-- **(O.8) on the intrinsic filter at one setup, at every `δ`** (PROVED). -/
theorem vis_intrinsic_atPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (δ : ℤ) (_hℓ : 0 < ℓ) :
    ∀ θ Dd, oddI_canonPNBNC P hM shim car fal s hadm hSel X θ Dd →
      vZ (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) <
        ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧
        (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).jgen Dd : WithTop ℤ) ≤
          vZ (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) +
            ((0 : ℤ) : WithTop ℤ) :=
  vis_boundNBNC _ (MsFinalGlue.setupWithChoicesNC
      (W := dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetupNC s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditionalNB hM)
    (OddStagedLeaf.bfhTwistSign_of_fieldsNB P shim car fal) hadm
    (rootNumberNode_proofNB P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevelNB P hadm).out) (f5_hstar ℓ h) _ (fun _ _ hn => hn.1)

/-- The unit support `avoidSet ℓ h` contains the primes of `2 · m · N` for the faithful input of
the leaves at one setup (PROVED). -/
theorem extraRows_hSunitPNBNC (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (X : Odd2LeavesNBNC P hM hadm s) :
    ∀ p : ℕ, p.Prime →
      p ∣ 2 * @ThetaSideFaithfulNC.m ℓ _ _ _ _ (neZero_newformLevelNB P hadm)
        (neZero_levelNB P hadm) (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) *
        StageKummer.level ℓ → p ∈ avoidSet ℓ h := by
  have := neZero_newformLevelNB P hadm
  have := neZero_levelNB P hadm
  have := isElliptic_EcurveZ hadm.1
  exact w4o_mem_avoidSet (odd2_faithfulNBNC X).hm (w4o_m_posNC (odd2_faithfulNBNC X)) (odd2_faithfulNBNC X).hN

/-- **(O.7) at the extra indices at one setup** (PROVED from `selOdd` and `refsOdd`). -/
theorem extraRows_oddFilterCoeffPNBNC (hK : KSpecNB (kSelectionGNC C₀ T))
    (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (θ : ℕ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOddNC ℓ _ _ _ _ (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm)
      (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) (avoidSet ℓ h)
      (extraRows_hSunitPNBNC s hadm X) selOdd) :
    OddFilterCoeff (canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
        (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData
      (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X)).T θ :=
  @oddFilterCoeff_of_rows'NC ℓ _ _ _ _ (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm)
    (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) (avoidSet ℓ h)
    (extraRows_hSunitPNBNC s hadm X) selOdd refsOdd _ _ _ θ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ hd => hd) (fun _ => Iff.rfl)

/-- **The odd App F leaves at one setup** (definition, data; the fields of
`Ms5Final.Ms3OddAppFLeavesBPNB` over the guarded data). -/
structure Ms3OddAppFLeavesBPNBNC (hK : KSpecNB (kSelectionGNC C₀ T))
    (s : ThetaSetupNC ((dataMGNC D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2LeavesNBNC P hM hadm s)
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOddNC ℓ _ _ _ _ (neZero_newformLevelNB P hadm) (neZero_levelNB P hadm)
    (isElliptic_EcurveZ hadm.1) (odd2_faithfulNBNC X) (avoidSet ℓ h)
    (extraRows_hSunitPNBNC s hadm X) selOdd
  /-- the constituent inputs of the sieved lift, eventually on the ultrafilter for every cutoff -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
      Filter ℕ),
    Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataMGNC (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsKNBNC (pinLstarGNC (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoicesNC δ (odd2_oddPNBNC P hM shim car fal s hadm hSel X))
        (odd2_odd_BPNBNC P hM shim car fal s hadm hSel X hB)).labelData Wc θ
      (odd2_stageNBNC X θ))

end Odd

section Pins

variable {Lv : GenusLeavesNB} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}
/-- **`Cond3GNBNC` at an admissible `ℓ` and a genus partner `h` from one setup** (PROVED). -/
theorem cond3_of_setupPNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hG : IsGenusPartner ℓ h) : Cond3GNBNC D₀ C₀ T ℓ h :=
  ⟨(hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ), ⟨stageSupport_canonDataKNB (pinLstarGNC (pre2BaseGNC D₀ C₀ T) C₀)
      (kSpecMGNBNC P C₀ T) ℓ h, hG,
    ⟨s.I.hk0, s.I.hksq, s.I.hk4, s.I.hk2N, s.I.hkcop⟩⟩⟩

/-- **The rational scale of a pinned setup** (PROVED, `hr_genusDataNBNC`). -/
theorem hr3PNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3GNBNC D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1)))
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hG : IsGenusPartner ℓ h) :
    ∃ c : ℚ, (c : ℂ) = s.I.κ :=
  hr_of_heqNC (base3_pre_eqGNBNC Lv D₀ C₀ T (cond3_of_setupPNBNC P s hℓ hG))
    (hI (cond3_of_setupPNBNC P s hℓ hG))
    (hr_genusDataNBNC Lv hℓ _ (cond3_of_setupPNBNC P s hℓ hG).2 (C₀ ℓ hℓ.1))

/-- **The row-total selection of a pinned setup** (PROVED, `sel_genusDataNBNC`). -/
theorem sel3PNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3GNBNC D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1)))
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ D, ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h).prepared D →
      (s.I.selG D).isSome :=
  sel_of_heqNC (base3_pre_eqGNBNC Lv D₀ C₀ T (cond3_of_setupPNBNC P s hℓ hG))
    (hI (cond3_of_setupPNBNC P s hℓ hG))
    (sel_genusDataNBNC Lv hℓ _ (cond3_of_setupPNBNC P s hℓ hG).2 (C₀ ℓ hℓ.1))

/-- **The genus selection of a pinned setup has a value on the intrinsic odd filter**
(PROVED). -/
theorem selOdd3PNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3GNBNC D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leavesNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1)))
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome := by
  intro i n hn _
  refine selG_of_heqNC (base3_pre_eqGNBNC Lv D₀ C₀ T (cond3_of_setupPNBNC P s hℓ hG))
    (hI (cond3_of_setupPNBNC P s hℓ hG)) (Stages.positivePrepared (avoidSet ℓ h))
    (selOdd_genusDataNBNC Lv hℓ _ (cond3_of_setupPNBNC P s hℓ hG).2 (C₀ ℓ hℓ.1) ?_ ?_) _ hn
  · intro p hp hd
    rcases hp.dvd_mul.mp hd with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (AddressLeaf.mem_S0_of_dvd_six hp (dvd_trans h1 (by norm_num))))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h1,
        (Ms2OddSide.newformLevel_eq_level (ℓ := ℓ) ▸ (neZero_levelNB P hℓ).out)⟩)
  · intro p hp hd
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hd |>.trans (by rfl), by
        intro h0
        have : (h : ℤ) = 0 := Int.natAbs_eq_zero.mp h0
        exact absurd hG.1 (by omega)⟩))

end Pins

end ZInQ.Contrib.OneProof.Ms6Final
