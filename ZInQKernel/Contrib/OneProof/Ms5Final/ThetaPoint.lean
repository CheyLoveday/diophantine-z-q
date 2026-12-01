import ZInQKernel.Contrib.OneProof.Ms3OddMin.FinalB

/-!
# The odd side at one stage setup

Manuscript `diophantine_zq.tex`, Proposition F.2 (tex 8366–8368), Proposition
`ex:app-odd-minimum` (tex 10151–10206) and the proof of Theorem 5.3 (tex 2584–2603).

A stage setup exists only where the text builds one: at an admissible `ℓ`, where `E_ℓ` is
elliptic, and at a genus partner `h`, where `h_* < 0`. A family of setups indexed by every `ℓ` and
every `h` is uninhabitable (`E_0` is singular, and no genus partner is `0`). The odd side reads a
setup only at one `(ℓ, h)`, so here it is stated at ONE setup `s` of the pre datum at `(ℓ, h)`,
over the base data whose theta coefficient is the bound representative of `s`
(`thetaPt D₀ s.rep`, the value at `(ℓ, h)` of the base data bound by any family through `s`).

* `thetaPt` (definition);
* `odd2_oddP`, `odd2_odd_BP`, `oddI_canonP`, `oddI_canon_subP`, `f5_intrinsic_atP`,
  `vis_intrinsic_atP`, `extraRows_hSunitP`, `extraRows_oddFilterCoeffP`,
  `oddModels_intrinsicP`, `Ms3OddAppFLeavesBP`: the constructions of `Ms2Final.odd2_odd`,
  `Ms3OddMin.oddI_canon`, … at one setup (definitions and PROVED);
* `cond3_of_setupP`, `hr3P`, `sel3P`, `hB3P`, `tame3P`, `selOdd3P`: the pins of one setup of the
  canonical base (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves GenusConventions genusData
  genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusion)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5_bound f5Const vis_lam f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedOddPackage SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_of sievedOddPackage_of_coords RefsOdd selOdd_genusData oddFilterCoeff_of_rows')

/-- **The base data bound by one theta representative** (definition): `D₀` with the theta
coefficient `r` at every index. At `(ℓ, h)` with `r = s.rep` it is the value there of the base
data bound by any family of setups through `s`. -/
abbrev thetaPt (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (r : ℕ → ℤ → ℤ) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h => withTheta (D₀ ℓ h) r

/-! ## The odd staged instance and the intrinsic filter at one setup -/

section Odd

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}

variable (P hM shim car fal) in
/-- **The odd staged instance at one setup** (definition): `odd2_instance` with the proved odd
sign (the body of `Ms2Final.odd2_odd`). -/
def odd2_oddP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) :
    OddStagedInstance ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h) :=
  odd2_instance X (odd2_hsign P s shim car fal hadm hSel rfl (S0_subset_avoidSet ℓ h))

variable (P hM shim car fal) in
/-- **The prime exclusion of the instance is that of the setup** (PROVED). -/
theorem odd2_odd_BP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelection C₀ T) ℓ h ⊆ s.s.B) :
    supportOfK (kSelection C₀ T) ℓ h ⊆ (odd2_oddP P hM shim car fal s hadm hSel X).B :=
  hB

variable (P hM shim car fal) in
/-- **The intrinsic odd filter at one setup** (definition; tex 2016–2029, 9471–9489): the body of
`Ms3OddMin.oddI_canon`. -/
def oddI_canonP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) : ℕ → ℤ → Prop :=
  fun θ d => Stages.positivePrepared (avoidSet ℓ h) d ∧
    Stages.stageTest (odd2_oddP P hM shim car fal s hadm hSel X).q θ d

/-- **The stage support lies in the intrinsic filter** (PROVED; the proof of
`Ms3OddMin.oddI_canon_sub`). -/
theorem oddI_canon_subP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s) :
    ∀ θ d, ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).admissible θ d →
      oddI_canonP P hM shim car fal s hadm hSel X θ d := by
  intro θ d hd
  rw [(odd2_oddP P hM shim car fal s hadm hSel X).hstages.admissible_eq] at hd
  exact ⟨hd.1.1, hd.2⟩

/-- **(F.5) on the intrinsic filter at one setup, at every `δ`** (PROVED; the proof of
`Ms3OddMin.f5_intrinsic_at`). -/
theorem f5_intrinsic_atP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (δ : ℤ) (hℓ : 0 < ℓ) {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) A CR) :
    ∀ j (n : ℤ), oddI_canonP P hM shim car fal s hadm hSel X j n →
      AppGEndpoints.QLe
        (min (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ j :
          ℚ) (AppGEndpoints.omega n -
            f5Const ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ) A CR CE))
        (vZ (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ j n)) :=
  have hRN : Nonvanishing.FromRC8.RootNumberExists := fun _ hA =>
    PrintsAnalytic.exists_rootNumber hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA
  f5_bound _ (MsFinalGlue.setupWithChoices
      (W := dataM (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetup s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    hRN (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h)
    (lstarTarget_of hℓ hRN (lstarNormalized_of_instance
      (MsFinalGlue.genusOddInstanceWithChoices (W := dataM (thetaPt D₀ s.rep) C₀ T ℓ h) (h := h)
        δ (rethetaInstance s.I s.rep)))) h33 h35 _
    (fun _ _ hn => hn.1)

/-- **(O.8) on the intrinsic filter at one setup, at every `δ`** (PROVED; the proof of
`Ms3OddMin.vis_intrinsic_at`). -/
theorem vis_intrinsic_atP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (δ : ℤ) (hℓ : 0 < ℓ) :
    ∀ θ Dd, oddI_canonP P hM shim car fal s hadm hSel X θ Dd →
      vZ (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) <
        ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ θ →
      AnalyticRank (Etw ℓ Dd) 1 ∧
        (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).jgen Dd : WithTop ℤ) ≤
          vZ (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).aθ θ Dd) +
            ((0 : ℤ) : WithTop ℤ) :=
  vis_bound _ (MsFinalGlue.setupWithChoices
      (W := dataM (thetaPt D₀ s.rep) C₀ T ℓ h) δ (rethetaSetup s.s s.rep))
    (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
    (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hℓ
    (rootNumberNode_proof P ℓ hadm hSel) X.hL (S0_subset_avoidSet ℓ h)
    (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h) _ (fun _ _ hn => hn.1)

/-- The unit support `avoidSet ℓ h` contains the primes of `2 · m · N` for the faithful input of
the leaves at one setup (PROVED; the proof of `Ms3OddAppF.extraRows_hSunit`). -/
theorem extraRows_hSunitP (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (X : Odd2Leaves P hM hadm.1 s) :
    ∀ p : ℕ, p.Prime →
      p ∣ 2 * @ThetaSideFaithful.m ℓ _ _ _ _ (neZero_newformLevel P hadm.1)
        (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) (odd2_faithful X) *
        StageKummer.level ℓ → p ∈ avoidSet ℓ h := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  exact w4o_mem_avoidSet (odd2_faithful X).hm (w4o_m_pos (odd2_faithful X)) (odd2_faithful X).hN

/-- **(O.7) at the extra indices at one setup** (PROVED from `selOdd` and `refsOdd`; the proof of
`Ms3OddAppF.extraRows_oddFilterCoeff`). -/
theorem extraRows_oddFilterCoeffP (hK : KSpec (kSelection C₀ T))
    (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelection C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (θ : ℕ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
      (extraRows_hSunitP s hadm X) selOdd) :
    OddFilterCoeff (canonCoordInputsK (pinLstar (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
        (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData
      (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X)).T θ :=
  @oddFilterCoeff_of_rows' ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd refsOdd _ _ _ θ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ hd => hd) (fun _ => Iff.rfl)

/-- **The odd density models at one setup when `δ` is the minimum over the intrinsic filter**
(PROVED; the proof of `Ms3OddMin.oddModels_intrinsic`). -/
theorem oddModels_intrinsicP (hK : KSpec (kSelection C₀ T))
    (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelection C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h)
      (avoidSet ℓ h)) A CR)
    (hmin : IsLeast (AppGEndpoints.DepthSet
      ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).stages
      ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).Mθ
      (fun θ Dd => vZ (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withHstar h).aθ θ Dd))
      (oddI_canonP P hM shim car fal s hadm hSel X)) δ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
      (extraRows_hSunitP s hadm X) selOdd)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
        Filter ℕ),
      Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
        ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar (thetaPt D₀ s.rep) C₀) hK hℓ c
          hodd (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
          (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData Wc θ
        (odd2_stage X θ))) :
    OddDensityModels
      ((canonDataK (pinLstar (thetaPt D₀ s.rep) C₀) (kSelection C₀ T) ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
        (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  let J := oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X)
  let Φ := odd2_faithful X
  have hMt : Tendsto ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).Mθ
      (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact sieved_oddDensityModels _ J.T (fun θ => odd2_stage X θ) Φ.hm
    (w4o_m_pos Φ) (fun θ => Ms2OddSide.stage_m Φ θ) (fun _ _ => rfl) hMt _
    (f5_intrinsic_atP (shim := shim) (car := car) (fal := fal) s hadm hSel X δ hℓ h33 h35)
    hmin
    (fun θ n hn => ms3_hleg_of Φ J.T θ (fun _ => rfl) rfl rfl n hn)
    (fun θ => w4o_hgood_of Φ _ θ (w4o_unit_dvd_of Φ _ rfl) rfl)
    (fun θ => odd2_stage_ap X θ)
    (fun θ => w4o_hbad_of hM hadm Φ θ)
    (fun θ => w4o_supp_of Φ θ)
    (fun θ n _ hD => odd2_hζ X θ n hD)
    (fun Wc => (hdata Wc).mono fun θ ⟨Ci⟩ =>
      ⟨extraRows_oddFilterCoeffP hK s hadm hSel X hB hodd hℓ c θ selOdd refsOdd,
        ⟨sievedOddPackage_of_coords Ci⟩⟩)

/-- **The odd App F leaves at one setup**: the row references at the extra indices and the
constituent inputs of the sieved lift (the fields of `Ms3OddMin.Ms3OddAppFLeavesB`).
Kind: definition (data). -/
structure Ms3OddAppFLeavesBP (hK : KSpec (kSelection C₀ T))
    (s : ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)) (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (X : Odd2Leaves P hM hadm.1 s)
    (hB : supportOfK (kSelection C₀ T) ℓ h ⊆ s.s.B) {δ : ℤ}
    (hodd : ¬ ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ))
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome) :
    Type 1 where
  /-- the extended row references at the extra indices -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful X) (avoidSet ℓ h)
    (extraRows_hSunitP s hadm X) selOdd
  /-- the constituent inputs of the sieved lift, eventually on the ultrafilter for every cutoff -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ).stages :
      Filter ℕ),
    Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataM (thetaPt D₀ s.rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (thetaPt D₀ s.rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_oddP P hM shim car fal s hadm hSel X))
        (odd2_odd_BP P hM shim car fal s hadm hSel X hB)).labelData Wc θ
      (odd2_stage X θ))

end Odd

/-! ## The pins of one setup of the canonical base -/

section Pins

variable {Lv : GenusLeaves} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ}

/-- **`Cond3` at an admissible `ℓ` and a genus partner `h` from one setup** (PROVED; the proof of
`Ms3Interface.cond3_of_setup`). -/
theorem cond3_of_setupP (P : Prints)
    (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) : Cond3 D₀ C₀ T ℓ h :=
  ⟨hℓ, ⟨stageSupport_canonDataK (pinLstar (pre2Base D₀ C₀ T) C₀)
      (MsFinalGlue.kSpecM P C₀ T) ℓ h, hG,
    ⟨s.I.hk0, s.I.hksq, s.I.hk4, s.I.hk2N, s.I.hkcop⟩⟩⟩

/-- **The rational scale of a pinned setup** (PROVED, `hr_genusData`). -/
theorem hr3P (P : Prints) (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3 D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leaves Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∃ c : ℚ, (c : ℂ) = s.I.κ :=
  hr_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setupP P s hℓ hG))
    (hI (cond3_of_setupP P s hℓ hG))
    (hr_genusData Lv hℓ _ (cond3_of_setupP P s hℓ hG).2 (C₀ ℓ))

/-- **The row-total selection of a pinned setup** (PROVED, `sel_genusData`). -/
theorem sel3P (P : Prints) (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3 D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leaves Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ D, ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h).prepared D →
      (s.I.selG D).isSome :=
  sel_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setupP P s hℓ hG))
    (hI (cond3_of_setupP P s hℓ hG))
    (sel_genusData Lv hℓ _ (cond3_of_setupP P s hℓ hG).2 (C₀ ℓ))

/-- **The support lies in the exclusion set of a pinned setup** (PROVED). -/
theorem hB3P (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : s.s.B = supportOfK (kSelection C₀ T) ℓ h ∪
      (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors) :
    supportOfK (kSelection C₀ T) ℓ h ⊆ s.s.B := by
  rw [hB]
  exact Finset.subset_union_left

/-- **The tame exclusion of a pinned setup** (PROVED). -/
theorem tame3P (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : s.s.B = supportOfK (kSelection C₀ T) ℓ h ∪
      (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors)
    [NeZero (StageKummer.level ℓ)] : TameExclusion s.s := by
  unfold TameExclusion
  rw [hB]
  exact Finset.subset_union_right

/-- **The genus selection of a pinned setup has a value on the intrinsic odd filter** (PROVED;
the proof of `Ms3Interface.selOdd3`). -/
theorem selOdd3P (P : Prints)
    (s : ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hI : ∀ hc : Cond3 D₀ C₀ T ℓ h,
      HEq s.I (genusOddInstance_of_leaves Lv hc.1 (W0 D₀ C₀ T ℓ h) hc.2 (C₀ ℓ)))
    (hℓ : 0 < ℓ) (hG : IsGenusPartner ℓ h) :
    ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest s.s.q i (n : ℤ) → (s.I.selG (n : ℤ)).isSome := by
  intro i n hn _
  refine selG_of_heq (base3_pre_eq Lv D₀ C₀ T (cond3_of_setupP P s hℓ hG))
    (hI (cond3_of_setupP P s hℓ hG)) (Stages.positivePrepared (avoidSet ℓ h))
    (selOdd_genusData Lv hℓ _ (cond3_of_setupP P s hℓ hG).2 (C₀ ℓ) ?_ ?_) _ hn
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

end ZInQ.Contrib.OneProof.Ms5Final
