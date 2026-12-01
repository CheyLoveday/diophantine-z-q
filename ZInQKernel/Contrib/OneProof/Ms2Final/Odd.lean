import ZInQKernel.Contrib.OneProof.MsRetarget.FinalGS
import ZInQKernel.Contrib.OneProof.MsThetaCM.ApTie
import ZInQKernel.Contrib.OneProof.MsOddModel.Assembly

/-!
# The odd side of the final leaves (group A, lane N11)

Manuscript `diophantine_zq.tex`, the odd staged instance (tex 2460–2536, 8225–8405), the bound
theta coefficient (Definition 7.5, tex 2079–2087; (O.7), tex 9111–9113) and the odd density
models at the actual theta stage (App F, tex 9446–9976).

The consumed fields are `RCLeavesMSGS.odd`, `RCLeavesMSGS.odd_B` and
`PostLeavesMSGS.oddModels` (in `MsRetarget.FinalGS`). They are produced here over the base data
whose theta coefficient is bound by the stage setups `Θ`, i.e. at the leaves of
`restrictedConverseGenuine_of_leavesMSGSθ`:
`D₀' ℓ h = withTheta (D₀ ℓ h) (Θ ℓ h).rep`. Then the pre datum
`(dataM D₀' C₀ T ℓ h).withHstar h` IS the bound data `boundData (Θ ℓ h).s (level ℓ)` on which the
theta lane builds its instance (`odd2_pre_eq`, `rfl`).

* `Odd2Leaves`: the per-datum leaves (rational scale, row-total selection, the theta-side leaves
  `ThetaLeavesE` with Hecke eigenvalue `a_q(E_ℓ)`, the multiplier clause at `(Θ ℓ h).L`);
* `odd2_hsign` (PROVED): the odd sign on any datum with a stage setup and the separated prepared
  filter (from the twist sign, BCDT and the root-number node);
* `odd2_hL_of_multiplier` (PROVED): `hL` when the setup's multiplier is `L₀ · 4B`;
* `odd2_instance` (definition): `ThetaSideFaithful.odd` of the faithful input of the leaves;
* **`odd2_odd`** (definition), **`odd2_odd_B`** (PROVED): the fields `odd`, `odd_B`;
* `odd2_oddModels_of_stages` (PROVED): `OddDensityModels` at ANY label data and odd staged
  instance from stage-side inputs and constituent packages at a stage family carrying the
  instance's theta coefficients;
* **`odd2_oddModels`** (PROVED): the field `oddModels` at `J = oddStagedWithChoices δ (odd2_odd …)`
  and the canonical coordinated inputs; `hap` is PROVED (the stage eigenvalue is `a_q(E_ℓ)`).
* `odd2_odd_on`, `odd2_odd_on_B`: for an arbitrary base family `D₀`, the same instance transported
  along `boundData_eq_iff`, under the isolated identification `Odd2Gap_theta`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.OddDensity (StageModel oddDensityModels_of_stageModels)
open ZInQ.Manuscript.RC.MsOddModel (StageSideInputs ConstituentPackage stageModel_of)
open ZInQ.Manuscript.RC.MsThetaCM (ThetaLeavesE)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open Filter

/-! ## The per-datum leaves and the instance -/

section Local

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
  {W : WData ℓ}

/-- **The per-datum leaves of the odd side** at a stage setup `Θ` of a datum `W`: the rational
scale and the row-total selection of `Θ.I`, the theta-side leaves with the Hecke eigenvalue
`a_q(E_ℓ)` at the setup `Θ.s` (`ThetaLeavesE`, Proposition F.2), and the multiplier clause at
the setup's multiplier `Θ.L`. Kind: definition (data). -/
structure Odd2Leaves (Θ : ThetaSetup W) : Type 1 where
  /-- the scale of `Θ.I` is rational -/
  hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ
  /-- the genus selection has a value at every prepared parameter -/
  sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome
  /-- the theta-side leaves with Hecke eigenvalue `a_q(E_ℓ)` -/
  Λ : @ThetaLeavesE P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
    (isElliptic_EcurveZ hℓ) hr sel
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

/-- **The odd sign on a datum with a stage setup** (PROVED): the admissible parameters of `W` are
prepared (`StagesFrom`), and prepared parameters are positive-prepared at `Sunit ⊇ S₀(ℓ)`. -/
theorem odd2_hsign (P : Prints) (Θ : ThetaSetup W)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {Sunit : Finset ℕ}
    (hprep : W.prepared = preparedSeparated Sunit W.S) (hbase : S0 ℓ ⊆ Sunit) :
    Visibility.AdmissibleOddSign W.toRCData :=
  OddStagedLeaf.admissibleOddSign_of_positivePrepared
    (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) P.bcdt hadm.1
    (rootNumberNode_proof P ℓ hadm hSel) hbase fun θ Dd hD => by
      have hD' : W.admissible θ Dd := hD
      rw [Θ.s.hstages.admissible_eq] at hD'
      have hp := hD'.1
      rw [hprep] at hp
      exact hp.1

/-- **The multiplier clause at the multiplier `L₀ · 4B`** (PROVED,
`multiplierKillsNativeTorsion_Ecurve`): when the setup's multiplier is `L₀ · 4B` at two distinct
good primes, the field `Odd2Leaves.hL` holds. -/
theorem odd2_hL_of_multiplier (Θ : ThetaSetup W) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ)
    (hL₀ : 0 < L₀) (e : Θ.L = OddStagedLeaf.multiplierOf ℓ p q L₀) :
    Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L := by
  rw [e]
  exact OddStagedLeaf.multiplierKillsNativeTorsion_Ecurve _ _ _ _ hpq hp hq L₀ hL₀

variable {P hM hℓ} {Θ : ThetaSetup W}

/-- The faithful theta-side input of the leaves (definition). -/
abbrev odd2_faithful (X : Odd2Leaves P hM hℓ Θ) :
    @ThetaSideFaithful ℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
      (isElliptic_EcurveZ hℓ) :=
  @ThetaLeaves.toFaithful P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
    (isElliptic_EcurveZ hℓ) X.hr X.sel
    (@ThetaLeavesE.toThetaLeaves P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ)
      (neZero_level P hℓ) (isElliptic_EcurveZ hℓ) X.hr X.sel X.Λ)

/-- **The odd staged instance of the leaves** (definition): `ThetaSideFaithful.odd` (that is,
`rowOdd` of the actual stages) of the faithful input, on the bound data of `Θ.s`. -/
def odd2_instance (X : Odd2Leaves P hM hℓ Θ) (hsign : Visibility.AdmissibleOddSign W.toRCData) :
    OddStagedInstance (boundData Θ.s (StageKummer.level ℓ)) :=
  @ThetaSideFaithful.odd ℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
    (isElliptic_EcurveZ hℓ) (odd2_faithful X) X.hL hsign

/-- The prime exclusion of the instance is that of the setup (PROVED, `rfl`). -/
theorem odd2_instance_B (X : Odd2Leaves P hM hℓ Θ)
    (hsign : Visibility.AdmissibleOddSign W.toRCData) : (odd2_instance X hsign).B = Θ.s.B :=
  rfl

/-- The stage eigenvalue of the faithful input is `a_q(E_ℓ)` (PROVED, `rfl`). -/
theorem odd2_stage_ap (X : Odd2Leaves P hM hℓ Θ) (θ : ℕ) :
    (@ThetaSideFaithful.stage ℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
      (isElliptic_EcurveZ hℓ) (odd2_faithful X) θ).ap = AddressGenuine.apo ℓ := by
  funext q
  rfl

/-- The phases of the theta side of the leaves are two-power roots of unity at every admissible
index (PROVED, `boundThetaSide_ζ_twoPower` at the actual stages and rows). -/
theorem odd2_hζ (X : Odd2Leaves P hM hℓ Θ) (θ n : ℕ) (hD : W.admissible θ n) :
    ∃ k : ℕ, (@ThetaSideFaithful.theta ℓ W Θ.I Θ.L Θ.s (neZero_newformLevel P hℓ)
      (neZero_level P hℓ) (isElliptic_EcurveZ hℓ) (odd2_faithful X)).ζ θ n ^ (2 ^ k : ℕ) = 1 := by
  have := neZero_newformLevel P hℓ
  have := neZero_level P hℓ
  have := isElliptic_EcurveZ hℓ
  exact MsOddModel.boundThetaSide_ζ_twoPower Θ.s (fun i => (odd2_faithful X).stage i)
    (fun i D hD => (odd2_faithful X).rows i D hD)
    (contractAt Θ.I Θ.s (odd2_faithful X).F (odd2_faithful X).hN (odd2_faithful X).H) θ n hD

end Local

/-! ## The fields `odd` and `odd_B` over the bound base data -/

section Fields

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform)
  (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
  (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
  (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
  (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))

/-- **The pre datum of the bound base data is the bound data of the setup** (PROVED, `rfl`). -/
theorem odd2_pre_eq (ℓ : ℕ) (h : ℤ) :
    (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h =
      boundData (Θ ℓ h).s (StageKummer.level ℓ) :=
  rfl

/-- **The field `RCLeavesMSGS.odd`** (definition) at the base data with `a_θ` bound by `Θ`: the
odd staged instance of the actual theta stages (`odd2_instance`) with the proved odd sign. -/
def odd2_odd
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h)) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      OddStagedInstance
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG =>
    odd2_instance (X ℓ hadm hSel h hG)
      (odd2_hsign P (Θ ℓ h) shim car fal hadm hSel rfl (S0_subset_avoidSet ℓ h))

/-- **The field `RCLeavesMSGS.odd_B`** (PROVED) for `odd2_odd`: the prime exclusion of the
instance is the setup's `(Θ ℓ h).s.B`, so the field is the inclusion of the fixed support in the
exclusion of the chosen stage setups (`hB`, a condition on `Θ`). -/
theorem odd2_odd_B
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆
        (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG).B :=
  hB

end Fields

/-! ## The odd density models -/

section Models

/-- **The odd density models from stage-side inputs and constituent packages** (PROVED), at any
label data `D` and odd staged instance `J` of a datum `W`, for a family of actual stages `st`
carrying the theta coefficients and two-power phases of `J.T`: `oddDensityModels_of_stageModels`
with the stage models `stageModel_of`; the growth of `M_θ` from `J.hstages`. -/
theorem odd2_oddModels_of_stages {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    (J : OddStagedInstance W) {N : ℕ} {hN : 0 < N}
    (st : ∀ θ, O7Actual.StageAt J.O N (W.Mθ θ) hN (-W.hstar))
    (hS : ∀ θ x, Visibility.thetaCoeff (J.T.S θ) x = Visibility.thetaCoeff (st θ).visibility x)
    (hζ : ∀ θ (n : ℕ), Squarefree n → W.admissible θ n → ∃ k : ℕ, J.T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) D.oddAdmissible) W.δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ),
      StageSideInputs W D J.T θ (st θ) ∧ Nonempty (ConstituentPackage W D Wc θ (st θ))) :
    OddDensityModels W D := by
  have hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact oddDensityModels_of_stageModels D J.T hM C hF5 hmin fun Wc =>
    (hdata Wc).mono fun θ ⟨Si, ⟨Pk⟩⟩ => ⟨stageModel_of (hS θ) (hζ θ) Si Pk⟩

/-- **The stage-side inputs without the eigenvalue clause** (statements about the stage and the
theta side only): `StageSideInputs` minus `hap`, which is PROVED for the stages of `ThetaLeavesE`
(`odd2_stage_ap`). Kind: definition (Prop). -/
structure Odd2StageSide {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
    (T : Visibility.ThetaSide W.toRCData O) {N : ℕ} {hN : 0 < N} (θ : ℕ)
    (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)) : Prop where
  /-- the good primes of the stage types avoid the support of the local data -/
  hgood : ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ st.weights.support
  /-- primes outside the support avoid `6ℓ` (tex 9471–9478) -/
  hbad : ∀ p, p.Prime → p ∉ st.weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ)
  /-- integral support at the support primes (tex 9474–9481) -/
  supp : MsOddModel.SupportVanish st
  /-- vanishing off the intrinsic odd filter (tex 2530–2532, 9092, 9702–9704) -/
  off : MsOddModel.OffFilterVanish D T θ
  /-- (O.7) at the extra indices of the intrinsic odd filter (tex 2027–2029, 9481–9483) -/
  ext : MsOddModel.OddFilterCoeff D T θ

/-- The stage-side inputs from the eigenvalue clause and the rest (PROVED). -/
theorem odd2_stageSideInputs {ℓ : ℕ} {W : WData ℓ} {D : LabelData W} {O : Type} [CommRing O]
    {T : Visibility.ThetaSide W.toRCData O} {N : ℕ} {hN : 0 < N} {θ : ℕ}
    {st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)} (hap : st.ap = AddressGenuine.apo ℓ)
    (S : Odd2StageSide W D T θ st) : StageSideInputs W D T θ st :=
  ⟨S.hgood, hap, S.hbad, S.supp, S.off, S.ext⟩

end Models

/-! ## The field `oddModels` at the instance `odd2_odd` -/

section PostField

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- The actual theta stage of the leaves at `θ` (definition). -/
abbrev odd2_stage {ℓ : ℕ} {hℓ : 0 < ℓ} {W : WData ℓ} {Θ' : ThetaSetup W}
    (X : Odd2Leaves P hM hℓ Θ') (θ : ℕ) :=
  @ThetaSideFaithful.stage ℓ W Θ'.I Θ'.L Θ'.s (neZero_newformLevel P hℓ) (neZero_level P hℓ)
    (isElliptic_EcurveZ hℓ) (odd2_faithful X) θ

/-- **The field `PostLeavesMSGS.oddModels`** (PROVED) at the instance
`J = oddStagedWithChoices δ (odd2_odd …)` and the canonical coordinated inputs, from the App F
lower bound `hF5`, the attained minimum `hmin` on the intrinsic odd filter, and, eventually on
the ultrafilter for every cutoff, the stage-side inputs (without `hap`, PROVED) and a
constituent package at the actual stage `odd2_stage`. The stage models are `stageModel_of`; the
theta-coefficient identity is `rfl` and the phases are two-power roots of unity
(`boundThetaSide_ζ_twoPower`). -/
theorem odd2_oddModels (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep)
        C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
        j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j
          : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ
          (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in
      (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages :
        Filter ℕ),
      Odd2StageSide ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
          (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ
        (odd2_stage (X ℓ hadm hSel h hG) θ) ∧
      Nonempty (ConstituentPackage
        ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
          (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
          (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
        (odd2_stage (X ℓ hadm hSel h hG) θ))) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  odd2_oddModels_of_stages _
    (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
    (fun θ => odd2_stage (X ℓ hadm hSel h hG) θ)
    (fun _ _ => rfl)
    (fun θ n _ hD => odd2_hζ (X ℓ hadm hSel h hG) θ n hD) C hF5 hmin
    fun Wc => (hdata Wc).mono fun θ hθ => by
      exact ⟨odd2_stageSideInputs (odd2_stage_ap (X ℓ hadm hSel h hG) θ) hθ.1, hθ.2⟩

end PostField

/-! ## An arbitrary base family: the identification of the theta coefficient -/

section General

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform)
  (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
  (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
  (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
  (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))

/-- **The isolated identification for an arbitrary base family** (Prop): the theta coefficient
of the pre datum is the bound representative of its stage setup (Definition 7.5, tex
2079–2087: `a_θ` is fixed only after staging). By `boundData_eq_iff` it is exactly the equality
of the pre datum with the bound data on which the instance lives. It holds by `rfl` over the
bound base family (`odd2_pre_eq`). -/
def Odd2Gap_theta (ℓ : ℕ) (h : ℤ) : Prop :=
  ((dataM D₀ C₀ T ℓ h).withHstar h).aθ = (Θ ℓ h).rep

/-- Transport along an equality of data keeps the prime exclusion (PROVED). -/
theorem odd2_transport_B {ℓ : ℕ} {W₁ W₂ : WData ℓ} (e : W₁ = W₂) (J : OddStagedInstance W₁) :
    (e ▸ J : OddStagedInstance W₂).B = J.B := by
  subst e
  rfl

/-- **The field `odd` over an arbitrary base family** (definition), under the identification
`Odd2Gap_theta`: the instance `odd2_instance` transported along `boundData_eq_iff`. -/
def odd2_odd_on
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hθ : ∀ ℓ h, Odd2Gap_theta D₀ C₀ T Θ ℓ h) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      OddStagedInstance ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG =>
    ((MsFinalGlue.boundData_eq_iff (Θ ℓ h).s (StageKummer.level ℓ)).mpr (hθ ℓ h)) ▸
      odd2_instance (X ℓ hadm hSel h hG)
        (odd2_hsign P (Θ ℓ h) shim car fal hadm hSel rfl (S0_subset_avoidSet ℓ h))

/-- **The field `odd_B` over an arbitrary base family** (PROVED) for `odd2_odd_on`. -/
theorem odd2_odd_on_B
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hθ : ∀ ℓ h, Odd2Gap_theta D₀ C₀ T Θ ℓ h)
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
      (hG : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆
        (odd2_odd_on P hM shim car fal D₀ C₀ T Θ X hθ ℓ hadm hSel h hG).B := by
  intro ℓ hadm hSel h hG
  rw [odd2_odd_on, odd2_transport_B]
  exact hB ℓ hadm hSel h hG

end General

end ZInQ.Contrib.OneProof.Ms2Final
