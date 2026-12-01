import ZInQKernel.Contrib.OneProof.Ms2Final.Odd
import ZInQKernel.Contrib.OneProof.Ms2OddSide.Consumers

/-!
# The odd-side App F inputs with the proved odd-side results wired in (lane W4)

Manuscript `diophantine_zq.tex`, App F at the actual theta stage (tex 9446–9976), the support of
the odd source (tex 9471–9489) and the odd minimum (tex 10151–10200).

`odd2_oddModels` (in `Ms2Final.Odd`) produces the odd density models at the instance
`oddStagedWithChoices δ (odd2_odd …)` and the canonical coordinated label data from `C`, (F.5),
the attained minimum `hmin` on the intrinsic odd filter, and eventually the stage-side inputs
`Odd2StageSide` (`hgood`, `hbad`, `supp`, `off`, `ext`) and a constituent package. Here:

* `w4o_admissible_sub_odd` (PROVED): the admissible rows lie in the intrinsic odd filter of ANY
  coordinated inputs (from `StagesFrom` and `prepared_eq`);
* `w4o_hmin` (PROVED): `hmin` from the post leaves' `δ` (`IsLeast depthSet δ`) and
  `ExtraDepthAbove δ` (`Ms2OddSide.hmin_final_iff`);
* `w4o_hgood` (PROVED, no input): at the canonical label data the unit support is
  `avoidSet ℓ h`, which contains `S₀(ℓ)`, the primes of `h` and the primes of the newform level,
  so every good prime of the odd types avoids the support of the actual local data;
* `w4o_hbad` (PROVED, `Ms2OddSide.actualStages_hbad`, from `ModularNewform` and `Adm ℓ`);
* `w4o_supp` (PROVED, `MsOddModel.actualStages_supportVanish`);
* `w4o_off` (PROVED): `off` from the unit-squareclass statement `Ms2OddSide.UnitSieveAt` at the
  unit support `avoidSet ℓ h`; the indices failing the Legendre test vanish by the proved
  division-prime support;
* `W4OAppF` (definition, data): the remaining inputs `C`, (F.5), `ExtraDepthAbove`, and
  eventually `UnitSieveAt`, `ext` and a constituent package;
* **`w4o_oddModels`** (PROVED): the conclusion of `odd2_oddModels` from `W4OAppF` and the post
  leaves' `δ`.

The two isolated statements `w4oGap_level` (the newform level is not divisible by a prime of
good reduction) and `w4oGap_sieved` (the sieved route lands on other data) are recorded below.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OffFilterVanish OddFilterCoeff
  SupportVanish)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open Filter

/-! ## Generic facts -/

section Generic

/-- **The admissible rows lie in the intrinsic odd filter of any coordinated inputs**
(PROVED). -/
theorem w4o_admissible_sub_odd {ℓ : ℕ} {W : WData ℓ} (I : AddressLeaf.CoordInputs W) :
    ∀ θ d, W.admissible θ d → I.labelData.oddAdmissible θ d := by
  intro θ d hd
  refine Ms2OddSide.admissible_sub_odd _ (fun θ' d' hd' p hp _ => ?_) θ d hd
  rw [I.stages.admissible_eq] at hd'
  have h1 := hd'.1
  rw [I.prepared_eq] at h1
  exact h1.2 p hp

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]

/-- **`hgood` at any label data whose unit modulus is divisible by the primes of `2 · m · N`
and whose moving prime is the stage prime** (PROVED). -/
theorem w4o_hgood_of (Φ : ThetaSideFaithful I s) {W' : WData ℓ} (D : LabelData W') (θ : ℕ)
    (hm₁ : ∀ q : ℕ, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) :
    ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ (Φ.stage θ).weights.support := by
  intro p ⟨hp, hcp⟩
  refine ⟨hp, fun hs => ?_⟩
  have hnd : ¬ p ∣ (D.T₁ θ).m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
  have hs' : p ∣ 2 * Φ.m * StageKummer.level ℓ * (s.q.stage θ).p :=
    (MsOddModel.actualStages_mem_support I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr)
      (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ p hp).mp hs
  rw [AddressGenuine.LabelData.T₁_m] at hnd
  rcases hp.dvd_mul.mp hs' with h1 | h1
  · exact hnd (dvd_mul_of_dvd_left (hm₁ p hp h1) _)
  · exact hnd (dvd_mul_of_dvd_right (hℓ₀ ▸ h1) _)

/-- **`off` from the unit-squareclass statement** (PROVED), at any label data and theta side of
any datum `W'` with the theta stages, precision and `h_*` of the faithful input, whose odd filter
at `θ` is `positivePrepared Sunit ∧ (·/ℓ₀) = 1` at the stage prime. -/
theorem w4o_off_of (Φ : ThetaSideFaithful I s) {W' : WData ℓ} (D : LabelData W')
    (T : Visibility.ThetaSide W'.toRCData Φ.Coeff) {Sunit : Finset ℕ} (θ : ℕ)
    (hT : ∀ x, Visibility.thetaCoeff (T.S θ) x = Visibility.thetaCoeff (Φ.theta.S θ) x)
    (hM : W'.Mθ θ = W.Mθ θ) (hh : W'.hstar = W.hstar)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔
      Stages.positivePrepared Sunit d ∧ legendreSym (Φ.stage θ).ell d = 1)
    (hu : UnitSieveAt Φ Sunit θ) : OffFilterVanish D T θ := by
  intro n hn ho
  rw [hD] at ho
  have hz : Φ.stageCoeff θ n = 0 := by
    by_cases hleg : legendreSym (Φ.stage θ).ell (n : ℤ) = 1
    · exact hu n hn hleg fun hp => ho ⟨hp, hleg⟩
    · exact Ms2OddSide.stageCoeff_eq_zero_of_legendre Φ θ n hleg
  rw [ThetaSideFaithful.stageCoeff, Ms2OddSide.mk_eq_zero_iff] at hz
  rw [hT, hM, hh]
  exact hz

/-- **`hbad` at the stage of a faithful theta side** (PROVED, `Ms2OddSide.actualStages_hbad`, `ℓ`
admissible, from `ModularNewform`). -/
theorem w4o_hbad_of (hMN : PrintsAnalytic.ModularNewform) (hadm : Adm ℓ)
    (Φ : ThetaSideFaithful I s) (θ : ℕ) :
    ∀ p, p.Prime → p ∉ (Φ.stage θ).weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ) :=
  Ms2OddSide.actualStages_hbad I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr) (scale_an I Φ.hr)
    Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations hMN hadm θ

/-- **`supp` at the stage of a faithful theta side** (PROVED,
`MsOddModel.actualStages_supportVanish`). -/
theorem w4o_supp_of (Φ : ThetaSideFaithful I s) (θ : ℕ) : SupportVanish (Φ.stage θ) :=
  MsOddModel.actualStages_supportVanish I s Φ.F Φ.hr (scaleπ I Φ.hr) (scaleQ I Φ.hr)
    (scale_an I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- **The primes of `2 · m · N` lie in `avoidSet ℓ h`** when `m = -h > 0` (PROVED): `2 ∈ S₀(ℓ)`,
the primes of `m` are those of `h`, and `N` is the newform level of `E_ℓ`. -/
theorem w4o_mem_avoidSet {h : ℤ} {m : ℕ} (hm : (m : ℤ) = -h) (hmpos : 0 < m)
    (hN : 0 < StageKummer.level ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 2 * m * StageKummer.level ℓ → q ∈ avoidSet ℓ h := by
  intro q hq hd
  unfold avoidSet
  rcases hq.dvd_mul.mp hd with h1 | h1
  · rcases hq.dvd_mul.mp h1 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (AddressLeaf.mem_S0_of_dvd_six hq (dvd_trans h2 (by norm_num))))
    · have hna : h.natAbs = m := by
        rw [show h = -(m : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hq, hna ▸ h2, hna ▸ hmpos.ne'⟩))
  · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, ?_, ?_⟩)
    · rw [Ms2OddSide.newformLevel_eq_level]
      exact h1
    · rw [Ms2OddSide.newformLevel_eq_level]
      exact hN.ne'

/-- The modulus `m` of a faithful theta side is positive (PROVED, `m ≡ 3 mod 4`). -/
theorem w4o_m_pos (Φ : ThetaSideFaithful I s) : 0 < Φ.m := by
  have := (Φ.H 0).odd
  omega

/-- **The primes of `2 · m · N` divide the unit modulus** of any label data whose unit modulus is
that of `avoidSet ℓ h_*` (PROVED). -/
theorem w4o_unit_dvd_of (Φ : ThetaSideFaithful I s) {W' : WData ℓ} (D : LabelData W')
    (hD : D.m₁ = AddressLeaf.modOf (avoidSet ℓ W.hstar)) :
    ∀ q : ℕ, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁ := fun q hq hd =>
  hD ▸ AddressLeaf.dvd_modOf_of_mem (w4o_mem_avoidSet Φ.hm (w4o_m_pos Φ) Φ.hN q hq hd)

end Generic

/-! ## The canonical final datum -/

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **The field `hmin` from the post leaves' `δ` and the extra depths** (PROVED,
`Ms2OddSide.hmin_final_iff`). -/
theorem w4o_hmin (hK : KSpec (kSelection C₀ T))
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
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (hx : ExtraDepthAbove
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      δ) :
    IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).δo :=
  (Ms2OddSide.hmin_final_iff D₀ C₀ T Θ ℓ h δ hδ _ (w4o_admissible_sub_odd _)).mpr hx

/-- **The stage-side inputs at the canonical final datum** (PROVED): `hgood` (no input: the unit
support `avoidSet ℓ h` contains the primes of `2 · |h| · N`), `hbad` (from `ModularNewform`,
`Adm ℓ`), `supp`, and `off` from `UnitSieveAt` at `avoidSet ℓ h`; `ext` is the input. -/
theorem w4o_stageSide (hK : KSpec (kSelection C₀ T))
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
    (θ : ℕ)
    (hu : @UnitSieveAt ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
        (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h) θ)
    (hext : OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ) :
    Odd2StageSide ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ
      (odd2_stage (X ℓ hadm hSel h hG) θ) where
  hgood := @w4o_hgood_of ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) _ _ θ
    (@w4o_unit_dvd_of ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) _ _ rfl) rfl
  hbad := @w4o_hbad_of ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) hM hadm (odd2_faithful (X ℓ hadm hSel h hG)) θ
  supp := @w4o_supp_of ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) θ
  off := @w4o_off_of ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) _ _ _ _ θ
    (fun _ => rfl) rfl rfl (fun _ => Iff.rfl) hu
  ext := hext

/-- **The reduced App F inputs of the odd density models** at the instance `odd2_odd` (the
binders of `Ms2OddAppF`): the constant `C` and (F.5) on the intrinsic odd filter, the extra
depths `ExtraDepthAbove δ` (with the post leaves' `δ` this is `hmin`, `w4o_hmin`), and,
eventually on the ultrafilter for every cutoff, the unit-squareclass statement `UnitSieveAt` at
`avoidSet ℓ h`, the field `ext` ((O.7) at the extra indices) and a constituent package at the
actual stage. Kind: definition (data). -/
structure W4OAppF (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) : Type where
  /-- the constant of (F.5) -/
  C : ℚ
  /-- (F.5) on the intrinsic odd filter -/
  hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j : ℚ)
        (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
          (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
  /-- the depths along the extra indices of the odd filter stay above `δ` -/
  hx : ExtraDepthAbove ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
    (fun j n => ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible δ
  /-- the unit-squareclass statement, `ext` and the constituent packages at the actual stages -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    @UnitSieveAt ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
        (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h) θ ∧
    OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ ∧
    Nonempty (ConstituentPackage ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

/-- **The odd density models from the reduced App F inputs** (PROVED): `odd2_oddModels` with
`hmin` from `w4o_hmin` (the post leaves' `δ`) and the stage-side inputs from `w4o_stageSide`. -/
theorem w4o_oddModels (hK : KSpec (kSelection C₀ T))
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
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  odd2_oddModels (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c
    o.C o.hF5 (w4o_hmin hK X hB hadm hSel hG hodd hℓ c hδ o.hx)
    fun Wc => (o.hdata Wc).mono fun θ ⟨hu, hext, hP⟩ =>
      ⟨w4o_stageSide hK X hB hadm hSel hG hodd hℓ c θ hu hext, hP⟩

/-! ## The sieved route -/

/-- **Isolated (datum)**: `Ms2OddSide.oddDensityModels_thetaLeavesE_sieved` concludes on the bound
data of the setup `(Θ ℓ h).s` itself, i.e. on the pre datum `(dataM … ℓ h).withHstar h` with its
own `δo`, while `odd2_oddModels` concludes on the final datum `….withChoices h δ`. The two agree
exactly when this equality holds (the data differ at most in `δo`). Kind: definition (Prop). -/
def w4oGap_sieved_datum (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
    (ℓ : ℕ) (h δ : ℤ) : Prop :=
  boundData (Θ ℓ h).s (StageKummer.level ℓ) =
    (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ

/-- **Isolated (label data)**: the sieved route gives the odd density models at the coordinated
label data `Dpre` of the theta side of the leaves (`MsOddModel.coordAt`, with the unit support
chosen by a `StageSupport`, on the pre datum), not at the canonical label data
(`canonCoordInputsK`, unit support `avoidSet ℓ h`, on the final datum). The sieved route
replaces `w4o_oddModels` exactly under this transfer. Kind: definition (Prop). -/
def w4oGap_sieved (hK : KSpec (kSelection C₀ T))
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
    (Dpre : LabelData (boundData (Θ ℓ h).s (StageKummer.level ℓ))) : Prop :=
  OddDensityModels (boundData (Θ ℓ h).s (StageKummer.level ℓ)) Dpre →
    OddDensityModels ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
        (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData

end Canonical

/-! ## The level of `E_ℓ` -/

section Level

/-- **Isolated (newform level and good reduction)**: at a prime of good reduction of the given
model, the set of levels carrying a cusp form with the `L`-coefficients of `A` has a
divisibility-least element prime to `p`. This is the identification of the newform level with
the conductor (Carayol 1986, §0.8, level = conductor) together with the Néron–Ogg–Shafarevich
criterion; the tree has no conductor of an elliptic curve over `ℚ` and no rational corollary of
Carayol's theorem in the closure of the final file (the Carayol leaves present are
`CarayolRefold.CarayolThmAFrob`, `LadicCond.CarayolR17` on `ℓ`-adic representations attached to
newforms, and `Carayol1986RationalNewformEulerFactors`). Kind: definition (Prop). -/
def w4oGap_level : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ∀ p : ℕ, p.Prime → Nonvanishing.GoodAt A p →
    ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ CST.HasCuspFormAtLevel A N ∧
      ∀ M : ℕ, 0 < M → CST.HasCuspFormAtLevel A M → N ∣ M

/-- **`NewformLevelBad` from the isolated level statement** (PROVED): the newform level is the
infimum of the levels, which is the divisibility-least level. -/
theorem w4o_newformLevelBad (hg : w4oGap_level) : MsOddModel.NewformLevelBad := by
  intro A hA p hp hd hgood
  obtain ⟨N, hN, hpN, hcN, hmin⟩ := hg A hA p hp hgood
  have hne : Set.Nonempty {M : ℕ | 0 < M ∧ CST.HasCuspFormAtLevel A M} := ⟨N, hN, hcN⟩
  have hmem := Nat.sInf_mem hne
  have hle : sInf {M : ℕ | 0 < M ∧ CST.HasCuspFormAtLevel A M} ≤ N := Nat.sInf_le ⟨hN, hcN⟩
  have hdv : N ∣ sInf {M : ℕ | 0 < M ∧ CST.HasCuspFormAtLevel A M} := hmin _ hmem.1 hmem.2
  have heq : CST.newformLevel A = N :=
    le_antisymm hle (Nat.le_of_dvd hmem.1 hdv)
  exact hpN (heq ▸ hd)

end Level

end ZInQ.Contrib.OneProof.Ms2Final
