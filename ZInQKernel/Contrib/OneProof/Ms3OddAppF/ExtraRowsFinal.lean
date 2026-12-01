import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRows

/-!
# The field `ext` at the canonical final datum from the extended rows (lane T8-A)

Manuscript `diophantine_zq.tex`, (O.7) (Proposition `ex:app-theta-comparison`, tex 9100–9135)
on the fixed odd filter, and the support of the intrinsic odd source (tex 9471–9489, 10588–10596).

At the canonical final datum (the binders of `Ms2Final.W4OAppF`), the field
`OddFilterCoeff … θ` of `W4OAppF.hdata` follows from:

* `selOdd`: the genus selection of `(Θ ℓ h).I` has a value at every index of the intrinsic odd
  filter `positivePrepared (avoidSet ℓ h) ∧ stageTest` (a condition on the genus instance of the
  same kind as `Odd2Leaves.sel`);
* `refsOdd`: the extended row references `RowReferenceOdd` at the extra indices of that filter
  (the same fields and printed sources as `ThetaBound.RowReference`).

The unit support `avoidSet ℓ h` contains the primes of `2 · |h| · N`
(`Ms2Final.w4o_mem_avoidSet`), so the intrinsic filter gives `Prepared` and the support record of
the actual stage at every extra index (`admOdd`); the actual row there is
`O7Residual.datumAtActual` (`datumOdd`), and its raw (O.7) representative is the congruence.

Kinds: PROVED from the two inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- The unit support `avoidSet ℓ h` contains the primes of `2 · m · N` for the faithful input of
the leaves (PROVED, `w4o_mem_avoidSet`). -/
theorem extraRows_hSunit
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) :
    ∀ p : ℕ, p.Prime →
      p ∣ 2 * @ThetaSideFaithful.m ℓ _ _ _ _ (neZero_newformLevel P hadm.1)
        (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) *
        StageKummer.level ℓ → p ∈ avoidSet ℓ h := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  exact w4o_mem_avoidSet (odd2_faithful (X ℓ hadm hSel h hG)).hm
    (w4o_m_pos (odd2_faithful (X ℓ hadm hSel h hG))) (odd2_faithful (X ℓ hadm hSel h hG)).hN

/-- **The field `ext` of `W4OAppF` at the canonical final datum** (PROVED from `selOdd` and
`refsOdd`): (O.7) at every extra index of the intrinsic odd filter of the canonical label data,
for the theta side of `oddStagedWithChoices δ (odd2_odd …)` (tex 9100–9135, 9471–9489,
10588–10596). -/
theorem extraRows_oddFilterCoeff (hK : KSpec (kSelection C₀ T))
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
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ ℓ h).s.q i (n : ℤ) → ((Θ ℓ h).I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
      (extraRows_hSunit X hadm hSel hG) selOdd) :
    OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ :=
  @oddFilterCoeff_of_rows' ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
    (extraRows_hSunit X hadm hSel hG) selOdd refsOdd _ _ _ θ (fun _ => rfl) rfl rfl
    (fun _ => rfl) (fun _ hd => hd) (fun _ => Iff.rfl)

/-- **The stage-side inputs at the canonical final datum with `ext` from the extended rows**
(PROVED): `Ms2Final.w4o_stageSide` with its input `hext` discharged by
`extraRows_oddFilterCoeff`; what remains is `UnitSieveAt` at `avoidSet ℓ h`, `selOdd` and
`refsOdd`. -/
theorem extraRows_stageSide (hK : KSpec (kSelection C₀ T))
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
    (hu : @ZInQ.Manuscript.RC.Ms2OddSide.UnitSieveAt ℓ _ _ _ _ (neZero_newformLevel P hadm.1)
        (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG))
        (avoidSet ℓ h) θ)
    (selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
      Stages.stageTest (Θ ℓ h).s.q i (n : ℤ) → ((Θ ℓ h).I.selG (n : ℤ)).isSome)
    (refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
      (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
      (extraRows_hSunit X hadm hSel hG) selOdd) :
    Odd2StageSide ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ
      (odd2_stage (X ℓ hadm hSel h hG) θ) :=
  w4o_stageSide hK X hB hadm hSel hG hodd hℓ c θ hu
    (extraRows_oddFilterCoeff hK X hB hadm hSel hG hodd hℓ c θ selOdd refsOdd)

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddAppF
