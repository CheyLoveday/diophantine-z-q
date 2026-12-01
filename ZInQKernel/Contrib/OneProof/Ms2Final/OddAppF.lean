import ZInQKernel.Contrib.OneProof.Ms2Final.Odd

/-!
# The App F inputs of the odd density models

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976).

* `Ms2OddAppF`: the inputs of `odd2_oddModels` at the instance `odd2_odd` (definition, data);
* `Ms2OddAppF.oddModels` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)

/-! ## The App F inputs of the odd density models -/

section OddAppF

variable (P : Prints) (hM : ModularNewform)
  (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
  (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
  (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
  (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))
  (hK : KSpec (kSelection C₀ T))
  (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
  (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)

/-- **The App F inputs of the odd density models** at the instance `odd2_odd` (the inputs of
`odd2_oddModels`, tex 9446–9976): the constant `C`, the lower bound (F.5), the attained minimum on
the intrinsic odd filter, and, eventually on the ultrafilter for every cutoff, the stage-side
inputs without the eigenvalue clause and a constituent package at the actual stage. Kind:
definition (data). -/
structure Ms2OddAppF {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) :
    Type where
  /-- the constant of (F.5) -/
  C : ℚ
  /-- (F.5) on the intrinsic odd filter -/
  hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep)
      C₀) hK hℓ c hodd
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
      (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j
        : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ
        (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
  /-- the attained minimum -/
  hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
    (fun j n => ZInQ.Manuscript.RC.vZ
      (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
      (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible)
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).δo
  /-- the stage-side inputs and the constituent packages at the actual stages -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in
    (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages :
      Filter ℕ),
    Odd2StageSide ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ
      (odd2_stage (X ℓ hadm hSel h hG) θ) ∧
    Nonempty (MsOddModel.ConstituentPackage
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

/-- The odd density models from the App F inputs (PROVED, `odd2_oddModels`). -/
theorem Ms2OddAppF.oddModels {ℓ : ℕ} {hadm : Adm ℓ} {hSel : SelmerCorankOne (Ecurve ℓ)} {h : ℤ}
    {hG : IsGenusPartner ℓ h} {δ : ℤ}
    {hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit} {hℓ : 0 < ℓ}
    {c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)}
    (o : Ms2OddAppF P hM shim car fal D₀ C₀ T Θ hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  odd2_oddModels (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c
    o.C o.hF5 o.hmin o.hdata

end OddAppF

end ZInQ.Contrib.OneProof.Ms2Final
