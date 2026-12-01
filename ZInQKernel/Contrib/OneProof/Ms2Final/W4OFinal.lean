import ZInQKernel.Contrib.OneProof.Ms2Final.OddAppF
import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide

/-!
# The App F inputs `Ms2OddAppF` from the reduced inputs `W4OAppF` (lane W4)

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) and the odd minimum (tex 10151–10200).

* **`w4o_appF`** (definition): `Ms2OddAppF` from `W4OAppF` and the post leaves' `δ`
  (`IsLeast depthSet δ`, the hypothesis of the field `post` of `RCLeavesMS2`): `hmin` by
  `w4o_hmin`, the stage-side inputs by `w4o_stageSide`;
* `w4o_nonempty_appF` (PROVED): the `Nonempty` form asked by `RCLeavesMS2.post`;
* `w4o_appF_oddModels` (PROVED): `Ms2OddAppF.oddModels` of `w4o_appF` at the exact type.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)

section W4OFinal

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}
  {hK : KSpec (kSelection C₀ T)}
  {X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h)}
  {hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B}
  {ℓ : ℕ} {hadm : Adm ℓ} {hSel : SelmerCorankOne (Ecurve ℓ)} {h : ℤ} {hG : IsGenusPartner ℓ h}
  {δ : ℤ}
  {hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit} {hℓ : 0 < ℓ}
  {c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)}

/-- **`Ms2OddAppF` from the reduced inputs and the post leaves' `δ`** (definition): `C`, `hF5`
copied, `hmin` by `w4o_hmin`, the stage-side inputs by `w4o_stageSide`. -/
def w4o_appF
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    Ms2OddAppF P hM shim car fal D₀ C₀ T Θ hK X hB hadm hSel hG hodd hℓ c where
  C := o.C
  hF5 := o.hF5
  hmin := w4o_hmin hK X hB hadm hSel hG hodd hℓ c hδ o.hx
  hdata := fun Wc => (o.hdata Wc).mono fun θ ⟨hu, hext, hP⟩ =>
    ⟨w4o_stageSide hK X hB hadm hSel hG hodd hℓ c θ hu hext, hP⟩

/-- **The `Nonempty` form asked by `RCLeavesMS2.post`** (PROVED). -/
theorem w4o_nonempty_appF
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : Nonempty (W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd
      hℓ c)) :
    Nonempty (Ms2OddAppF P hM shim car fal D₀ C₀ T Θ hK X hB hadm hSel hG hodd hℓ c) :=
  o.map (w4o_appF hδ)

/-- **The odd density models through `Ms2OddAppF.oddModels`** (PROVED), at the exact type of
`Ms2OddAppF.oddModels`. -/
theorem w4o_appF_oddModels
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  (w4o_appF hδ o).oddModels

/-- Fit check: `w4o_oddModels` is accepted at the type of `Ms2OddAppF.oddModels`. -/
example
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  w4o_oddModels hK X hB hadm hSel hG hodd hℓ c hδ o

end W4OFinal

end ZInQ.Contrib.OneProof.Ms2Final
