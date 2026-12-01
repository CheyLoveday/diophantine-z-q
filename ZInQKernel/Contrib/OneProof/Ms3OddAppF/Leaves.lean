import ZInQKernel.Contrib.OneProof.Ms3OddAppF.Minimum
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.F5Final
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRowsFinal

/-!
# The odd-side App F inputs from their remaining leaves (lane T8)

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976), the odd minimum (tex 10151–10200) and
the support of the odd source (tex 9471–9489).

`Ms3OddAppFLeaves` collects, at one final datum, the remaining inputs of `OddAppFSieved` in their
finest form:

* `h33`, `h35`: (F.3) and (3.5) on the intrinsic odd filter (`F3At`, `Eq35At` at
  `intrinsicData W (avoidSet ℓ h)`), from which `C` and (F.5) are PROVED (`f5_hF5`);
* `hmin`: the isolated interface statement `Ms3Gap_oddMinimum` (the assembly's `δ` is the
  manuscript's `δ_o`), equivalent to `hx` (`ms3_oddMinimum`);
* `selOdd`, `refsOdd`: the genus selection on the intrinsic odd filter and the extended row
  references at its extra indices, from which (O.7) at the extra indices is PROVED
  (`extraRows_oddFilterCoeff`);
* `coords`: the constituent inputs of the sieved lift (`SievedConstituentInputs`), from which the
  sieved package is PROVED (`sievedOddPackage_of_coords`).

* `Ms3OddAppFLeaves.toAppF` (definition): `OddAppFSieved` from the leaves;
* `Ms3OddAppFLeaves.oddModels`, `Ms3OddAppFLeaves.nonempty_appF` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **The remaining leaves of the odd-side App F inputs** at one final datum (see the module
docstring). Kind: definition (data). -/
structure Ms3OddAppFLeaves (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) : Type 1 where
  /-- the budget of the rough companion -/
  A : ℕ
  /-- the constant of (F.3) -/
  CE : ℤ
  /-- the constant of (3.5) -/
  CR : ℤ
  /-- (F.3) on the intrinsic odd filter (tex 10140–10145) -/
  h33 : F3At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CE
  /-- (3.5) on the intrinsic odd filter (tex 2441–2447) -/
  h35 : Eq35At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CR
  /-- the assembly's `δ` is the manuscript's `δ_o` (isolated interface statement) -/
  hmin : Ms3Gap_oddMinimum (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c
  /-- the genus selection has a value on the intrinsic odd filter (interface, as `sel`) -/
  selOdd : ∀ i (n : ℕ), Stages.positivePrepared (avoidSet ℓ h) (n : ℤ) →
    Stages.stageTest (Θ ℓ h).s.q i (n : ℤ) → ((Θ ℓ h).I.selG (n : ℤ)).isSome
  /-- the extended row references at the extra indices (the printed sources of `RowReference`) -/
  refsOdd : @RefsOdd ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
    (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h)
    (extraRows_hSunit X hadm hSel hG) selOdd
  /-- the constituent inputs of the sieved lift, eventually on the ultrafilter for every cutoff -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    Nonempty (SievedConstituentInputs (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

variable {hK : KSpec (kSelection C₀ T)}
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

/-- **`OddAppFSieved` from the remaining leaves and the post leaves' `δ`** (definition): `C`, (F.5)
by `f5_hF5`; `hx` from the isolated statement by `ms3_oddMinimum`; (O.7) at the extra indices by
`extraRows_oddFilterCoeff`; the sieved packages by `sievedOddPackage_of_coords`. -/
def Ms3OddAppFLeaves.toAppF
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (L : Ms3OddAppFLeaves (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddAppFSieved (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c where
  C := (f5_hF5 hK X hB hadm hSel hG hodd hℓ c L.h33 L.h35).1
  hF5 := (f5_hF5 hK X hB hadm hSel hG hodd hℓ c L.h33 L.h35).2
  hx := (ms3_oddMinimum hK X hB hadm hSel hG hodd hℓ c hδ _
    (f5_hF5 hK X hB hadm hSel hG hodd hℓ c L.h33 L.h35).2).2.mpr L.hmin
  hdata := fun Wc => (L.hdata Wc).mono fun θ ⟨Ci⟩ =>
    ⟨extraRows_oddFilterCoeff hK X hB hadm hSel hG hodd hℓ c θ L.selOdd L.refsOdd,
      ⟨sievedOddPackage_of_coords Ci⟩⟩

/-- **The odd density models from the remaining leaves** (PROVED): `ms3_oddModels` of
`Ms3OddAppFLeaves.toAppF`. -/
theorem Ms3OddAppFLeaves.oddModels
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (L : Ms3OddAppFLeaves (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    AddressGenuine.OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData :=
  ms3_oddModels hK X hB hadm hSel hG hodd hℓ c hδ (L.toAppF hδ)

/-- **The `Nonempty` form asked by `RCLeavesMS3.post`** (PROVED): the second component of the
field `post` of `RCLeavesMS3` from the remaining leaves and the post leaves' `δ`. -/
theorem Ms3OddAppFLeaves.nonempty_appF
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (L : Nonempty (Ms3OddAppFLeaves (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG
      hodd hℓ c)) :
    Nonempty (OddAppFSieved (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :=
  L.map (Ms3OddAppFLeaves.toAppF hδ)

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddAppF
