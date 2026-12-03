import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsThetaCM_RowCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsSourceTable_Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Canonical

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Base` (generated): its declarations over the central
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

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC EvenLowerBoundNC)
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB GenusConventions genusDataNBNC
  genusOddInstance_of_leavesNBNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine)
section Genus

variable (Lv : GenusLeavesNB) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ)
/-- The condition under which the genus instance from the leaves exists on `W0GNC`: `ℓ > 0` and the
support conventions (definition, a Prop). -/
abbrev Cond3GNBNC (ℓ : ℕ) (h : ℤ) : Prop :=
  ZInQ.Contrib.CloudB3RC53.Adm ℓ ∧ GenusConventions (W0GNC D₀ C₀ T ℓ h)

open scoped Classical in
/-- **The guarded canonical base data** (definition; as `Ms3Interface.base3`): the base
`pre2BaseGNC D₀ C₀ T` with the genus indices of the genus datum `genusDataNBNC Lv ℓ (W0GNC …) (C₀ ℓ hc.1)`
installed where `Cond3GNBNC` holds. -/
def base3GNBNC : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { pre2BaseGNC D₀ C₀ T ℓ h with
    jgen := if hc : Cond3GNBNC D₀ C₀ T ℓ h then
        (genusDataNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1)).jgen
      else (pre2BaseGNC D₀ C₀ T ℓ h).jgen
    jrc := if hc : Cond3GNBNC D₀ C₀ T ℓ h then
        (genusDataNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1)).jrc
      else (pre2BaseGNC D₀ C₀ T ℓ h).jrc }

/-- **Where `Cond3GNBNC` holds, the pre datum of the guarded canonical data IS the genus datum**
(PROVED; the proof of `Ms3Interface.base3_pre_eq`). -/
theorem base3_pre_eqGNBNC {ℓ : ℕ} {h : ℤ} (hc : Cond3GNBNC D₀ C₀ T ℓ h) :
    genusDataNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1) =
      (dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h := by
  simp only [dataMGNC, canonDataK, pinLstarGNC, WData.withHstar, base3GNBNC]
  rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
  simp only [hc.1.1, ↓reduceDIte]
  rfl

end Genus

end ZInQ.Contrib.OneProof.Ms6Final
