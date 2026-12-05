import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E6_Reg_PrimChar
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G5_C_Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7E6_Reg_PrimChar` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda LambdaHalf lambdaHalfToFrac)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
section Char

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **The primitive coordinate of a core is regular at `t = 0` at one character** (the hypothesis
of tex 4153, at the character `x` of the family `F` at the index `(ℓ, h)`). Definition (a Prop). -/
def CorePrimRegularAtNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    Prop :=
  ∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U

/-- **The unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×`, at one character** (tex 4150–4152).
Definition (a Prop). -/
def CoreUnitAtNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    Prop :=
  ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
    algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x

/-- **The unit identity at a character with no unused prime** (tex 4150). PROVED. -/
theorem coreUnitAt_of_nilNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} {h : ℤ}
    {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData} {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (h0 : unusedAt F x = ∅) : CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x :=
  coreUnitIdentity6_of_nilNBS8 core ℓ h hadm hcf F hFa hc x h0

/-- **The conditional of tex 4153–4154 at one character**: if the primitive coordinate has the
`t`-expansion `U` there and `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`, then `ũ_x` has the
`t`-expansion `ε_x U`, whose central value has the same `2`-adic norm as `U(0)` and vanishes
exactly when `U(0)` does ("this identity preserves its central valuation and vanishing").
Kind: PROVED. -/
theorem coreTildeRegularAt_of_unitNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    {U : PowerSeries ℚ_[2]} (hU : IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U)
    (ε : Lambdaˣ) (hε : core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) (lamIncl (ε : Lambda) * U) ∧
      ‖PowerSeries.constantCoeff (lamIncl (ε : Lambda) * U)‖ = ‖PowerSeries.constantCoeff U‖ ∧
      (PowerSeries.constantCoeff (lamIncl (ε : Lambda) * U) = 0 ↔
        PowerSeries.constantCoeff U = 0) := by
  have hnorm := norm_constantCoeff_lamIncl_unit ε
  have hne : PowerSeries.constantCoeff (lamIncl (ε : Lambda)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨hε ▸ Ms4Repair.isTExpansion_mul (Ms4Repair.isTExpansion_algebraMap (ε : Lambda)) hU, ?_, ?_⟩
  · rw [map_mul, norm_mul, hnorm, one_mul]
  · rw [map_mul, mul_eq_zero, or_iff_right hne]

/-- **Both coordinates are regular at a character** where the primitive one is and the unit
identity holds (tex 4150–4155). PROVED. -/
theorem coreRegularAt_of_unitNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (hP : CorePrimRegularAtNBS8 core ℓ h hadm hcf F hFa hc x)
    (hε : CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x) :
    (∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) U) := by
  obtain ⟨U, hU⟩ := hP
  obtain ⟨ε, he⟩ := hε
  exact ⟨⟨U, hU⟩, ⟨_, (coreTildeRegularAt_of_unitNBS8 core hU ε he).1⟩⟩

end Char

section Base

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **`uPrim` of `coordBase6NBS8` at a character is the expansion of the core's primitive coordinate**,
from the regularity at that character only. PROVED. -/
theorem coordBase6_uPrim_atNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hP : CorePrimRegularAtNBS8 core ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) ((coordBase6NBS8 core ℓ h).uPrim F x) := by
  have e : (coordBase6NBS8 core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBase6NBS8]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ hP

/-- **`uTilde` of `coordBase6NBS8` at a character is the expansion of the core's corrected
coordinate**, from the regularity and the unit identity at that character only. PROVED. -/
theorem coordBase6_uTilde_atNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hP : CorePrimRegularAtNBS8 core ℓ h hadm hcf F hFa hc x)
    (hε : CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) ((coordBase6NBS8 core ℓ h).uTilde F x) := by
  have e : (coordBase6NBS8 core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBase6NBS8]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (coreRegularAt_of_unitNBS8 core hP hε).2

end Base

end ZInQ.Contrib.OneProof.Ms7E6
