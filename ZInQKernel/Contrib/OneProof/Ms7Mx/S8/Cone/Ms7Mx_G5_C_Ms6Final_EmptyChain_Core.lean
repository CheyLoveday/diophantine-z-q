import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Core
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

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Core` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms5Final (etaF_eq_one_of_unusedAt_eq_empty)
section Family

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
/-- **The core slots at the admissible indices with a companion** (data): at every admissible
`ℓ`, every `h` whose index datum has the companion fact (tex 2595–2603), every admissible family
`F` carrying a character over the companion and every address `x`, a core slot over the
coefficient datum of the companion at `postSupport3`, the chosen character, `famU`, over the
index datum. -/
abbrev CoreFamily6NBS8 (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8 (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin (postSupport3 D₀ kSel ℓ h 0))
      (idxDataK D₀ kSel ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {D₀ kSel} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators}
/-- **The primitive limit coordinate of a core** (definition). -/
def CoreFamily6NBS8.uP (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uP

/-- **The corrected limit coordinate of a core** (definition). -/
def CoreFamily6NBS8.uT (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uT

/-- **The unit identity at an address with no unused prime** (tex 4150): the core is the no-chain
model, `ũ_x = η_x u_{prim,x}` and `η_x = 1`; the identity holds with `ε_x = 1`. PROVED. -/
theorem coreUnitIdentity6_of_nilNBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
  refine ⟨1, ?_⟩
  let _ := pkg2_elliptic hadm.1
  have e := ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8.uT_of_nil (core ℓ h hadm hcf F hFa hc x) h0
  rw [Units.val_one, map_one, one_mul]
  exact e

end Family

section Base

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
open scoped Classical in
/-- **The base data with `u_prim`, `ũ` defined as the limit coordinates of the core slots**
(tex 3877–3892, 4147–4153): `D₀` with `uPrim F x`, `uTilde F x` the `t`-expansions of the core's
coordinates at every admissible `ℓ`, `h` whose index datum has the companion fact, and admissible
family carrying a character; every other field, and the coordinates elsewhere, are those of `D₀`.
Kind: definition. -/
def coordBase6NBS8 (core : CoreFamily6NBS8 D₀ kSel serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h =>
    { D₀ ℓ h with
      uPrim := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData then
            if hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S
                (idxDataK D₀ kSel ℓ h).toRCData.kfin then
              if hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
                tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x)
              else (D₀ ℓ h).uPrim F x
            else (D₀ ℓ h).uPrim F x
          else (D₀ ℓ h).uPrim F x
        else (D₀ ℓ h).uPrim F x
      uTilde := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData then
            if hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S
                (idxDataK D₀ kSel ℓ h).toRCData.kfin then
              if hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
                tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x)
              else (D₀ ℓ h).uTilde F x
            else (D₀ ℓ h).uTilde F x
          else (D₀ ℓ h).uTilde F x
        else (D₀ ℓ h).uTilde F x }

end Base

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
