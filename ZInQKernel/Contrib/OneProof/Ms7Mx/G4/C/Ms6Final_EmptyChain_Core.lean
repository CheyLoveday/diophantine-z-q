import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Core`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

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
abbrev CoreFamily6G4 (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    CoreSlot (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin (postSupport3 D₀ kSel ℓ h 0))
      (idxDataK D₀ kSel ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {D₀ kSel} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators}
/-- **The primitive limit coordinate of a core** (definition). -/
def CoreFamily6G4.uP (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uP

/-- **The corrected limit coordinate of a core** (definition). -/
def CoreFamily6G4.uT (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uT

/-- **The unit identity at an address with no unused prime** (tex 4150): the core is the no-chain
model, `ũ_x = η_x u_{prim,x}` and `η_x = 1`; the identity holds with `ε_x = 1`. PROVED. -/
theorem coreUnitIdentity6_of_nilG4 (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
  refine ⟨1, ?_⟩
  let _ := pkg2_elliptic hadm.1
  have e := CoreSlot.uT_of_nil (core ℓ h hadm hcf F hFa hc x) h0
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
def coordBase6G4 (core : CoreFamily6G4 D₀ kSel serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h =>
    { D₀ ℓ h with
      uPrim := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData then
            if hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S
                (idxDataK D₀ kSel ℓ h).toRCData.kfin then
              if hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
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
              if hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
                tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x)
              else (D₀ ℓ h).uTilde F x
            else (D₀ ℓ h).uTilde F x
          else (D₀ ℓ h).uTilde F x
        else (D₀ ℓ h).uTilde F x }

end Base

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
