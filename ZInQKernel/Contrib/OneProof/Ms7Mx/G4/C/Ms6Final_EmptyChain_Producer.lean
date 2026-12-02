import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer`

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
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
attribute [local instance] Classical.propDecidable
section Family

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
variable {D₀ kSel} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
/-- **The character of the cores of a family**: the chosen witness of `CharOverG4`. Definition. -/
abbrev coreCharKG4 {ℓ : ℕ} {h : ℤ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hc : CharOverG4 serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) :
    GenuineFamilyMovingCharacter (coreCoefK D₀ kSel ℓ h hℓ.1).K ℓ F.Q :=
  (Classical.choose hc).toGenuineFamilyMovingCharacter

/-- **The presentation inputs of a core with an unused prime** (`Ms4Repair.corePI` for a choice
`kSel`). Definition. -/
abbrev corePIKG4 {ℓ : ℕ} {h : ℤ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharKG4 hc)) :
    @PresentationInputs ℓ (coreCoefK D₀ kSel ℓ h hℓ.1) (idxDataK D₀ kSel ℓ h).toRCData F x
      (coreCharKG4 hc) :=
  letI := pkg2_elliptic hℓ.1
  letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hℓ.1)
  charPresentationInputs (coreCharKG4 hc) (Classical.choose_spec hc).1 hcf hadm hS2N hℓ.1 hN hU hconj

/-- The moving primes of the character of the cores avoid `k`. PROVED. -/
theorem coreHrkKG4 {ℓ : ℕ} {h : ℤ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hc : CharOverG4 serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (t : ℕ) :
    ¬ ((coreCharKG4 hc).r (t + 1) : ℤ) ∣ (idxDataK D₀ kSel ℓ h).toRCData.kfin :=
  hrk_of_inputsOver (coreCharKG4 hc) (Classical.choose_spec hc).2 t

/-- **The model data of a core with an unused prime**, along `famU` (`Ms4Repair.coreMD` for a
choice `kSel`). Definition. -/
abbrev coreMDKG4 {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverG4 serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharKG4 hc)) :
    ModelData (corePIKG4 hcf hS2N hN hadm hc hU hconj) famU :=
  modelDataOf (corePIKG4 hcf hS2N hN hadm hc hU hconj) h410 h51 h28 h23 hlcd hloc hglob hcf.1
    famU_le

end Family

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
