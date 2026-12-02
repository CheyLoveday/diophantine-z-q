import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 stageIdeal)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
/-- **The address data over the slot** (tex 4142–4194, 4385–4451): at every address of every final
family, a slot over `companionCoef`, `famU` and the family character `w6hFamΨG4` of `W6hAddrData`:
an address package where the address has an unused prime, the no-chain datum (support `S₀`, no
pad) where it has none. Definition. -/
abbrev W6hAddrDataEG4 (W : WData ℓ) (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddrSlot (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hFamΨG4 hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI

/-- **The package over the slot** (tex 2720, 2747–2781, 3500–3702, 4142–4194, 4385–4451): the
family data of `w6hPkg` (`companionCoef`, `famU`, `w6hFamΨG4` with exact moving supports) and the
slots. Definition. -/
def w6hPkgEG4 {W : WData ℓ} (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataEG4 W hcomp hS2N hS hcm hℓ hT h28 hI S) : GenuineSelmerPackageE W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    { U := famU
      hU := famU_le
      Ψ := (w6hFamΨG4 hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      hex := w6hFamΨ_hexG4 hcomp hS2N hF.1 hS hcm hℓ hT
      addr := addr Co Ce F hF }

/-- **The common-coordinate leaf in its current form from the address data over the slot**
(tex 4142–4194, 4385–4451). PROVED. -/
theorem w6hPkgE_toNFG4 {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {hcm : CMjInteger} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataEG4 W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    CommonCoordinateInputsNF W.toRCData :=
  (w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr).toNF

end Data

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
