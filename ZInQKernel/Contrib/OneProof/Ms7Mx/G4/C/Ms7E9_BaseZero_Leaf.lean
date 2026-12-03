import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Leaf`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E9

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver InputsOverCompanion GrossHeegnerOrbitOrientation)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)
open ZInQ.Contrib.OneProof.Ms2Final (w6hFamΨ_inputsOverG4)
open ZInQ.Contrib.OneProof.Ms4Final (BaseZeroInputs4)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot FamilyPackageE GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel BaseZeroLeafE pkgToE w6hPkgEG4
  W6hAddrDataEG4)
open Classical
variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section W6h

open ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring.KernelFields
variable {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {hcm : CMjInteger} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
/-- **The moving character of the final package of lane MS6 is over the companion** at every
final family (PROVED: its family character is `w6hFamΨG4`, `w6hFamΨ_inputsOverG4`). -/
theorem w6hPkgE_inputsOverG4 (addr : W6hAddrDataEG4 W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin ((w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam Co Ce F hF).Ψ :=
  fun _ _ _ hF => w6hFamΨ_inputsOverG4 hcomp hS2N hF.1 hS hcm hℓ hT

/-- **The restored leaf gives the leaf `rep` of `PostLeavesMS6`** for the final package of lane
MS6 (PROVED). -/
theorem BaseZeroLeafE9.toE_w6hG4 {addr : W6hAddrDataEG4 W hcomp hS2N hS hcm hℓ hT h28 hI S}
    {hcomp' : CompanionFactSeven W.toRCData}
    (h : BaseZeroLeafE9 (w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp') :
    BaseZeroLeafE (w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  h.toE (w6hPkgE_inputsOverG4 addr)

end W6h

end ZInQ.Contrib.OneProof.Ms7E9
