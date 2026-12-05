import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.Ms7Mx_SlotView_CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8

/-! S8 phase-2 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV` (generated): its declarations over the phase-2
slot types and the S8 package (the fixed targets of `Ms7Mx.S8` and `Ms7Mx.SlotView` in place of the
phase-1 ones), every other member renamed with the suffix `S8`. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
variable {W : WData ℓ} {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {hcm : CMjInteger}
  {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
/-- **The current common-coordinate leaf from the address data with views** (as
`w6hPkgE_toNFNB`). PROVED. -/
theorem w6hPkgE_toNFNBVS8 (addr : ZInQ.Contrib.OneProof.Ms7Mx.S8.W6hAddrDataS8 W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    CommonCoordinateInputsNF W.toRCData :=
  (ZInQ.Contrib.OneProof.Ms7Mx.S8.w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr).toNFV

variable {addr : ZInQ.Contrib.OneProof.Ms7Mx.S8.W6hAddrDataS8 W hcomp hS2N hS hcm hℓ hT h28 hI S}
/-- The moving trace bound for the companion package with views (as
`w6hPkgE_movingTraceBoundNB`). PROVED. -/
theorem w6hPkgE_movingTraceBoundNBVS8
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    PackageMovingTraceBoundVS8 (ZInQ.Contrib.OneProof.Ms7Mx.S8.w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr)
      (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) :=
  fun _ _ _ hF i => (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- The presentations for the companion package with views (as `w6hPkgE_presentationsNB`).
PROVED. -/
theorem w6hPkgE_presentationsNBVS8 :
    PackagePresentationsVS8 (ZInQ.Contrib.OneProof.Ms7Mx.S8.w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).pres i

end Data

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
