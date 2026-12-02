import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal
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
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  localTateMatrix MovingPrimeData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes Places)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_central_torsion)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius TwistInvariantsCount SelDualityPrint SelH1Selmer
  MordellWeilRankOne)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations
  CentralQuotientPresentation FrobeniusTateTracePrint TateInertiaTrivialPrint leafBlockFields
  LeafBlockFields)
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms3Interface (cal3Shape curve_mul_isElliptic)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerLinkTie link_of_tie)
open ZInQ.Contrib.OneProof.Ms4Final (diskArith_of_pinned tA_ne_of_pinned)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
section W6h

variable {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {hcm : CMjInteger} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
  {addr : W6hAddrDataEG4 W hcomp hS2N hS hcm hℓ hT h28 hI S}
/-- **The moving trace bound for the package with the slot over the companion** (as
`w6h_packageMovingTraceBound`). PROVED, given that the primes of `3ℓ` divide `2N`. -/
theorem w6hPkgE_movingTraceBoundG4
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    PackageMovingTraceBoundE (w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr) (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) :=
  fun _ _ _ hF i => (w6hFamΨG4 hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- **The presentations for the package with the slot over the companion** (as
`w6h_packagePresentations`). PROVED. -/
theorem w6hPkgE_presentationsG4 :
    PackagePresentationsE (w6hPkgEG4 hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (w6hFamΨG4 hcomp hS2N hF.1 hS hcm hℓ hT).pres i

end W6h

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
