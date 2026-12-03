import ZInQKernel.Contrib.OneProof.Ms2Final.Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsKSplit_Shell
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Main
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsRetarget_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Final.Even` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf
  LabelData)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs hlow_of_selection_finalNC)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC S0Filter omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.EvenDensity
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.MsKSplit
section Generic

variable {ℓ : ℕ} {W : WData ℓ}
/-- **The transported lower bound at a source of the selected companion** (PROVED,
`hlow_of_selection_finalNC` with the source's normalization equal to the selection's). -/
theorem even2_hlowNC (I : CoordInputs W) {C₀ : CentralNormalizationNC (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) (hk : W.kfin < 0)
    (G : GenuineEvenSourceNC C₀ hk I.T) :
    ∀ n, S0Filter I.T 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n) :=
  hlow_of_selection_finalNC A hk hkA G rfl hS

variable {L : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
/-- **The manuscript's constituent data of `θ H_U` at one place carrying the phases**
(App F–G, tex 9618–9873): a number field `F`, a place `V` of it with the phase scalars of the
source, the constituent data `MsCoordDataNC` and the local structure `MsLocalDataNC` at the added
primes. Kind: definition (data). -/
structure Even2PlaceDataNC (D : LabelData W) (G : GenuineEvenSourceNC L hk S)
    (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)) :
    Type 1 where
  /-- the field of the place -/
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  /-- the place -/
  V : Place F
  /-- the phase scalars of the source at the place -/
  H : PhaseScalarsAtNC G.P V
  /-- the constituent data of `θ H_U` (tex 9618–9668, 9705–9729) -/
  M : MsCoordDataNC D G V H hS hlow
  /-- the local structure at the added primes (tex 9754–9873) -/
  Lc : MsLocalDataNC M

/-- **`EvenDensityModels` from the constituent data at one place** (PROVED,
`evenDensityModels_of_msDataNC`). -/
theorem even2_evenDensityModels_of_placeDataNC {D : LabelData W} {G : GenuineEvenSourceNC L hk S}
    {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (P : Even2PlaceDataNC D G hS hlow) : EvenDensityModels W D (RevGen S G.r) :=
  haveI := P.nf
  evenDensityModels_of_msDataNC D G P.V P.H hS hlow P.M P.Lc

end Generic

end ZInQ.Contrib.OneProof.Ms2Final
