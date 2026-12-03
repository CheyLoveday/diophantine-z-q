import ZInQKernel.Contrib.OneProof.Ms2Final.W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_Even_Main
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Final_W4OddSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_PacketLB

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Final.W7Constituents` (generated): its declarations over the central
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
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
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
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs PacketInputs)
open ZInQ.Manuscript.RC.CompanionUnit (SelectionNC finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC S0Filter omegaN)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Manuscript.RC.EvenPlace
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OddFilterCoeff StageSideInputs)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Manuscript.RC.Ms2Constituents (ModularGaloisLeaves)
open Filter
section Even

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}
/-- **The inputs of `Even.evenDensityModels_of_leaves` at one place**: a number field with a
place carrying the phase scalars of the source, the coefficient field `CoeffRealization` (INFRA),
the parity `i`, the order provenance `phase`, and the weight-`3/2` statements `BUForm`,
`ThetaJForm` (MANUSCRIPT, tex 9470–9554, 9606–9625). Kind: definition (data). -/
structure W7cEvenInputsNC (D : LabelData W) (G : GenuineEvenSourceNC L hk S)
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
  /-- INFRA: the coefficient field of the constituents -/
  R : Ms2Constituents.Even.CoeffRealization V
  /-- the parity of the unary series -/
  i : Fin 2
  /-- the order provenance of the App E witness -/
  phase : PhaseOriginNC G.P
  /-- MANUSCRIPT: `B_U` is a form of weight `3/2` (tex 9470–9548, 9606–9613) -/
  hB : Ms2Constituents.Even.BUFormNC D G V H hS hlow
  /-- MANUSCRIPT: `Θ_J` is a form of weight `3/2` (tex 9549–9554, 9618–9625) -/
  hJ : Ms2Constituents.Even.ThetaJFormNC D G V H i

/-- **The constituent data at one place from the leaves** (definition): `MsCoordData` and
`MsLocalData` by `msCoordData_of_leaves`, `msLocalData_of_leaves`. -/
def w7c_placeDataNC (mgl : ModularGaloisLeaves) {D : LabelData W} {G : GenuineEvenSourceNC L hk S}
    {hS : D.m₂.primeFactors = S}
    {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
    (E : W7cEvenInputsNC D G hS hlow) : Even2PlaceDataNC D G hS hlow :=
  haveI := E.nf
  { F := E.F
    V := E.V
    H := E.H
    M := Ms2Constituents.Even.msCoordData_of_leavesNC D G E.V E.H hS hlow E.R mgl E.i E.hB E.hJ
      E.phase
    Lc := Ms2Constituents.Even.msLocalData_of_leavesNC D G E.V E.H hS hlow E.R mgl E.i E.hB E.hJ
      E.phase }

end Even

section KSplit

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0}
  {S : Finset ℕ}
/-- **MANUSCRIPT (tex 9500–9548, 9618–9625, 9757–9760, 10336–10366)**: the weight-`3/2` blocks
`HalfIntegralBlocks` at every fresh `K`-split prime. Kind: definition (Prop). -/
def W7cHalfBlocksNC (D : LabelData W) (G : GenuineEvenSourceNC L hk S) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
    Nonempty (Ms2Constituents.KSplit.HalfIntegralBlocksNC G D.m₂ p)

end KSplit

end ZInQ.Contrib.OneProof.Ms2Final
