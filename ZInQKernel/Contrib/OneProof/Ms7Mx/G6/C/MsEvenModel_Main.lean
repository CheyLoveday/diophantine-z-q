import ZInQKernel.Contrib.OneProof.MsEvenModel.Main
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Local

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsEvenModel.Main` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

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

noncomputable section
namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
/-- **`EvenDensityModels` at a place from the manuscript's constituent data** (PROVED): the label
support, the lower bound, a place `V` with the phases, and the constituent data of `θ H_U` (which
carries the order provenance of the App E witness) with its local structure at that place. -/
theorem evenDensityModels_of_msDataNC {F : IntermediateField ℚ ℂ} [NumberField F]
    (D : LabelData W) (G : GenuineEvenSourceNC L hk S) (V : Place F) (H : PhaseScalarsAtNC G.P V)
    (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (M : MsCoordDataNC D G V H hS hlow) (Lc : MsLocalDataNC M) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_coordsNC M.phase (exists_coords_localNC M Lc)

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
