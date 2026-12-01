import ZInQKernel.Contrib.OneProof.MsEvenModel.Local

/-!
# The even constituent model: `EvenDensityModels` from the manuscript's constituent data

Manuscript `diophantine_zq.tex`, App F–G (tex 9638–9976, 10288–10318). The two stages
`EvenCoords` and `EvenLocal` of `EvenDensity.evenDensityModels_of_coords` are built from the
manuscript's constituent data of `θ H_U` (`MsCoordData`) and its local structure at the added
primes (`MsLocalData`) (PROVED, `exists_coords_local`). This file states the consequences for
`EvenDensityModels` (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}

/-- **`EvenDensityModels` at a place from the manuscript's constituent data** (PROVED): the label
support, the lower bound, a place `V` with the phases, and the constituent data of `θ H_U` (which
carries the order provenance of the App E witness) with its local structure at that place. -/
theorem evenDensityModels_of_msData {F : IntermediateField ℚ ℂ} [NumberField F]
    (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F) (H : PhaseScalarsAt G.P V)
    (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (M : MsCoordData D G V H hS hlow) (Lc : MsLocalData M) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_coords M.phase (exists_coords_local M Lc)

/-- **`EvenDensityModels` with the lower bound from the old unit** (PROVED): the constituent data
at every place carrying the phases, as in `evenDensityModels_of_coords_oldUnit`. -/
theorem evenDensityModels_of_msData_oldUnit (D : LabelData W) (G : GenuineEvenSource L hk S)
    (hS : D.m₂.primeFactors = S) {S₀ B₀ : Finset ℕ} {D₀ : ℕ}
    (O : KSplitOldUnit.OldSource L S₀ B₀ D₀)
    (hS₀ : S₀ ⊆ S) (hB₀ : B₀ ⊆ S) (hkS : W.kfin.natAbs.primeFactors ⊆ S)
    (hunit : KSplitOldUnit.CompanionOldUnit O W.kfin) (hG : PhaseOrigin G.P)
    (M : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
      MsCoordData D G V H hS
        (KSplitOldUnit.transported_lower_of_companion_old_unit O G hS₀ hB₀ hkS hunit))
    (Lc : ∀ (e : ℕ) (V : Place (PhaseField e)) (H : PhaseScalarsAt G.P V),
      MsLocalData (M e V H)) :
    EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_coords_oldUnit D G hS O hS₀ hB₀ hkS hunit hG
    fun e V H B => exists_coords_local (M e V H) (Lc e V H) B

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
