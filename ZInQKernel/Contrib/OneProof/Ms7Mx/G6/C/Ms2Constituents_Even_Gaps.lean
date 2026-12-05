import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Gaps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_BridgeBLine
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Main

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Gaps` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable (D : LabelData W) (G : GenuineEvenSourceNC L hk S) (V : Place F)
  (H : PhaseScalarsAtNC G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
/-- The operator expansion `(T_U a)[n] = (∏_{p ∈ U}(U_p − η(p) V_p) a)[n]` of the source, in `ℂ`. -/
def TLcNC (U : Finset ℕ) (n : ℕ) : ℂ :=
  TL (fun n => (etaLiftNC G H n : ℂ)) U.toList (fun n => (transportedLiftNC D G H hS hlow n : ℂ)) n

/-- The coefficients `B_U[n] = 2^{-|U|} (T_U a)[n]` of the undivided form, in `ℂ` (tex 9606–9613). -/
def BUcNC (U : Finset ℕ) (n : ℕ) : ℂ := (2 : ℂ) ^ (-(U.card : ℤ)) * TLcNC D G V H hS hlow U n

/-- The coefficients of the unaryNC series `Θ_J`, in `ℂ` (tex 9618–9621). -/
def unaryCNC (i : Fin 2) (J n : ℕ) : ℂ :=
  EvenBudget.unaryCoeff D.T₂.Good (fun n => (etaLiftNC G H n : ℂ)) i J n

/-- **MANUSCRIPT (tex 9470–9548, 9606–9613, 9655–9660; NOT PROVED): `B_U` is a form of weight
`3/2`** (see the module docstring). -/
def BUFormNC : Prop :=
  ∀ U : Finset ℕ, EigenSystem.GoodSet D.T₂ U →
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N ψ),
      HasQExp f.toFun (BUcNC D G V H hS hlow U) ∧ LevelChar D.T₂ U N ψ ∧
      ∀ r, D.T₂.Good r → r ∉ U →
        ψ (r : ZMod (4 * N)) = (etaLiftNC G H r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(etaLiftNC G H r : ℂ)

/-- **MANUSCRIPT (tex 9549–9554, 9618–9625; NOT PROVED): `Θ_J` is a form of weight `3/2` with
character `η χ₋₄^i (−J/·)`** (see the module docstring). -/
def ThetaJFormNC (i : Fin 2) : Prop :=
  ∀ J : ℕ, Squarefree J → (∀ p ∈ J.primeFactors, D.T₂.Good p) →
    ∃ (N : ℕ) (_ : NeZero N) (φ : DirichletCharacter ℂ (4 * N)) (f : ThreeHalvesForm N φ),
      HasQExp f.toFun (unaryCNC D G V H i J) ∧ LevelChar D.T₂ J.primeFactors N φ ∧
      ∀ r, D.T₂.Good r → ¬ r ∣ J →
        φ (r : ZMod (4 * N)) = (etaLiftNC G H r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (i : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

end Source

end ZInQ.Manuscript.RC.Ms2Constituents.Even
