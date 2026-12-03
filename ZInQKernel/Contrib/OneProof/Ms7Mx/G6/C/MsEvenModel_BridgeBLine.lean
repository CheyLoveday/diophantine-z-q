import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_Local

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine` (generated): its declarations over the central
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
open ZInQ.Manuscript.RC.PrintsArith
open NumberField Matrix
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSourceNC L hk S} {V : Place F}
  {H : PhaseScalarsAtNC G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
/-- **The field `line` of `MsLocalDataNC` is the `U_p`-eigenvalue clause together with
`BridgeB.LineLocal`** (PROVED, definitional): its type is exactly the statement below with the
local Galois part written as `LineLocal (ρ_i) p λ`. -/
theorem bridgeB_line_ofNC (M : MsCoordDataNC D G V H hS hlow) (ram : Finset ℕ → ℕ → Set M.sys.I)
    (Up : Finset ℕ → ℕ → (M.sys.I → M.K) →ₗ[M.K] (M.sys.I → M.K))
    (h : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
      ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
        BridgeB.LineLocal (M.sys.ρ i) p lam) :
    ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
    ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((p : ℤ) : Zbar) ∈ Q → ∀ τ ∈ Q.inertia GalQ,
        bitChar p τ = Multiplicative.ofAdd 1 → ∀ φ : GalQ, IsArithFrobAt ℤ φ Q →
        ∃ (b : GL (Fin 2) M.K) (mu : M.K),
          (↑(b * M.sys.ρ i τ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![1, -1] ∧
          (↑(b * M.sys.ρ i φ * b⁻¹) : Matrix (Fin 2) (Fin 2) M.K) = diagonal ![lam, mu] :=
  h

/-- **`MsLocalDataNC` from its other fields and the bridged `line`** (PROVED). -/
def bridgeB_msLocalDataNC (M : MsCoordDataNC D G V H hS hlow) (ram : Finset ℕ → ℕ → Set M.sys.I)
    (Up : Finset ℕ → ℕ → (M.sys.I → M.K) →ₗ[M.K] (M.sys.I → M.K))
    (Up_supp : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
      Up U p v ∈ supp (M.sU U : Set M.sys.I))
    (Up_one : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v ∈ supp (M.sU U : Set M.sys.I),
      M.sys.Φ (M.sU U) (Up U p v) 1 = M.sys.Φ (M.sU U) v p)
    (Up_ram : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ v : M.sys.I → M.K,
      (∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → v i = 0) →
        ∀ i, i ∉ (M.sU U : Set M.sys.I) ∩ ram U p → Up U p v i = 0)
    (old : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I),
      i ∉ ram U p → p ∉ M.sys.level i)
    (h : ∀ U, EigenSystem.GoodSet D.T₂ U → ∀ p ∈ U, ∀ i ∈ (M.sU U : Set M.sys.I) ∩ ram U p,
      ∃ lam : M.K, (∀ v ∈ supp (M.sU U : Set M.sys.I), Up U p v i = lam * v i) ∧
        BridgeB.LineLocal (M.sys.ρ i) p lam) : MsLocalDataNC M where
  ram := ram
  Up := Up
  Up_supp := Up_supp
  Up_one := Up_one
  Up_ram := Up_ram
  old := old
  line := bridgeB_line_ofNC M ram Up h

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
