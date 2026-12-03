import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Gaps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsKSplit_Shell
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_BridgeBLine

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Gaps` (generated): its declarations over the central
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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.PrintsAnalytic
open ZInQ.Manuscript.RC.Ms2Constituents
section Blocks

variable {ℓ : ℕ} {C : CentralNormalizationNC (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ}
/-- **MANUSCRIPT (tex 9500–9548, 9618–9625, 10336–10366; not formalized).** The blocks `B_{p}`,
`Θ₁`, `Θ_{p}` of the singleton form of the source `G` at `p` (unary modulus `M`) are forms of
weight `3/2` in Shimura's sense with the stated `q`-expansions and characters: `Θ₁` of level
`4N₁` prime to `p` and character `ψ₀` (the unary series omitting `p` has level prime to `p`,
tex 9757–9760); `B_{p}` and `Θ_{p}` of level `4N` with `p ∥ 4N`, `4N₁ ∣ 4N`, and character
`ψ₀ κ` (`ψ₀` raised to level `4N`), where `κ` is the character `(p/·)`: its values at the odd
primes prime to `4Np` are the Legendre symbols `(p/q)`, and on the units congruent to one away
from `p` it is the Legendre symbol modulo `p`. -/
structure HalfIntegralBlocksNC (G : GenuineEvenSourceNC C hk S) (M p : ℕ) where
  N : ℕ
  [neN : NeZero N]
  N₁ : ℕ
  [neN₁ : NeZero N₁]
  hN₁ : 4 * N₁ ∣ 4 * N
  p_dvd : p ∣ 4 * N
  p_sq : ¬ p ^ 2 ∣ 4 * N
  p_N₁ : ¬ p ∣ 4 * N₁
  /-- the character of `Θ₁` -/
  ψ₀ : DirichletCharacter ℂ (4 * N₁)
  /-- the quadratic character `(p/·)` -/
  κ : DirichletCharacter ℂ (4 * N)
  κ_frob : ∀ q (hq : q.Prime), q ≠ 2 → ¬ q ∣ 4 * N * p →
    κ (q : ZMod (4 * N)) = ((@legendreSym q ⟨hq⟩ (p : ℤ) : ℤ) : ℂ)
  κ_quad : ∀ u : (ZMod (4 * N))ˣ, ((u : ZMod (4 * N)).cast : ZMod (4 * N / p)) = 1 →
    κ u = (jacobiSym ((u : ZMod (4 * N)).val : ℤ) p : ℂ)
  /-- `B_{p}`, of character `ψ₀ κ = ψ (p/·)` -/
  formB : ThreeHalvesForm N (DirichletCharacter.changeLevel hN₁ ψ₀ * κ)
  /-- `Θ₁`, of character `ψ₀`, level `4 N₁` -/
  formOne : ThreeHalvesForm N₁ ψ₀
  /-- `Θ_{p}`, of character `ψ₀ κ` -/
  formP : ThreeHalvesForm N (DirichletCharacter.changeLevel hN₁ ψ₀ * κ)
  expB : HasQExp formB.toFun (Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p)
  expOne : HasQExp formOne.toFun (unaryTheta (fun n : ℕ => G.P.η n) M 1)
  expP : HasQExp formP.toFun (unaryTheta (fun n : ℕ => G.P.η n) M p)

attribute [local instance] HalfIntegralBlocksNC.neN₁
/-- The character `ψ₀` raised to level `4N`. -/
abbrev HalfIntegralBlocksNC.ψ₁ {G : GenuineEvenSourceNC C hk S} {M p : ℕ}
    (Hd : HalfIntegralBlocksNC G M p) : DirichletCharacter ℂ (4 * Hd.N) :=
  DirichletCharacter.changeLevel Hd.hN₁ Hd.ψ₀

attribute [local instance] HalfIntegralBlocksNC.neN
end Blocks

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
