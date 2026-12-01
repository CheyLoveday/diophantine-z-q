import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Interface
import ZInQKernel.Contrib.OneProof.Ms2Constituents.ThetaExpansion

/-!
# Lane N4-KSPLIT: the half-integral blocks of the singleton form (manuscript gap)

Manuscript `diophantine_zq.tex`, App F–G. At a fresh `K`-split prime `p` the singleton form is
`f = θ H_{p}` with (tex 10336–10340)
`B = B_{p} = (U_p − η(p) V_p) g / 2`, `b₁ = B[1]`, `b_p = B[p]`,
`H = H_{p} = (B − b₁ Θ₁ − b_p Θ_{p}) / 2`,
the unary series `Θ_J = Σ_{m > 0, (m, S) = 1} η(m) m q^{J m²}` (tex 9618–9625), and the
half-integral characters of `B` and `Θ_{p}` are both `ψ(p/·) = η(−p/·)`, while the ratio of the
characters of `Θ_{p}` and `Θ₁` is the quadratic character `(p/·)` (tex 10355–10366).

**MANUSCRIPT (not formalized here).** `HalfIntegralBlocks`: the three `q`-series `B`, `Θ₁`,
`Θ_{p}` (with the coefficients of the KSplit interface: `Bp`, `unaryTheta`) are the
`q`-expansions of forms of weight `3/2` in Shimura's sense (`ThreeHalvesForm`, tex 9500–9548):
`B` and `Θ_{p}` of character `ψ₁ κ`, `Θ₁` of character `ψ₁`, on `Γ₀(4N)`, where `κ` is the
character `(p/·)` (its values at the odd primes prime to `4Np` are the Legendre symbols
`(p/q)`). The manuscript asserts these facts (tex 9500–9548, 9618–9625, 10336–10366); they are
not printed leaves and are not proved here. Everything downstream of this structure in the lane
is PROVED from it and the shared printed leaves (`KSplit.PacketLB`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.PrintsAnalytic
open ZInQ.Manuscript.RC.Ms2Constituents

section Blocks

variable {ℓ : ℕ} {C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ}

/-- **MANUSCRIPT (tex 9500–9548, 9618–9625, 10336–10366; not formalized).** The blocks `B_{p}`,
`Θ₁`, `Θ_{p}` of the singleton form of the source `G` at `p` (unary modulus `M`) are forms of
weight `3/2` in Shimura's sense with the stated `q`-expansions and characters: `Θ₁` of level
`4N₁` prime to `p` and character `ψ₀` (the unary series omitting `p` has level prime to `p`,
tex 9757–9760); `B_{p}` and `Θ_{p}` of level `4N` with `p ∥ 4N`, `4N₁ ∣ 4N`, and character
`ψ₀ κ` (`ψ₀` raised to level `4N`), where `κ` is the character `(p/·)`: its values at the odd
primes prime to `4Np` are the Legendre symbols `(p/q)`, and on the units congruent to one away
from `p` it is the Legendre symbol modulo `p`. -/
structure HalfIntegralBlocks (G : GenuineEvenSource C hk S) (M p : ℕ) where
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
  expB : HasQExp formB.toFun (Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) p) p)
  expOne : HasQExp formOne.toFun (unaryTheta (fun n : ℕ => G.P.η n) M 1)
  expP : HasQExp formP.toFun (unaryTheta (fun n : ℕ => G.P.η n) M p)

attribute [instance] HalfIntegralBlocks.neN₁

/-- The character `ψ₀` raised to level `4N`. -/
abbrev HalfIntegralBlocks.ψ₁ {G : GenuineEvenSource C hk S} {M p : ℕ}
    (Hd : HalfIntegralBlocks G M p) : DirichletCharacter ℂ (4 * Hd.N) :=
  DirichletCharacter.changeLevel Hd.hN₁ Hd.ψ₀

attribute [instance] HalfIntegralBlocks.neN

end Blocks

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
