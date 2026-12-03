import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.HoffsteinLuo` (statements)

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.PrintsAnalytic

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 HeckeRing.GL2 Complex
/-- **Hoffstein–Luo for an elliptic curve** (PRINT, composite: the form used at tex L1985–1991 and
App G L9995–10027, over the shared vocabulary `qtwist`, `AnalyticRank`). For every elliptic curve
`A/ℚ` and every finite set `S` of primes there are infinitely many odd fundamental discriminants
`d` with `ω(d) ≤ 4`, `χ_d(p) = 1` for every `p ∈ S`, and `ord_{s=1} L(A^{(d)}, s) = 0`, i.e.
`L(A^{(d)}, 1) ≠ 0`. This is `HoffsteinLuoTheorem` applied to the newform of `A` (modularity,
`ModularNewform`), with `L(s, f, χ_d) = L(A^{(d)}, s)` for `d` prime to the level (`TwistDictionary`,
GLUE; the print's `d` are prime to the level) and the convention `Re s > 3/2`
(`HasseConvergence`, GLUE); `Bridges.lean` proves `hoffsteinLuoCurve_ofNB` from these. No hypothesis
on `S` is needed: the print's `d` are always prime to the level. -/
def HoffsteinLuoCurveM : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ZInQ.Manuscript.PoleS12.IsModular A → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime) →
    {d : ℤ | IsFundamentalDiscriminant d ∧ Odd d ∧ omega d ≤ 4 ∧
      (∀ p ∈ S, kronecker d p = 1) ∧ AnalyticRank (qtwist A d) 0}.Infinite

/-- **The twisted functional equation for an elliptic curve** (PRINT, composite: display (1) of
Hoffstein–Luo p. 435 and BFH p. 543 for the newform of `A`, with `TwistDictionary`). If `L(A, s)`
has the functional equation of level `N` and sign `w`, and `D` is a fundamental discriminant prime
to `N`, then `L(A^{(D)}, s)` has the functional equation of level `D²N` and sign
`w χ_D(-N) = w · sgn(D) · χ_D(N)`. Used at App G L10025 ("The functional equation forces
`d > 0`"), through `pos_of_twistedRootNumber`. -/
def TwistedRootNumberCurveM : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ZInQ.Manuscript.PoleS12.IsModular A → ∀ (N : ℕ) (w : ℤ),
    RootNumberAt A N w →
    ∀ D : ℤ, IsFundamentalDiscriminant D → IsCoprime D (N : ℤ) →
      RootNumberAt (qtwist A D) (D.natAbs ^ 2 * N) (w * (kroneckerNegOne D * kronecker D N))

end ZInQ.Manuscript.RC.PrintsAnalytic
