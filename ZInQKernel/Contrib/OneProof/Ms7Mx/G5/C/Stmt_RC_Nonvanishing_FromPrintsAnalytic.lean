import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic` (statements)

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 SignedUnitFilter
namespace FromRC8

open ZInQ.Manuscript.RC
/-- **The level of a functional equation is the conductor** (GLUE): if `L(A, s)` satisfies the
functional equation of level `N` (lane RC8's `RootNumberAt`), every prime of `N` is a prime at
which the model of `A` is not good. -/
def LevelSupportM : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ZInQ.Manuscript.PoleS12.IsModular A → ∀ (N : ℕ) (w : ℤ),
    PrintsAnalytic.RootNumberAt A N w →
    ∀ p : ℕ, p.Prime → p ∣ N → ¬ GoodAt A p

/-- **Every elliptic curve over `ℚ` has a root number** (GLUE: BCDT Theorem A and Hecke's
functional equation for the newform). -/
def RootNumberExistsM : Prop :=
  ∀ A : WeierstrassCurve ℚ, A.IsElliptic → ZInQ.Manuscript.PoleS12.IsModular A → ∃ w : ℤ, RootNumber A w

end FromRC8

end ZInQ.Manuscript.RC.Nonvanishing
