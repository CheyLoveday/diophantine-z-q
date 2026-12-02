import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LstarBridge` (statements)

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open NumberField
namespace ZInQ.Contrib.CloudB3RC53.GenusOdd

open ZInQ.Contrib.CloudB3RC53.CST
/-- `L'` is a normalized central value at negative arguments for some nonzero period `Ω'`. -/
def LstarScaledOdd (E : WeierstrassCurve ℚ) (L' : ℤ → ℚ) : Prop :=
  ∃ Ω' : ℝ, Ω' ≠ 0 ∧ ∀ d : ℤ, d < 0 → Odd d →
    ((L' d : ℚ) : ℂ) = ((Real.sqrt |(d : ℝ)| : ℝ) : ℂ) * Lval (qtwist E d) / ((Ω' : ℝ) : ℂ)

end ZInQ.Contrib.CloudB3RC53.GenusOdd
