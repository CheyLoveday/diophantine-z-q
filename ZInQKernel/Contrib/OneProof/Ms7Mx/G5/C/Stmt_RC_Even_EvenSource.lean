import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Even.EvenSource` (statements)

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Module Submodule
attribute [local instance] Nat.fact_prime_two

  CentralLengthInput.m₂ CentralLengthInput.g₃ CentralLengthInput.m₃ CentralLengthInput.gl
  CentralLengthInput.ml CentralLengthInput.gR CentralLengthInput.mR CentralLengthInput.g₅
  CentralLengthInput.m₅ CentralLengthInput.gM CentralLengthInput.mM CentralLengthInput.gH
  CentralLengthInput.mH CentralLengthInput.gT CentralLengthInput.mT CentralLengthInput.gP
  CentralLengthInput.mP CentralLengthInput.gH2 CentralLengthInput.mH2
/-- **The forward rank-zero theorem for the twists** (`lem:forward-rank`, tex 1086–1108; PRINT:
Kato, Astérisque 295, Cor. 14.3, with BCDT — lane RC9's `forward_rank_zero`):
`L(E^{(h)}, 1) ≠ 0` gives Selmer corank zero (and finite `Ш`). -/
def ForwardRankZeroOdd (E : WeierstrassCurve ℚ) : Prop :=
  ∀ h : ℤ, h ≠ 0 → Odd h → AnalyticRank (qtwist E h) 0 → CorankZero E h

end ZInQ.Manuscript.RC.Even
