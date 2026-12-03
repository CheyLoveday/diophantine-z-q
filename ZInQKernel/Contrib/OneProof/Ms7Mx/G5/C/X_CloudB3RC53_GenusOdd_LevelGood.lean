import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.RC53Assist.NewformPeriods.Transport

/-!
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LevelGood`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm
namespace ZInQ.Contrib.CloudB3RC53.GenusOdd

open ZInQ.Contrib.CloudB3RC53.CST ZInQ.Manuscript.RC.PrintsAnalytic HeckeRing.GL2
/-- **`GoodReductionOffLevel` from `ModularNewform`** (PROVED): the printed leaf
`ModularNewform` (BCDT Theorem A, newform form) implies that `E` has good reduction at every prime
not dividing `newformLevel E`. -/
theorem goodReductionOffLevel_of_modularNewformNB (hMN : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) : GoodReductionOffLevel := by
  intro E hE v hv
  by_cases hpos : 0 < newformLevel E
  · obtain ⟨N, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hMN hE
      (ZInQ.Contrib.RC53Assist.NewformPeriods.isModular_of_newformLevel_pos hpos)
    by_cases hne : {M : ℕ | 0 < M ∧ HasCuspFormAtLevel E M}.Nonempty
    · have hmem := Nat.sInf_mem hne
      have hdvd : N ∣ newformLevel E := dvd_of_hasCuspFormAtLevel hf hmem.1 hmem.2
      exact ZInQ.Manuscript.RC.TwistDictionary.hasGoodReduction_of_isNewformOf hf v
        (fun h => hv (h.trans hdvd))
    · exfalso
      apply hv
      have : newformLevel E = 0 := by
        rw [newformLevel, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
      rw [this]
      exact dvd_zero _
  · exfalso
    apply hv
    have : newformLevel E = 0 := by omega
    rw [this]
    exact dvd_zero _

end ZInQ.Contrib.CloudB3RC53.GenusOdd
