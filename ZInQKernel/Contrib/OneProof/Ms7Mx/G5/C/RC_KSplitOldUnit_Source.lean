import ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenPhase
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Source`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.KSplitOldUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even PrintsAnalytic Symbols
/-- Apply the existing (E.11) and minimum theorem to the given old form,
reference and initial sieve (tex 8136–8155, 8193–8199). -/
theorem oldSource_of_phaseNB {ℓ : ℕ} {C : CentralNormalization (Ecurve ℓ)}
    {S₀ B : Finset ℕ} {D₀ : ℕ} (P : EvenPhaseData (Ecurve ℓ) C (-1) S₀ D₀)
    (h₀ : C.Lstar (-(D₀ : ℤ)) ≠ 0) (hB : ∀ p ∈ B, ¬ p ∣ D₀)
    (hW : WaldspurgerCor2) (hE : (Ecurve ℓ).IsElliptic)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist (Ecurve ℓ) h) F)
    (h9 : EvenLowerBound (Ecurve ℓ) C) :
    ∃ O : OldSource C S₀ B D₀, O.phase = P := by
  have h₀' : C.Lstar ((-1 : ℤ) * (D₀ : ℤ)) ≠ 0 := by simpa using h₀
  obtain ⟨r, hc, δ, ⟨d, hd, hdB, hdne, hδ⟩, hlow⟩ :=
    P.minimum_sievedNB hW hE (Or.inr rfl) h₀' hcont h9 B hB
  refine ⟨⟨P, h₀, r, δ, ?_, ⟨d, ⟨hd, hdB⟩, hdne, hδ⟩, ?_⟩, rfl⟩
  · intro m hm
    simpa only [neg_one_mul] using hc m (P.filter_mem m hm.1)
  · exact fun m hm => hlow m hm.1 hm.2

end ZInQ.Manuscript.RC.KSplitOldUnit
