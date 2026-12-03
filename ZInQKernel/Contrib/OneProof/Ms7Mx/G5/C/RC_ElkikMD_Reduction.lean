import ZInQKernel.Contrib.OneProof.RC.ElkikMD.Reduction
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.ElkikMD.Reduction`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open Complex HeckeRing.GL2
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST
  ZInQ.Contrib.CloudB3RC53.GenusOdd
namespace ZInQ.Manuscript.RC.ElkikMD

/-- The newform supplied by the existing modularity input is at the least level of the
assembly and has the same function as its given `Γ₀` cusp form (tex 1779–1787). -/
theorem curveNewform_eq_assemblyFormNB {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
    [NeZero (newformLevel (Ecurve ℓ))] (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) :
    ∃ g : Newform (newformLevel (Ecurve ℓ)) 2,
      PrintsAnalytic.IsNewformOf (Ecurve ℓ) g ∧
        (⇑f : UpperHalfPlane → ℂ) = ⇑g.toCuspForm := by
  obtain ⟨M, _, g, hg⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM
    (inferInstance : (Ecurve ℓ).IsElliptic)
    (ZInQ.Contrib.RC53Assist.NewformPeriods.isModular_of_newformLevel_pos (NeZero.pos _))
  have hCM : HasCuspFormAtLevel (Ecurve ℓ) M := by
    have hmem : g.toCuspForm ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ) := by
      have h := g.mem_charSpace
      rwa [hg.1] at h
    refine ⟨TauCeti.cuspFormCharSpaceOneEquiv M 2 ⟨g.toCuspForm, hmem⟩, fun n hn => ?_⟩
    rw [TauCeti.coe_cuspFormCharSpaceOneEquiv_apply]
    exact hg.2 n hn
  have hN : 0 < newformLevel (Ecurve ℓ) := NeZero.pos _
  have heq : newformLevel (Ecurve ℓ) = M :=
    le_antisymm (Nat.sInf_le ⟨NeZero.pos M, hCM⟩)
      (Nat.le_of_dvd hN (dvd_of_hasCuspFormAtLevel hg hN ⟨f, hf⟩))
  obtain rfl := heq.symm
  exact ⟨g, hg, coe_eq_of_coeff hg f hf⟩

end ZInQ.Manuscript.RC.ElkikMD
