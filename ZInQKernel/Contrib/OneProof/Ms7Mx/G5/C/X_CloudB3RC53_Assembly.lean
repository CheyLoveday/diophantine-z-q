import ZInQKernel.Contrib.CloudB3RC53.Assembly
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

/-!
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.Assembly`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.CloudB3RC53

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower
/-- **Root number `-1`** from Dokchitser–Dokchitser Theorem 1.8 (tex L1792–1796). -/
theorem rootNumberNode_proofNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) : RootNumberNode := by
  intro ℓ hadm hSel
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hadm.1.ne'
  have hE := PoleRC.curve_isElliptic hℓ0
  have h2 : 1 < Nat.card (nsmulAddMonoidHom 2 :
      (Ecurve ℓ).toAffine.Point →+ (Ecurve ℓ).toAffine.Point).ker := by
    rw [PoleRC.card_ker_two_nsmul_eq_four_M hℓ0]; norm_num
  simpa using P.dd (Ecurve ℓ) hE h2 1 hSel

/-- **Theorem 5.3 (`hyp:RC`) from the printed leaves and the two open nodes**, following the
manuscript's top-level argument (tex L1792–1796, L2584–2603, L5647–5739). (`BranchPackageNode`
is equivalent to Theorem 5.3 given `Prints`; it is discharged by
`RC.Wiring.branchPackageNode_of_leaves`, and the reduction is
`RC.Wiring.restrictedConverseGenuine_of_leaves`.) -/
theorem restrictedConverseGenuine_of_nodesNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hBr : BranchPackageNode)
    (hMA : MissingAddressNode) : RestrictedConverseGenuine := by
  intro ℓ hℓ hsf hmod hSel
  have hadm : Adm ℓ := ⟨hℓ, hsf, hmod⟩
  rcases hBr ℓ hadm hSel with h | hpkg
  · exact h
  obtain ⟨pkg⟩ := hpkg
  by_contra hnot
  have hRN := rootNumberNode_proofNB P ℓ hadm hSel
  have hP : ProductOrderGeTwo (Ecurve ℓ) pkg.k := by
    by_contra hP
    exact hnot (finalRankDeductionNode_proof _ _ hRN pkg.hk hP)
  set M := pkg.B + 2 * pkg.cdet + 1 with hM
  have h1 : pkg.cdet < M := by omega
  have h2 : pkg.B + 2 * pkg.cdet < M := by omega
  set b := max pkg.b0 ((pkg.LT M + 2) * (2 ^ M - 1) + 1) with hb
  have h3 : (pkg.LT M + 2) * (2 ^ M - 1) < b := by omega
  have h4 : pkg.b0 ≤ b := le_max_left _ _
  obtain ⟨C, c, hc, hCl, hPole, hBase, hUB, hBZ⟩ := pkg.coord M b h1 h2 h3 h4
  obtain ⟨x, hx0, hx⟩ := hMA _ M (pkg.LT M) pkg.B pkg.cdet c C h1 h2 h3 hc hCl hPole hBase
  rw [hBZ hP, sub_zero] at hx
  have hlow := hUB x hx0
  have hlt : (2 : ℝ) ^ (-((M : ℤ) - 2 * c)) < (2 : ℝ) ^ (-(pkg.B : ℤ)) :=
    zpow_lt_zpow_right₀ one_lt_two (by omega)
  linarith

end ZInQ.Contrib.CloudB3RC53
