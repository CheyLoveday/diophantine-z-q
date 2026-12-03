import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.AuxInputs.Source`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.AuxInputs

open ZInQ.Manuscript AddressGenuine PrintsAnalytic Symbols Wiring ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
theorem lstarTarget_of_normalizationNB {ℓ : ℕ} {W : WData ℓ}
    {L : CentralNormalization (Ecurve ℓ)} (hL : L.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : HasseConvergence) : LstarTargetOdd W.toRCData := by
  let _ : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.1.ne')
  intro d hd hdo
  rw [← hL]
  exact GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNB hH L
    (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) hd hdo

theorem prepared_hasReferenceNB {ℓ : ℕ} (W : WData ℓ) (hS : SupportSpec W)
    (hL : LstarTargetOdd W.toRCData) {τ : SqClass (conductor W.S)}
    (ht : PreparedType W (evenTypes W.S hS.1) τ) : HasReference W τ := by
  obtain ⟨d, hd, _, hsf, hdS, hrank, ht⟩ := ht
  have hc : d.natAbs.Coprime (conductor W.S) :=
    (coprime_conductor hS.1 hS.2.1 _).2 (fun p hp hpd => hdS p hp (Int.natCast_dvd.mpr hpd))
  have hsfN := Int.squarefree_natAbs.mpr hsf
  have htype := total_of_good_primes hS.1 _ (good_primeFactors hS.1 hc)
  rw [Nat.prod_primeFactors_of_squarefree hsfN, ht] at htype
  have habs : (d.natAbs : ℤ) = -d := by
    rw [← Int.natAbs_neg]
    exact Int.natAbs_of_nonneg (by omega)
  have hsign : -(d.natAbs : ℤ) = d := by rw [habs, neg_neg]
  exact ⟨d.natAbs, ⟨Int.natAbs_pos.mpr hd.ne, hsfN, hc, htype.symm⟩,
    by rw [hsign]; exact (hL _ hd.ne (Int.odd_iff.mpr (by have := hdS 2 hS.2.1; omega))).2 hrank⟩

end ZInQ.Manuscript.RC.AuxInputs
