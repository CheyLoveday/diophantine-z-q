import ZInQKernel.Contrib.OneProof.AddressLeaf.Labels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Hasse_Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate6
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.AddressLeaf.Labels`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.AddressLeaf

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading

/-- **Every prime of a level of `E^{(k)}` lies in `T`** (PROVED from `LevelSupportM`): a level
prime is a prime of bad reduction of `E^{(k)} = E_{kℓ}`, hence divides `6kℓ`. -/
theorem levelPrimes_memNB (hLS : Nonvanishing.FromRC8.LevelSupportM) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    {k : ℤ} (hk : k ≠ 0) (hko : Odd k) {T : Finset ℕ} (hT0 : S0 ℓ ⊆ T)
    (hkT : k.natAbs.primeFactors ⊆ T) (hMod : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) :
    ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ T := by
  intro N w hN p hp hpN
  have hE : (qtwist (Ecurve ℓ) (k : ℚ)).IsElliptic :=
    Nonvanishing.qtwist_isElliptic (Nonvanishing.curve_nat_isElliptic hℓ.1) (by exact_mod_cast hk)
  have hbad := hLS _ hE (hMod.qtwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hk hko)
    N w hN p hp hpN
  by_contra hpT
  apply hbad
  have heq : qtwist (Ecurve ℓ) (k : ℚ) = curve (((k * ℓ : ℤ)) : ℚ) := by
    rw [show qtwist (Ecurve ℓ) (k : ℚ) = Etw ℓ k from rfl, Etw_eq]
    push_cast
    rfl
  rw [heq]
  refine Nonvanishing.goodAt_curve hp fun hd => hpT ?_
  have hd' : p ∣ 6 * (k.natAbs * ℓ) := by
    have := Int.natCast_dvd.mp hd
    simpa [Int.natAbs_mul] using this
  rcases mem_of_dvd_six_mul hℓ.1 hk hp hd' with h | h
  · exact hT0 h
  · exact hkT h

end ZInQ.Manuscript.RC.AddressLeaf
