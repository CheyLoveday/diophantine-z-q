import ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.CalibrationLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Wiring (CalibrationTarget CalibrationInputsH)
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open WeierstrassCurve
/-- **The primes of `3ℓ` divide the level of `E_ℓ`** (`ℓ` admissible), from `ModularNewform`.
PROVED. -/
theorem prime_dvd_newformLevelNB (hMN : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ) : p ∣ CST.newformLevel (Ecurve ℓ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hadm.1
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq p
  by_contra h
  exact not_goodAt_Ecurve hadm hp hpℓ v hv
    (GenusOdd.goodReductionOffLevel_of_modularNewformNB hMN (Ecurve ℓ) v (by rw [hv]; exact h))

/-- **The primes of `3ℓ` divide `2N`.** PROVED. -/
theorem prime_dvd_two_mul_newformLevelNB (hMN : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ) : p ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  (prime_dvd_newformLevelNB hMN hadm hp hpℓ).trans (dvd_mul_left _ _)

/-- **The hypothesis `hN` of the calibration leaf**, for `ℓ` admissible, from `ModularNewform`.
PROVED. -/
theorem primes_three_ell_dvd_two_newformLevelNB (hMN : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  fun _ hq hqℓ => prime_dvd_two_mul_newformLevelNB hMN hadm hq hqℓ

end ZInQ.Manuscript.RC.CalibrationLeaf
