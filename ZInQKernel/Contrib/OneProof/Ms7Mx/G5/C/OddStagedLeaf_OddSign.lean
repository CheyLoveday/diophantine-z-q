import ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_G3a_Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
/-- Modularity in newform form from BCDT and the three print fields (the term of the leaves'
`modularNewform`). -/
theorem modularNewform_of_fieldsNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matchingNB P.oddModular shim car fal

/-- BFH's twist sign from BCDT and the three print fields (the term of the leaves'
`twistSign`). -/
theorem bfhTwistSign_of_fieldsNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    BFHTwistSign :=
  FromRC8.bfhTwistSign_of_curveNB
    (TwistDictionary.twistedRootNumberCurve_of_printNB
      PrintsAnalytic.twistedFunctionalEquation_proved (modularNewform_of_fieldsNB P shim car fal)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewformNB (modularNewform_of_fieldsNB P shim car fal))

/-- **The odd sign at a prepared parameter** (PROVED from the twist sign, BCDT and `w(E_ℓ) = −1`):
`E_ℓ^{(D)}` has root number `−1`. -/
theorem rootNumber_Etw_of_positivePreparedNB (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {S : Finset ℕ} (hbase : S0 ℓ ⊆ S) {D : ℤ}
    (hD : positivePrepared S D) : RootNumber (Etw ℓ D) (-1) := by
  by_cases h1 : D = 1
  · subst h1
    rw [Etw_one]
    exact hw
  have h2 : 2 ∈ S := hbase (by simp [S0])
  have hE := curve_nat_isElliptic hℓ.1
  have htw := hTS (Ecurve ℓ) hE (hBCDT.adm hℓ) (-1) hw D
    (isFundamentalDiscriminant_of_positivePrepared h2 hD h1)
    (splitsIn_bad_of_positivePrepared hℓ.1 hbase hD)
  rw [Int.sign_eq_one_of_pos hD.1, one_mul] at htw
  exact htw

/-- **`AdmissibleOddSign` for admissible parameters in a prepared filter** (PROVED). -/
theorem admissibleOddSign_of_positivePreparedNB (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {D : RCData ℓ} {S : Finset ℕ} (hbase : S0 ℓ ⊆ S)
    (hadm : ∀ θ Dd, D.admissible θ Dd → positivePrepared S Dd) :
    Visibility.AdmissibleOddSign D := fun θ Dd hD =>
  rootNumber_Etw_of_positivePreparedNB hTS hBCDT hℓ hw hbase (hadm θ Dd hD)

end ZInQ.Manuscript.RC.OddStagedLeaf
