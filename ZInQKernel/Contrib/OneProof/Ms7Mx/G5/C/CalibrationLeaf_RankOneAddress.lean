import ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_KummerCorankOne
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_SignedCalibrationLeaf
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.CalibrationLeaf

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.RC53Assist.DiskOrders.Limit (levelIncl selmerLevelK)
open ZInQ.Contrib.RC53Assist.Finiteness (cochainFun cochainFun_d continuous_cochainFun)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.CloudB3RC53 (Ecurve AnalyticRank)
open ZInQ.Contrib.CloudB3E2.KcSplit (KcSelOfLocFinite KcLocOfSel kcArithSelmerLevel_of)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget)
attribute [local instance] levTop continuousSMul_lev
/-- **Rank one at an address** (tex 4005–4021), for `K = ℚ(√k)`, `k < 0`: from the two fields of
the finite-level Selmer description for the support of the genuine Kummer data and the central
twist `E_{ℓh}`, the forward theorems and `ord L(E^{(h)}) = 1`, `ord L(E^{(hk)}) = 0`. PROVED. -/
theorem centralRankOne_of_kcNB (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (B : CalibrationBookProps) {k : ℤ} (hk : k < 0)
    {ℓ : ℕ} {h : ℤ} (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hsel : KcSelOfLocFinite k G.S (curve ((ℓ : ℚ) * h)))
    (hloc : KcLocOfSel k G.S (curve ((ℓ : ℚ) * h)))
    (hℓo : Odd ℓ) (hho : Odd h) (hko : Odd k)
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 := by
  have : (curve ((ℓ : ℚ) * h)).IsElliptic :=
    curve_isElliptic_of_ne (mul_ne_zero_of_genuineKummerData G)
  exact centralRankOne_of_forward_ne_mwNB Pr B.milneLocalFiniteness B.milneGlobalFiniteness hk G
    (h2_of_genuine G)
    (kcKummerCoefficientComparisonSigned _ k G.S _ hk G.hSfin (h2_of_genuine G)
      (kcArithSelmerLevel_of k G.S _ hsel hloc)) hℓo hho hko h1 h0

/-- **Rank one at an address from Milne I.3.8, the reading of Milne I.6.5 and the two place
dictionaries** (tex 4005–4021), with the forward theorems and the analytic ranks. PROVED. -/
theorem centralRankOne_of_printsNB (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (B : CalibrationBookProps) {k : ℤ} (hk : k < 0)
    {ℓ : ℕ} {h : ℤ} (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((3 * h * ℓ : ℤ) : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ G.S)
    (P : MilneADT_I_3_8_GoodReduction)
    (hD : KcPlaceDictionary k G.S (curve ((ℓ : ℚ) * h)))
    (hR : MilneADT_I_6_5_FixedLevelReading k G.S (curve ((ℓ : ℚ) * h)))
    (hDS : KcPlaceDictionaryS k G.S (curve ((ℓ : ℚ) * h)))
    (hℓo : Odd ℓ) (hho : Odd h) (hko : Odd k)
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 :=
  centralRankOne_of_kcNB Pr B hk G
    (kcSelOfLocFinite_of_print k G.S _ P hD (goodReduction_outside_support G hS))
    (kcLocOfSel_of_reading k G.S _ hR hDS) hℓo hho hko h1 h0

end ZInQ.Manuscript.RC.CalibrationLeaf
