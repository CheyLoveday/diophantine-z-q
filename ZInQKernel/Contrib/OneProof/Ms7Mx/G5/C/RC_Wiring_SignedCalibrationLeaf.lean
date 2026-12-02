import ZInQKernel.Contrib.OneProof.RC.Wiring.SignedCalibrationLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.SignedCalibrationLeaf`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC

open CategoryTheory NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Contrib.RC53Assist.Calibration ZInQ.Contrib.RC53Assist.CalibrationIntegral
open ZInQ.Contrib.RC53Assist.CalibrationModel
open ZInQ.Manuscript.RC.Wiring (KummerCoordinateBlockLit CalibrationBookProps
  calibrationShape_of_literature diskTie_of_literature isTotallyComplex_quadraticField_of_neg
  not_isSquare_intCast_of_neg)

section Forward

open ZInQ.Contrib.RC53Assist.CalibrationShape ZInQ.Contrib.RC53Assist.InnerLimitArith
/-- **The signed Selmer input from the forward theorems** (tex 4020–4021, `lem:forward-rank`,
tex 1086–1108; the calibration's hypotheses, tex 3988–3991): if `ord_{s=1} L(E^{(h)}, s) = 1` and
`L(E^{(hk)}, 1) ≠ 0` (as `AnalyticRank … 0`), with `ℓ h ≠ 0` and `k ≠ 0`, then BCDT and
Kolyvagin (the blueprint's `Prints`, stated for every elliptic curve over `ℚ`) and the Kummer
sequence in rank one (`KummerCorankOneGlue`) and in rank zero (`kummerCorankZero_holds`) give
`SelmerCorankOneOverKSigned (ℓ h) k`, for `h` of either sign. Kind: PROVED. -/
theorem selmerCorankOneOverKSigned_of_forwardNB (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hK1 : KummerCorankOneGlue)
    {ℓ : ℕ} {h k : ℤ} (hlh : (ℓ : ℚ) * h ≠ 0) (hk : k ≠ 0)
    (hℓo : Odd ℓ) (hho : Odd h) (hko : Odd k)
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    SelmerCorankOneOverKSigned ((ℓ : ℚ) * h) k := by
  have hh0 : h ≠ 0 := fun h0' => hlh (by rw [h0', Int.cast_zero, mul_zero])
  rw [selmerCorankOneOverK_of_ne]
  have hE : (Etw ℓ h).IsElliptic := by
    rw [etw_eq_curve_mul]
    exact curve_isElliptic_of_ne hlh
  have hEk : (Etw ℓ (h * k)).IsElliptic := by
    rw [etw_eq_curve_mul]
    refine curve_isElliptic_of_ne ?_
    rw [Int.cast_mul, ← mul_assoc]
    exact mul_ne_zero hlh (Int.cast_ne_zero.mpr hk)
  obtain ⟨hr1, hs1⟩ := Pr.kolyvagin _ hE (Pr.oddModular.etw hℓo hh0 hho) 1 le_rfl h1
  obtain ⟨hr0, hs0⟩ := Pr.kolyvagin _ hEk (Pr.oddModular.etw hℓo (mul_ne_zero hh0 hk) (Int.odd_mul.mpr ⟨hho, hko⟩)) 0
    (Nat.zero_le 1) h0
  refine ⟨hK1 _ hE (by exact_mod_cast hr1) hs1,
    kummerCorankZero_holds _ hEk (by exact_mod_cast hr0) hs0⟩

/-- **The calibration block's `rank_one` at an address of either sign, from the forward theorems**
(tex 3987–4141, 4006–4021): for `k < 0`, the Kummer data `G` of an address `h` with
`ord_{s=1} L(E^{(h)}, s) = 1` and `L(E^{(hk)}, 1) ≠ 0` (the two analytic hypotheses under which
`CalibrationInputsLit` asks for a model), the coefficient comparison for `E_{ℓh}`, the two Milne
finiteness prints (fields of `CalibrationBookProps`), the places above `2` in the support,
`Prints` and the Kummer sequence in rank one (`KummerCorankOneGlue`; rank zero is PROVED), the
integral central first cohomology has rank one. Kind: PROVED. -/
theorem centralRankOne_of_forward_neNB (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hK1 : KummerCorankOneGlue)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    {k : ℤ} {ℓ : ℕ} {h : ℤ} (hk : k < 0)
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    [(curve ((ℓ : ℚ) * h)).IsElliptic]
    (h2 : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      (2 : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ G.S)
    (I : KummerCoefficientComparisonSigned ((ℓ : ℚ) * h) k G.S
      (arithmeticCentralFullSigned ((ℓ : ℚ) * h) k G (centralCurve_eq_curve_mul G)))
    (hℓo : Odd ℓ) (hho : Odd h) (hko : Odd k)
    (h1 : AnalyticRank (Etw ℓ h) 1) (h0 : AnalyticRank (Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 :=
  centralRankOne_of_arithmetic_ne G (centralCohomologyFinite G hloc hglob h2)
    (not_isSquare_intCast_of_neg hk) I
    (selmerCorankOneOverKSigned_of_forwardNB Pr hK1 (mul_ne_zero_of_genuineKummerData G) hk.ne
      hℓo hho hko h1 h0)

end Forward

end ZInQ.Manuscript.RC
