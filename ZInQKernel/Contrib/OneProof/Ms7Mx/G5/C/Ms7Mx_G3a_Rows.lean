import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.G3a

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2
open ZInQ.Contrib.RC53Assist.NewformGlueG0
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
open ZInQ.Contrib.RC53Assist.NewformPeriods
open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.ModularWeil
open ZInQ.Manuscript.PoleS12
/-- **Modularity in newform form from Theorem A and the narrowed row 6** (PROVED; as
`PrintsAnalytic.modularNewform_of_printedNB`). -/
theorem modularNewform_of_matchingNB (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hR : ShimuraMatchingRational)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ) :
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd :=
  ZInQ.Manuscript.RC.PrintsAnalytic.modularNewform_of_bcdt_liCarayolNB hB
    (liCarayolNewformOfModular_of_matching hR hC hF)

/-- **The form, the lattice and a rational scale of `E_ℓ`** (PROVED; the proof of
`Gz34Instance.curve_scaleNB` with `NewformPeriodsRational` at `E_ℓ` only). -/
theorem curve_scaleAtNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hper : NewformPeriodsAt (Ecurve ℓ)) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
          Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℚ),
      (∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) ∧
      IsLatticeOf (Ecurve ℓ) Lat ∧ IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ) := by
  obtain ⟨-, f, hf⟩ := ZInQ.Manuscript.RC.Gz34Instance.curve_formNB P hℓ
  obtain ⟨Lat, hLat⟩ := ZInQ.Manuscript.RC.Gz34Instance.curve_lattice hℓ.1
  obtain ⟨κ, hκ⟩ := hper (ZInQ.Manuscript.RC.Gz34Instance.curve_elliptic hℓ.1) f hf Lat hLat
  exact ⟨f, Lat, κ, hf, hLat, hκ⟩

/-- **The scale of `E_ℓ` from the narrowed rows** (PROVED): the some-level statement at `E_ℓ`
(narrowed row 9, Faltings' isogeny row, the G0 glue from the narrowed row 6, G1 and G2 PROVED),
then `curve_scaleAtNB`. -/
theorem curve_scale_of_rowsNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hR6 : ShimuraMatchingRational)
    (hR9 : ShimuraThm1AtCurve) (hF1 : Faltings1983Kor2EllipticQ)
    (hC : Carayol1986RationalNewformEulerFactors) (hF : Faltings1983EulerFactorRigidityQ)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
          Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℚ),
      (∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) ∧
      IsLatticeOf (Ecurve ℓ) Lat ∧ IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ) :=
  curve_scaleAtNB P hℓ (newformPeriodsAt_of_someLevelAt (someLevelAt_curve hR9 hF1
    (newformOfModularCurveGlue_of_matching hR6 hC hF)
    ZInQ.Contrib.RC53Assist.NewformPeriodsG1.parametrizationPeriodsGlue_holds
    ZInQ.Contrib.RC53Assist.NewformGlues.isogenyLatticeGlue_proved hℓ.1))

end ZInQ.Contrib.OneProof.Ms7Mx.G3a
