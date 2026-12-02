import ZInQKernel.Contrib.OneProof.Ms3OddAppF.F5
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.OddStagedLeaf_OddSign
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms3OddAppF.F5`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Manuscript.RC.ThetaBound
section Visibility

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
  {Lat : PeriodPair} {κ : ℂ} {hstar : ℤ}
/-- **(O.8), visibility form, for `c · λ_θ(D)`** (PROVED; tex 9407–9444): at a prepared `D` of
odd sign, `v₂(c · λ_θ(D)) < M_θ` implies that `D` is a simple zero and
`j_gen(D) ≤ v₂(c · λ_θ(D))` (constant `C_det = 0`). If `D` were not a simple zero, the torsion
clause `lamOf_torsionNB` gives `2^{M_θ} ∣ λ_θ(D)`; at a simple zero the native-index bound
`lamOf_native_bound` gives `2^{min(M_θ, j_gen(D))} ∣ λ_θ(D)`. -/
theorem vis_lamNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat)
    (hκ : IsParamScale (newformLevel E) f Lat κ) (hgp : GenusPartner E hstar)
    (Mθ : ℕ → ℕ) {L : ℕ}
    (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (ev : Visibility.StageKummer E f Lat κ hstar Mθ)
    (hL : Visibility.MultiplierKillsNativeTorsion E f Lat κ hstar L) {Dd : ℤ}
    (hprep : Prepared E hstar Dd) (hsign : RootNumber (qtwist E Dd) (-1)) (θ : ℕ) (c : ℤ)
    (hlt : vZ (c * Visibility.lamOf Mθ L selG ev θ Dd) < (Mθ θ : WithTop ℤ)) :
    AnalyticRank (qtwist E Dd) 1 ∧
      ((jgenOf E f Lat κ hstar selG Dd : ℤ) : WithTop ℤ) ≤
        vZ (c * Visibility.lamOf Mθ L selG ev θ Dd) := by
  by_cases hz : AnalyticRank (qtwist E Dd) 1
  · refine ⟨hz, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, jgenOf E f Lat κ hstar selG Dd = (j : ℤ) :=
      ⟨(jgenOf E f Lat κ hstar selG Dd).toNat,
        (Int.toNat_of_nonneg (jgenOf_nonneg selG Dd)).symm⟩
    by_cases hjM : j ≤ Mθ θ
    · have hd := Visibility.lamOf_native_bound Mθ selG ev hL θ Dd j hjM (by rw [hj])
      rw [hj]
      exact le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
    · exfalso
      have hd := Visibility.lamOf_native_bound Mθ selG ev hL θ Dd (Mθ θ) le_rfl
        (by rw [hj]; exact_mod_cast (Nat.le_of_not_le hjM))
      have h1 := le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
      rw [natCast_withTop] at h1
      exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)
  · exfalso
    have hd := Visibility.lamOf_torsionNB P hArtin hf hLat hNC hκ hgp Mθ selG ev hL hprep hsign hz θ
    have h1 := le_vZ_of_dvd (Dvd.dvd.mul_left hd c)
    rw [natCast_withTop] at h1
    exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl _)

end Visibility

end ZInQ.Contrib.OneProof.Ms3OddAppF
