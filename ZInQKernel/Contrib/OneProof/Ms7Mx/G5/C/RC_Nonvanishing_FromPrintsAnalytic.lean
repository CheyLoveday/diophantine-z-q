import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 SignedUnitFilter
namespace FromRC8

open ZInQ.Manuscript.RC
/-- **Hoffstein–Luo**: this lane's leaf from lane RC8's curve form. PROVED. -/
theorem hoffsteinLuo_of_curveNB (h : PrintsAnalytic.HoffsteinLuoCurveM) : HoffsteinLuo := by
  intro A hA hMA S hS _
  refine (h A hA hMA S hS).mono fun d hd => ?_
  obtain ⟨hF, hodd, hω, hk, hL⟩ := hd
  exact ⟨hF, hodd, by rw [← omega_eq]; exact hω, fun p hp => splitsIn_of_kronecker hF (hS p hp)
    (hk p hp), hL⟩

/-- **The twisted sign** (BFH p. 543): this lane's leaf from lane RC8's
`TwistedRootNumberCurveM`. PROVED. -/
theorem bfhTwistSign_of_curveNB (h : PrintsAnalytic.TwistedRootNumberCurveM) (hLS : LevelSupportM) :
    BFHTwistSign := by
  intro A hA hMA w hw D hD hsplit
  obtain ⟨N, hN⟩ := hw
  have hNpos : 0 < N := hN.1
  have hsN : ∀ p : ℕ, p.Prime → p ∣ N → SplitsIn D p :=
    fun p hp hpN => hsplit p hp (hLS A hA hMA N w hN p hp hpN)
  have hcop : IsCoprime D (N : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    have hpD : (p : ℤ) ∣ D := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left _ _)
    have hpN : (p : ℤ) ∣ (N : ℤ) := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_right _ _)
    exact (hsN p hp (Int.natCast_dvd_natCast.mp hpN)).not_dvd hp hpD
  have hkN : PrintsAnalytic.kronecker D N = 1 :=
    PrintsAnalytic.kronecker_eq_one_of_forall_prime_dvd hNpos.ne'
      fun p hp hpN => kronecker_of_splitsIn hp (hsN p hp hpN)
  have := h A hA hMA N w hN D hD hcop
  rw [hkN, mul_one, PrintsAnalytic.kroneckerNegOne, mul_comm w (Int.sign D)] at this
  exact ⟨_, this⟩

end FromRC8

end ZInQ.Manuscript.RC.Nonvanishing
