import ZInQKernel.Contrib.OneProof.RC.Wiring.GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Adapters
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.GenusOdd34`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- Every twist of an elliptic curve has an entire continuation of its `L`-series, from the root
numbers (PROVED). -/
theorem cont_of_rootNumberExistsNB (hRN : Nonvanishing.FromRC8.RootNumberExistsM)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) (hME : ZInQ.Manuscript.PoleS12.IsModular E) :
    ∃ F, IsLContinuation E F := by
  obtain ⟨w, N, -, F, hF, -⟩ := hRN E hE hME
  exact ⟨F, hF⟩

/-- The interface's `L_*` is a rescaled `√|d| L(E^{(d)},1)` at negative arguments (PROVED: batch 3's
`lstarScaled_of_centralNormalizationNB`, the continuations from the root numbers). -/
theorem lstarScaled_of_instanceNB {ℓ : ℕ} {W : WData ℓ}
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (I : GenusOddInstance W)
    (hMod : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    LstarScaledOdd (Ecurve ℓ) W.Lstar := by
  have := I.hE
  rw [← I.hN]
  refine lstarScaled_of_centralNormalizationNB I.N fun d hd hdo => ?_
  exact cont_of_rootNumberExistsNB hRN
    (PrintsAnalytic.qtwist_isElliptic (E := Ecurve ℓ) (by exact_mod_cast hd.ne))
    (hMod.qtwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm) hd.ne hdo)

/-- **(3.4) with one period constant (`C_per = 0`)** from GenusOdd (PROVED from
`gzEveryCompanion_of_scaled_artinNB`). The final `k` is a companion of every prepared simple zero `h` with
`L_*(hk) ≠ 0` whose primes are outside the support with `(k/q) = 1`: at the primes of `2N` by the
recorded squares, at the primes of `h` by `(k/q) = 1` (`h` is odd, being `≡ 1 (mod 8)`). -/
theorem gz34Target_of_genusOddNB {ℓ : ℕ} {W : WData ℓ} (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (I : GenusOddInstance W)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) : Gz34Target W := by
  have := I.hE
  have hsc := lstarScaled_of_instanceNB (hadm := hadm) hRN I P.oddModular
  obtain ⟨q, hq0, hq⟩ := I.hElkikMD
  have hΩ0 : omegaMinus I.Lat ≠ 0 :=
    omegaMinus_ne_zero_of (E := Ecurve ℓ) (a := W.hstar) (by rw [← hq]; exact_mod_cast hq0)
  have hall := gzEveryCompanion_of_scaled_artinNB P hArtin (E := Ecurve ℓ)
    (P.oddModular.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm)) rfl rfl I.hf
    I.hLat I.hNC I.hκ I.hgp ⟨q, hq⟩ I.selG I.selR I.hselG I.hselR hsc
  refine ⟨0, fun h k' hp hz hk => ?_, fun h hp hz hLk hq => ?_⟩
  · obtain ⟨ε, hε, heq⟩ := hall h k' (I.hprep h hp) hz (I.hcomp h k' hp hk)
    refine ⟨ε, hε, ?_⟩
    rw [I.hjg, I.hjr]
    exact heq
  · have hP := I.hprep h hp
    have hneg : h * W.kfin < 0 := mul_neg_of_pos_of_neg hP.1 I.hk0
    -- `L_*(hk) ≠ 0` for GenusOdd's `L_*`
    obtain ⟨Ω', -, hrel⟩ := hsc
    have hLv : Lval (qtwist (Ecurve ℓ) (((h * W.kfin : ℤ)) : ℚ)) ≠ 0 := by
      intro h0
      apply hLk
      have := hrel (h * W.kfin) hneg
        ((ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_prepared hP).mul
          (Int.odd_iff.mpr (by have := I.hk4; omega)))
      rw [h0, mul_zero, zero_div] at this
      exact_mod_cast this
    have hLC : Lstar (Ecurve ℓ) I.Lat (h * W.kfin) ≠ 0 := Lstar_ne_zero_of hΩ0 hneg.ne hLv
    have h2N2 : 2 ∣ 2 * newformLevel (Ecurve ℓ) := dvd_mul_right 2 _
    have hh2 : ¬ (2 : ℤ) ∣ h := (hP.2.2.1 2 Nat.prime_two h2N2).1
    have hcompk : Companion (Ecurve ℓ) I.Lat W.hstar h W.kfin := by
      refine ⟨I.hk0, I.hk4, I.hksq, fun p hp' hpd => ?_, I.hkcop, hLC⟩
      have hpd' : (p : ℤ) ∣ ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) * h := by
        exact_mod_cast hpd
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp')).dvd_mul.mp hpd' with h1 | h1
      · exact I.hk2N p hp' (Int.natCast_dvd_natCast.mp h1)
      · have hp2 : p ≠ 2 := by
          rintro rfl
          exact hh2 (by exact_mod_cast h1)
        exact squareAt_of_jacobiSym hp' hp2 (hq p hp' h1).2
    obtain ⟨ε, hε, heq⟩ := hall h W.kfin hP hz hcompk
    refine ⟨ε, hε, ?_⟩
    rw [I.hjg, I.hjr]
    exact heq

end ZInQ.Manuscript.RC.Wiring
