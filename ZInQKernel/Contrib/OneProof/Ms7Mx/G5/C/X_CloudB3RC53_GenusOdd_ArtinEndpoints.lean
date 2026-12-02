import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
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
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.GenusOdd.ArtinEndpoints`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open NumberField
namespace ZInQ.Contrib.CloudB3RC53.GenusOdd

open ZInQ.Contrib.CloudB3RC53.CST
/-- **(3.4) at every `(h, k')` at the genuine objects** (PROVED from `Prints` and
`ArtinFactorization`): for any selections of genus and ring-class data defined wherever `h` is a
prepared simple zero and `k'` a companion, with `C_per = 0`. -/
theorem gzEveryCompanion_of_artinNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E)
    (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {Lat : PeriodPair} (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat) {κ : ℂ}
    (hκ : IsParamScale (newformLevel E) f Lat κ) {hstar : ℤ} (hgp : GenusPartner E hstar)
    (hElkikMD : ∃ q : ℚ, (q : ℂ) = Lstar E Lat hstar)
    (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (selR : (h k : ℤ) → Option (HeegnerDatum E f Lat κ k h.natAbs h))
    (hselG : ∀ h, Prepared E hstar h → AnalyticRank (qtwist E h) 1 → (selG h).isSome)
    (hselR : ∀ h k', Prepared E hstar h → AnalyticRank (qtwist E h) 1 →
      Companion E Lat hstar h k' → (selR h k').isSome) :
    GzEveryCompanion (Prepared E hstar) (fun h => AnalyticRank (qtwist E h) 1) (LstarQ E Lat)
      (jgenOf E f Lat κ hstar selG) (jrcOf E f Lat κ selR) hstar (Companion E Lat hstar) 0 := by
  intro h k' hp hz hk
  obtain ⟨datG, hdG⟩ := Option.isSome_iff_exists.mp (hselG h hp hz)
  obtain ⟨datR, hdR⟩ := Option.isSome_iff_exists.mp (hselR h k' hp hz hk)
  obtain ⟨-, -, ε, hε, heq⟩ := core34'NB P hArtin hEM h₁ h₃ hf hLat hNC hκ hgp hElkikMD hp hz hk datG datR
  refine ⟨ε, hε, ?_⟩
  simp only [jgenOf, jrcOf, hdG, hdR]
  rw [heq]
  ring

/-- **(3.4) at every rough companion for a scaled `L_*`** (PROVED from `Prints` and
`ArtinFactorization`): `gzEveryCompanion_of_RC19` with `LstarQ` replaced by any `L'` satisfying
`LstarScaledOdd`, e.g. `Even.CentralNormalization.Lstar`; `C_per = 0`. -/
theorem gzEveryCompanion_of_scaled_artinNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization) {E : WeierstrassCurve ℚ}
    [E.IsElliptic] (hEM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddTwistModular E) (h₁ : E.a₁ = 0)
    (h₃ : E.a₃ = 0)
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) : Subgroup (GL (Fin 2) ℝ)) 2}
    (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    {Lat : PeriodPair} (hLat : IsLatticeOf E Lat) (hNC : IsNonCMLattice Lat) {κ : ℂ}
    (hκ : IsParamScale (newformLevel E) f Lat κ) {hstar : ℤ} (hgp : GenusPartner E hstar)
    (hElkikMD : ∃ q : ℚ, (q : ℂ) = Lstar E Lat hstar)
    (selG : (h : ℤ) → Option (HeegnerDatum E f Lat κ (h * hstar) 1 hstar))
    (selR : (h k : ℤ) → Option (HeegnerDatum E f Lat κ k h.natAbs h))
    (hselG : ∀ h, Prepared E hstar h → AnalyticRank (qtwist E h) 1 → (selG h).isSome)
    (hselR : ∀ h k', Prepared E hstar h → AnalyticRank (qtwist E h) 1 →
      Companion E Lat hstar h k' → (selR h k').isSome)
    {L' : ℤ → ℚ} (hL' : LstarScaledOdd E L') :
    GzEveryCompanion (Prepared E hstar) (fun h => AnalyticRank (qtwist E h) 1) L'
      (jgenOf E f Lat κ hstar selG) (jrcOf E f Lat κ selR) hstar (Companion E Lat hstar) 0 := by
  intro h k' hp hz hk
  obtain ⟨ε, hε, heq⟩ := gzEveryCompanion_of_artinNB P hArtin hEM h₁ h₃ hf hLat hNC hκ hgp hElkikMD selG
    selR hselG hselR h k' hp hz hk
  refine ⟨ε, hε, ?_⟩
  have hLa : Lstar E Lat (h * k') ≠ 0 := hk.2.2.2.2.2
  have hb0 : hstar ≠ 0 := hgp.1.ne
  have hLb : Lstar E Lat hstar ≠ 0 :=
    Lstar_ne_zero_of (omegaMinus_ne_zero_of hLa) hb0
      (Lval_ne_zero_of_analyticRank_zero hgp.2.2.2.2.2)
  have ha : h * k' < 0 := mul_neg_of_pos_of_neg hp.1 hk.1
  have hao : Odd (h * k') := (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_prepared hp).mul
    (Int.odd_iff.mpr (by have := hk.2.1; omega))
  have hbo : Odd hstar := Int.odd_iff.mpr (by have := hgp.2.1; omega)
  rw [heq, (padicValRat_diff_of_scaledNB hL' ha hgp.1 hao hbo hLa hLb hElkikMD).1]

end ZInQ.Contrib.CloudB3RC53.GenusOdd
