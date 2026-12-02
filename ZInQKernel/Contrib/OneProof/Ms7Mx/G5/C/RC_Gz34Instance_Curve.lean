import ZInQKernel.Contrib.OneProof.RC.Gz34Instance.Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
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
import ZInQKernel.Contrib.RC53Assist.NewformPeriods.Transport

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Gz34Instance.Curve`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
namespace ZInQ.Manuscript.RC.Gz34Instance

/-- BCDT supplies the cusp form with all the required coefficients at the
positive least level, the level used by the existing height formula. -/
theorem curve_formNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    0 < newformLevel (Ecurve ℓ) ∧ HasCuspFormAtLevel (Ecurve ℓ) (newformLevel (Ecurve ℓ)) :=
  ModularWeil.exists_form_at_newformLevel _ (P.oddModular.adm hℓ)

/-- All level primes of the actual curve lie in the base support. At
a prime of the newform level the coefficient of `p²` is the square of
that of `p`, which is impossible at a good prime. -/
theorem curve_level_supportNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (p : ℕ) (hp : p.Prime) (hpN : p ∣ 2 * newformLevel (Ecurve ℓ)) :
    p ∈ S0 ℓ := by
  rcases hp.dvd_mul.mp hpN with h2 | hpN
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2]
    simp [S0]
  obtain ⟨hpos, hC⟩ := curve_formNB P hℓ
  obtain ⟨M, _, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM
    (curve_elliptic hℓ.1) (ZInQ.Contrib.RC53Assist.NewformPeriods.isModular_of_newformLevel_pos hpos)
  have hC' : HasCuspFormAtLevel (Ecurve ℓ) M := by
    have hmem : f.toCuspForm ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ) := by
      have h := f.mem_charSpace
      rwa [hf.1] at h
    refine ⟨TauCeti.cuspFormCharSpaceOneEquiv M 2 ⟨f.toCuspForm, hmem⟩, fun n hn => ?_⟩
    rw [TauCeti.coe_cuspFormCharSpaceOneEquiv_apply]
    exact hf.2 n hn
  have heq : newformLevel (Ecurve ℓ) = M :=
    le_antisymm (Nat.sInf_le ⟨NeZero.pos M, hC'⟩)
      (Nat.le_of_dvd hpos (dvd_of_hasCuspFormAtLevel hf hpos hC))
  have hrec := GlueSweep.Ana.newform_coeff_prime_sq_of_dvd f hp (by rw [← heq]; exact hpN)
  rw [hf.2 _ (pow_pos hp.pos 2), hf.2 _ hp.pos] at hrec
  have hbad : ¬ Nonvanishing.GoodAt (Ecurve ℓ) p := by
    intro hg
    simp only [PrintsAnalytic.lcoeff, GlueSweep.Ana.LFunction_prime_sq_of_goodAt hp hg] at hrec
    have hz : ((p : ℤ) : ℂ) = 0 := by
      push_cast at hrec ⊢
      linear_combination -hrec
    exact hp.ne_zero (by exact_mod_cast hz)
  exact Nonvanishing.bad_curve_mem (m := (ℓ : ℤ)) (S := S0 ℓ) (by simp [S0]) (by simp [S0])
    (fun q hq hqℓ => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨hq, Int.natCast_dvd_natCast.mp hqℓ, hℓ.1.ne'⟩)))
    p hp (by simpa [Ecurve] using hbad)

/-- A scale can be chosen along with the form and lattice from the already
named period input. This alone does not give an algebraic CM value. -/
theorem curve_scaleNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hper : ModularWeil.NewformPeriodsRational)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
          Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℚ),
      (∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)) ∧
      IsLatticeOf (Ecurve ℓ) Lat ∧ IsParamScale (newformLevel (Ecurve ℓ)) f Lat (κ : ℂ) := by
  obtain ⟨-, f, hf⟩ := curve_formNB P hℓ
  obtain ⟨Lat, hLat⟩ := curve_lattice hℓ.1
  obtain ⟨κ, hκ⟩ := hper _ (curve_elliptic hℓ.1) f hf Lat hLat
  exact ⟨f, Lat, κ, hf, hLat, hκ⟩

end ZInQ.Manuscript.RC.Gz34Instance
