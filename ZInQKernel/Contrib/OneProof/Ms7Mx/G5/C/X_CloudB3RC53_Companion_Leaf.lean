import ZInQKernel.Contrib.CloudB3RC53.Companion.Leaf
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.Companion.Leaf`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
open NumberField
namespace ZInQ.Contrib.CloudB3RC53.Companion

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Nonvanishing
/-- **A final companion** (tex L2595–2603; PROVED from lane RC13's `genusPartnerNB`): with
`w(E_ℓ) = −1` and a base support `S ⊇ {2, 3} ∪ primes(ℓ)` containing the primes of the level, for
`h_* ≠ 0` there is `k < 0`, squarefree, `≠ −1, −3`, `k ≡ 1 (mod 4)`, a unit square at every prime of
`2N`, prime to `h_*` and to `S`, with `L(E^{(k)}, 1) ≠ 0`. -/
theorem exists_companionNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ}
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : ZInQ.Contrib.CloudB3RC53.RootNumber (Ecurve ℓ) (-1)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S) (hℓS : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∈ S)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ CST.newformLevel (Ecurve ℓ) → p ∈ S)
    {hstar : ℤ} (hstar0 : hstar ≠ 0) :
    ∃ k : ℤ, k < 0 ∧ Squarefree k ∧ k ≠ -1 ∧ k ≠ -3 ∧ k % 4 = 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → UnitSquareAt p k) ∧
      IsCoprime k hstar ∧ AnalyticRank (Etw ℓ k) 0 ∧ (∀ p ∈ S, ¬ (p : ℤ) ∣ k) := by
  obtain ⟨k, hk0, hk8, hkF, hkS, hkB, -, hkL⟩ :=
    genusPartnerNB hHL hTS hBCDT hℓ hw hS h2 h3 hℓS hstar.natAbs.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hodd : Odd k := ⟨k / 2, by omega⟩
  obtain ⟨hksq, hk4⟩ := hkF.squarefree_of_odd hodd
  refine ⟨k, hk0, hksq, by omega, by omega, hk4, fun p hp hpd => ?_, ?_, ?_,
    fun p hp => (hkS p hp).2⟩
  · -- a unit square at the primes of `2N`
    have hpS : p ∈ S := by
      rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h]; exact h2
      · exact hlevel p hp h
    refine ⟨(hkS p hpS).2, fun hp2 => hk8, fun hp2 => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    exact isSquare_zmod_of_isSquareAt (hkS p hpS).1
  · -- prime to `h_*`
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    refine Nat.coprime_of_dvd fun p hp hpk hph => ?_
    have hmem : p ∈ hstar.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hph, Int.natAbs_ne_zero.mpr hstar0⟩
    exact hkB p hmem (Int.natCast_dvd.mpr hpk)
  · -- `L(E^{(k)}, 1) ≠ 0`
    rw [Etw, qtwist_Ecurve]
    exact hkL

/-- **RC0's `CompanionLeaf`** for data whose final companion `kfin` has the properties of
`exists_companionNB` and whose fixed support contains the primes of `kfin` (PROVED; the
normalization `LstarTargetOdd` converts `L(E^{(k)}, 1) ≠ 0` into `L_*(k) ≠ 0`). -/
theorem companionLeaf_ofNB {ℓ : ℕ} (W : WData ℓ) (hL : LstarTargetOdd W.toRCData)
    (hk : W.kfin < 0 ∧ Squarefree W.kfin ∧ W.kfin ≠ -1 ∧ W.kfin ≠ -3 ∧ W.kfin % 4 = 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → UnitSquareAt p W.kfin) ∧
      IsCoprime W.kfin W.hstar ∧ AnalyticRank (Etw ℓ W.kfin) 0)
    (hS : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.kfin → p ∈ W.S) : CompanionLeaf W := by
  intro _
  obtain ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0⟩ := hk
  exact ⟨hk0, hksq, h1, h3, hS, hk4, h2N, hcop,
    (hL _ hk0.ne (Int.odd_iff.mpr (by omega))).mpr hL0⟩

end ZInQ.Contrib.CloudB3RC53.Companion
