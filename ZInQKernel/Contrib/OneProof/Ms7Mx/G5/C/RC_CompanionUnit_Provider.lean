import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaForward
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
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

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.CompanionUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring
/-- Identify the level in the original functional equation with the least
level in the companion interface, using the existing newform divisibility theorem. -/
theorem rootNumberAt_newformLevelNB {E : WeierstrassCurve ℚ} [hE : E.IsElliptic]
    {w : ℤ} (hw : RootNumber E w) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hME : ZInQ.Manuscript.PoleS12.IsModular E) :
    RootNumberAt E (CST.newformLevel E) w := by
  obtain ⟨N, hN, f, hf⟩ := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd.newformAt hM hE hME
  let : NeZero N := hN
  have hm : f.toCuspForm ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
    have hc := f.mem_charSpace
    rwa [hf.1] at hc
  have hlevel : N ∈ {M : ℕ | 0 < M ∧ CST.HasCuspFormAtLevel E M} := by
    refine ⟨NeZero.pos N, TauCeti.cuspFormCharSpaceOneEquiv N 2 ⟨f.toCuspForm, hm⟩, fun n hn => ?_⟩
    rw [TauCeti.coe_cuspFormCharSpaceOneEquiv_apply]
    exact hf.2 n hn
  have hmin := Nat.sInf_mem ⟨N, hlevel⟩
  have heq : CST.newformLevel E = N := Nat.le_antisymm (Nat.sInf_le hlevel)
    (Nat.le_of_dvd hmin.1 (GenusOdd.dvd_of_hasCuspFormAtLevel hf hmin.1 hmin.2))
  obtain ⟨M, hbase⟩ := rootNumber_iff_exists_rootNumberAt.mp hw
  have hM_eq : M = N := (eq_level_and_sign_of_rootNumberAt hf hbase).1
  simpa only [heq, ← hM_eq] using hbase

/-- The existing BFH clause (ii) furnishes a reference in the entire
initial sieve; the reference is used to prepare the form. Selection of
the companion itself will instead use attainment on that form. -/
theorem exists_negative_referenceNB {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence) (hBFH : Nonvanishing.BFHNonvanishing)
    (C : CentralNormalization (Ecurve ℓ))
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    ∃ D₀ : ℕ, NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)) ∧ C.Lstar (-(D₀ : ℤ)) ≠ 0 := by
  let hE : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ.1
  have hB := ZInQ.Contrib.OneProof.Ms7Mx.BCNB.isModular_of_modularNewformOdd hM
  have hX : ∀ p ∈ exclusions Sold T hstar, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_union.mp hp).elim (hSold p) (hT p)
    · exact Nat.prime_of_mem_primeFactors hp
  let S := (levelPrimes ℓ ∪ exclusions Sold T hstar) ∪ Wiring.S0 ℓ
  have hSL : levelPrimes ℓ ⊆ S := fun _ hp =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  have hSX : exclusions Sold T hstar ⊆ S := fun _ hp =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hp)
  have hSB : Wiring.S0 ℓ ⊆ S := fun _ hp => Finset.mem_union_right _ hp
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors (hX p)
    · simp only [Wiring.S0, Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hp
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact Nat.prime_of_mem_primeFactors hp
  have hbad : ∀ p : ℕ, p.Prime → ¬ Nonvanishing.GoodAt (Ecurve ℓ) p → p ∈ S := by
    intro p hp hn
    refine Nonvanishing.bad_curve_mem (m := (ℓ : ℤ))
      (hSB (by simp [Wiring.S0])) (hSB (by simp [Wiring.S0])) ?_ p hp ?_
    · intro q hq hd
      exact hSB (by simp [Wiring.S0, Nat.mem_primeFactors, hq, hℓ.1.ne',
        (show q ∣ ℓ by exact_mod_cast hd)])
    · simpa [Ecurve] using hn
  obtain ⟨D, hfund, hsign, hsplit, hra⟩ :=
    hBFH _ hE (hB.adm hℓ) (-1) ⟨_, hN⟩ S hS hbad
  have hD : D < 0 := by omega
  have hD8 := (hsplit 2 (hSL (two_mem_levelPrimes hN.1))).two
  have hsf := (hfund.squarefree_of_odd (Int.odd_iff.mpr (by omega))).1
  have hlocal (p : ℕ) (hp : p ∈ levelPrimes ℓ) : UnitSquareAt p D :=
    ⟨Nonvanishing.SplitsIn.not_dvd (hS p (hSL hp)) (hsplit p (hSL hp)),
      (hsplit p (hSL hp)).1, fun h2 => ((hsplit p (hSL hp)).2 h2).2⟩
  have hL := (GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNB hH C
    (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) hD.ne
    (Int.odd_iff.mpr (by omega))).mpr hra
  refine ⟨D.natAbs, ?_⟩
  rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  exact ⟨⟨hD, hsf, hlocal, fun p hp =>
    Nonvanishing.SplitsIn.not_dvd (hS p (hSX hp)) (hsplit p (hSX hp))⟩, hL⟩

end ZInQ.Manuscript.RC.CompanionUnit
