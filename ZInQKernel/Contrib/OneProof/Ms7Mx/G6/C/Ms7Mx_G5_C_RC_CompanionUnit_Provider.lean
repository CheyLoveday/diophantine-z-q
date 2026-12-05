import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_GlueSweep_EvenLowerBound
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CompanionUnit_Provider` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.CompanionUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring
/-- The existing BFH clause (ii) furnishes a reference in the entire
initial sieve; the reference is used to prepare the form. SelectionNC of
the companion itself will instead use attainment on that form. -/
theorem exists_negative_referenceNBNC {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence) (hBFH : Nonvanishing.BFHNonvanishing)
    (C : CentralNormalizationNC (Ecurve ℓ))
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
  have hL := (GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNBNC hH C
    (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) hD.ne
    (Int.odd_iff.mpr (by omega))).mpr hra
  refine ⟨D.natAbs, ?_⟩
  rw [Int.natCast_natAbs, abs_of_neg hD, neg_neg]
  exact ⟨⟨hD, hsf, hlocal, fun p hp =>
    Nonvanishing.SplitsIn.not_dvd (hS p (hSX hp)) (hsplit p (hSX hp))⟩, hL⟩

end ZInQ.Manuscript.RC.CompanionUnit
