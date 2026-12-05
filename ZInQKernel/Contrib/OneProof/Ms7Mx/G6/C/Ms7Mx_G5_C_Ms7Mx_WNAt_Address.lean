import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Address
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddMin_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Even_EvenPhase
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_WNAt_Binder
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Address` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.AppE ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenReading
open ZInQ.Manuscript.RC.AddressLeaf
/-- **The transported source on exactly the prescribed support** (PROVED; the proof of
`AddressLeaf.genuineEvenSource_exact`, Waldspurger's input from clause (b)). -/
theorem genuineEvenSource_exactAtNBNC (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : HasseConvergence)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (C : CentralNormalizationNC (Ecurve ℓ)) {k : ℤ} (hk : k < 0) (hko : Odd k) (hLk : C.Lstar k ≠ 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) :
    Nonempty (GenuineEvenSourceNC C hk S) := by
  classical
  let E' := qtwist (Ecurve ℓ) (k : ℚ)
  let C' := transportedNormalizationNC C hk
  have hTM' := ZInQ.Manuscript.RC.BirchManin.twistOddModel_qtwist
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm)) hko
  let : E'.IsElliptic :=
    Nonvanishing.qtwist_isElliptic (Nonvanishing.curve_nat_isElliptic hℓ) (by exact_mod_cast hk.ne)
  have hcont := GlueSweep.Even.twistContinuation_of_bcdtNB hH E'
    (hB.oddTwist₂ (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm) hk.ne hko)
  have hL₁ : C'.Lstar (1 * (↑(1 : ℕ) : ℤ)) ≠ 0 := by
    simpa [C', transportedNormalizationNC] using hLk
  obtain ⟨P, hret, hz⟩ := evenPhaseData_of_printsAtNBNC (E := E') hW hR HalfIntegral.halfIntegralTwist
    hH (hB.oddTwist₂ (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm) hk.ne hko) hTM' C' (Or.inl rfl)
    S hS h2 hcond (D₀ := 1) (by decide) squarefree_one
    (fun p hp => (hS p hp).not_dvd_one) hL₁ (hWN.address ℓ hℓ k hk S)
  have hcoeff (n : ℕ) (hn : S0Filter S 1 n) := P.E11NB hW inferInstance (Or.inl rfl) hL₁
    hcont hTM' n (P.filter_mem n hn)
  let r (n : ℕ) : ℚ := if hn : S0Filter S 1 n then (hcoeff n hn).choose else 0
  refine ⟨⟨hcond, P, hret, hz, r, fun n hn => ?_⟩⟩
  simpa [r, dite_eq_left hn, C', transportedNormalizationNC] using (hcoeff n hn).choose_spec

/-- **The address leaf at a prescribed normalization** (PROVED; the proof of
`MsFinalGlue.addressDensityLeaf_at`, Waldspurger's input from clause (b)). -/
theorem addressDensityLeaf_atAtNBNC (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : PrintsAnalytic.HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupportM) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (C : CentralNormalizationNC (Ecurve ℓ)) (hC : C.Lstar = W.Lstar) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : ∀ (hk : W.kfin < 0) (G : GenuineEvenSourceNC C hk I.T),
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧
        KSplitSeed W I.labelData (RevGen I.T G.r)) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    AddressDensityLeaf W := by
  obtain ⟨hk, _, _, _, _, hk4, _, _, hLk⟩ := hcomp hbranch
  have hko : Odd W.kfin := Int.odd_iff.mpr (by omega)
  obtain ⟨G⟩ := genuineEvenSource_exactAtNBNC (hadm := hadm) hWN hW hR hB hH I.pos C hk hko (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_memNB hLS hadm hk.ne hko I.S0_sub_T I.k_sub_T hB)
  obtain ⟨he, hs⟩ := heven hk G
  exact EvenReading.addressDensityLeaf_of_genuineEvenNC hcomp hbranch
    ⟨I.labelData, I.Sunit, I.T, C, hk, G, I.m₁_primes, I.Sunit_avoid, I.Sunit_sub_T,
      I.k_sub_T, I.m₂_primeFactors.le, hC, hodd, I.oddFilter, I.preparedFilter, he, hs⟩

/-- **The density form of the address leaf, with its intrinsic filter** (PROVED; the proof of
`Ms3OddMin.addressDensityLeafI_at`, Waldspurger's input from clause (b)). -/
theorem addressDensityLeafI_atAtNBNC (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hH : PrintsAnalytic.HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupportM) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (C : CentralNormalizationNC (Ecurve ℓ)) (hC : C.Lstar = W.Lstar) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : ∀ (hk : W.kfin < 0) (G : GenuineEvenSourceNC C hk I.T),
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧
        KSplitSeed W I.labelData (RevGen I.T G.r)) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    Ms3OddMin.AddressDensityLeafI W I.labelData.oddAdmissible := by
  obtain ⟨hk, _, _, _, _, hk4, _, _, hLk⟩ := hcomp hbranch
  have hko : Odd W.kfin := Int.odd_iff.mpr (by omega)
  obtain ⟨G⟩ := genuineEvenSource_exactAtNBNC (hadm := hadm) hWN hW hR hB hH I.pos C hk hko (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_memNB hLS hadm hk.ne hko I.S0_sub_T I.k_sub_T hB)
  obtain ⟨he, hs⟩ := heven hk G
  exact ⟨I.labelData, RevGen I.T G.r, rfl,
    EvenReading.freshPrime_of_support I.labelData hcomp hbranch I.m₁_primes I.Sunit_avoid, hodd,
    I.oddFilter, I.preparedFilter, he,
    EvenReading.evenFilter_of_genuineEven I.labelData I.m₂_primeFactors.le, hs,
    EvenReading.evenReading_of_genuineEvenNC I.labelData G hC hcomp hbranch⟩

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
