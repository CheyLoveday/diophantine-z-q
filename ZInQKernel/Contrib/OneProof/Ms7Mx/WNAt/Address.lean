import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder
import ZInQKernel.Contrib.OneProof.Ms3OddMin.Canonical

/-!
# Clause (b): the address density from Waldspurger's nonvanishing at the companion twist

Manuscript `diophantine_zq.tex`, the address leaf (tex 10268–10270, 10508–10861) and Appendix E
(tex 7792–8134).

The address density reads the print `WaldspurgerNonvanishing` only at the twist
`E_ℓ^{(k)}` by the companion `k < 0`, at `σ = +1` and `D₀ = 1`
(`AddressLeaf.genuineEvenSource_exact`). Here the chain, by the proofs of the originals, from
clause (b) of `WaldspurgerNonvanishingAt`:

* **`genuineEvenSource_exactAt`** (PROVED): as `AddressLeaf.genuineEvenSource_exact`;
* **`addressDensityLeaf_atAt`**, **`addressDensityLeafI_atAt`** (PROVED): as
  `MsFinalGlue.addressDensityLeaf_at`, `Ms3OddMin.addressDensityLeafI_at`.

Kinds: PROVED.
-/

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
theorem genuineEvenSource_exactAt (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2)
    (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : HasseConvergence)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (C : CentralNormalization (Ecurve ℓ)) {k : ℤ}
    (hk : k < 0) (hLk : C.Lstar k ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S)
    (hcond : ∀ (N : ℕ) (w : ℤ), RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) :
    Nonempty (GenuineEvenSource C hk S) := by
  classical
  let E' := qtwist (Ecurve ℓ) (k : ℚ)
  let C' := transportedNormalization C hk
  let : E'.IsElliptic :=
    Nonvanishing.qtwist_isElliptic (Nonvanishing.curve_nat_isElliptic hℓ) (by exact_mod_cast hk.ne)
  have hcont := GlueSweep.Even.twistContinuation_of_bcdt hB hH E'
  have hL₁ : C'.Lstar (1 * (↑(1 : ℕ) : ℤ)) ≠ 0 := by
    simpa [C', transportedNormalization] using hLk
  obtain ⟨P, hret, hz⟩ := evenPhaseData_of_printsAt hW hR HalfIntegral.halfIntegralTwist
    hB hH C' (Or.inl rfl) S hS h2 hcond (D₀ := 1) (by decide) squarefree_one
    (fun p hp => (hS p hp).not_dvd_one) hL₁ (hWN.address ℓ hℓ k hk S)
  have hcoeff (n : ℕ) (hn : S0Filter S 1 n) := P.E11 hW inferInstance (Or.inl rfl) hL₁
    hcont n (P.filter_mem n hn)
  let r (n : ℕ) : ℚ := if hn : S0Filter S 1 n then (hcoeff n hn).choose else 0
  refine ⟨⟨hcond, P, hret, hz, r, fun n hn => ?_⟩⟩
  simpa [r, dite_eq_left hn, C', transportedNormalization] using (hcoeff n hn).choose_spec

/-- **The address leaf at a prescribed normalization** (PROVED; the proof of
`MsFinalGlue.addressDensityLeaf_at`, Waldspurger's input from clause (b)). -/
theorem addressDensityLeaf_atAt (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : PoleS12.BCDTThmA) (hH : PrintsAnalytic.HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (C : CentralNormalization (Ecurve ℓ)) (hC : C.Lstar = W.Lstar) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : ∀ (hk : W.kfin < 0) (G : GenuineEvenSource C hk I.T),
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧
        KSplitSeed W I.labelData (RevGen I.T G.r)) :
    AddressDensityLeaf W := by
  obtain ⟨hk, _, _, _, _, _, _, _, hLk⟩ := hcomp hbranch
  obtain ⟨G⟩ := genuineEvenSource_exactAt hWN hW hR hB hH I.pos C hk (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_mem hLS I.pos hk.ne I.S0_sub_T I.k_sub_T)
  obtain ⟨he, hs⟩ := heven hk G
  exact EvenReading.addressDensityLeaf_of_genuineEven hcomp hbranch
    ⟨I.labelData, I.Sunit, I.T, C, hk, G, I.m₁_primes, I.Sunit_avoid, I.Sunit_sub_T,
      I.k_sub_T, I.m₂_primeFactors.le, hC, hodd, I.oddFilter, I.preparedFilter, he, hs⟩

/-- **The density form of the address leaf, with its intrinsic filter** (PROVED; the proof of
`Ms3OddMin.addressDensityLeafI_at`, Waldspurger's input from clause (b)). -/
theorem addressDensityLeafI_atAt (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (hB : PoleS12.BCDTThmA) (hH : PrintsAnalytic.HasseConvergence)
    (hLS : Nonvanishing.FromRC8.LevelSupport) {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    (C : CentralNormalization (Ecurve ℓ)) (hC : C.Lstar = W.Lstar) (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (hodd : OddDensityModels W I.labelData)
    (heven : ∀ (hk : W.kfin < 0) (G : GenuineEvenSource C hk I.T),
      EvenDensityModels W I.labelData (RevGen I.T G.r) ∧
        KSplitSeed W I.labelData (RevGen I.T G.r)) :
    Ms3OddMin.AddressDensityLeafI W I.labelData.oddAdmissible := by
  obtain ⟨hk, _, _, _, _, _, _, _, hLk⟩ := hcomp hbranch
  obtain ⟨G⟩ := genuineEvenSource_exactAt hWN hW hR hB hH I.pos C hk (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_mem hLS I.pos hk.ne I.S0_sub_T I.k_sub_T)
  obtain ⟨he, hs⟩ := heven hk G
  exact ⟨I.labelData, RevGen I.T G.r, rfl,
    EvenReading.freshPrime_of_support I.labelData hcomp hbranch I.m₁_primes I.Sunit_avoid, hodd,
    I.oddFilter, I.preparedFilter, he,
    EvenReading.evenFilter_of_genuineEven I.labelData I.m₂_primeFactors.le, hs,
    EvenReading.evenReading_of_genuineEven I.labelData G hC hcomp hbranch⟩

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
