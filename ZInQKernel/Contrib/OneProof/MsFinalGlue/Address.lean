import ZInQKernel.Contrib.OneProof.MsFinalGlue.OddTransport

/-!
# The address leaf at the canonical unit support and the selection's normalization

Manuscript `diophantine_zq.tex`, fixing the final companion (tex 2595–2603), the address leaf
(tex 10268–10270) and the even density models (tex 9638–9873).

Over the data `canonDataK D₀ kSel`, the intrinsic unit support of the prepared filter is
`avoidSet ℓ h` by definition. The coordinated inputs are built at that support
(`canonCoordInputsK`), so their even label support is the fixed support `supportOfK kSel ℓ h`
(`canonCoordInputsK_T`, `rfl`). For the selection-based `k`:

* `finalSupport_subset_canonT` (PROVED): the support of the chosen selection lies in the even
  label support as soon as the torsion ramification support `T ℓ h` lies in `avoidSet ℓ h`;
* `addressDensityLeaf_at` (PROVED): the address leaf with the genuine transported source taken
  at a prescribed normalization `C` with `C.Lstar = W.Lstar` (instead of the one chosen by
  `LstarNormalized`); then the even models and the seed are needed at `C` only;

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFinalGlue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels AddressDensityLeaf
  KSplitSeed)
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport levelPrimes exclusions)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.KSplitSeedDischarge (SeedInputs kSplitSeed_of_selection)

section Canon

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The coordinated inputs over the canonical data at the unit support `avoidSet ℓ h`**
(definition), with the stage sequence of an odd staged instance of the final datum whose prime
exclusion contains the fixed support. -/
def canonCoordInputsK (hℓ : 0 < ℓ)
    (hcomp : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hU : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (J : OddStagedInstance ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) :
    CoordInputs ((canonDataK D₀ kSel ℓ h).withChoices h δ) :=
  CoordInputs.ofStagedWith hℓ hcomp hU (avoidSet ℓ h) supportOfK_prime
    (avoidSet_subset_supportOfK kSel ℓ h) (S0_subset_avoidSet ℓ h) (hK.disjoint ℓ h) rfl J hJB

variable {D₀ hK}

/-- The unit support is the avoidance set (PROVED, `rfl`). -/
theorem canonCoordInputsK_Sunit (hℓ : 0 < ℓ)
    (hcomp : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hU : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (J : OddStagedInstance ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) :
    (canonCoordInputsK D₀ hK hℓ hcomp hU J hJB).Sunit = avoidSet ℓ h := rfl

/-- **The even label support is the fixed support** (PROVED, `rfl`). -/
theorem canonCoordInputsK_T (hℓ : 0 < ℓ)
    (hcomp : CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hU : ¬ ((canonDataK D₀ kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (J : OddStagedInstance ((canonDataK D₀ kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) :
    (canonCoordInputsK D₀ hK hℓ hcomp hU J hJB).T = supportOfK kSel ℓ h := rfl

end Canon

/-- **The support of the selection lies in the fixed support** (PROVED): `primes(2N)`, the old
support `S₀ ∪ primes(N)`, the primes of `h` and the primes of the chosen `k` lie in
`avoidSet ℓ h ∪ primes(k)`; the torsion ramification support `T ℓ h` does once it lies in
`avoidSet ℓ h`. -/
theorem finalSupport_subset_supportOfK {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
    {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ} {h : ℤ} (hTa : T ℓ h ⊆ avoidSet ℓ h)
    (A : Selection (C₀ ℓ) (oldSupport ℓ) (T ℓ h) h) (hkA : kSelection C₀ T ℓ h = A.k) :
    finalSupport ℓ (oldSupport ℓ) (T ℓ h) h A.k ⊆ supportOfK (kSelection C₀ T) ℓ h := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact levelPrimes_subset_supportOfK _ ℓ h hp
    · exact exclusions_subset_supportOfK _ hTa hp
  · rw [← hkA] at hp
    exact Finset.mem_union_right _ hp

/-- **The address leaf at a prescribed normalization** (PROVED): as
`addressDensityLeafGenuineEven_of_coord`, with the genuine transported source on exactly `T`
built at the given `C` with `C.Lstar = W.Lstar` (`genuineEvenSource_exact`), so the even
density models and the seed are asked at `C` only. -/
theorem addressDensityLeaf_at (hWN : PrintsAnalytic.WaldspurgerNonvanishing)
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
  obtain ⟨G⟩ := AddressLeaf.genuineEvenSource_exact hWN hW hR hB hH I.pos C hk (by rwa [hC])
    I.T I.T_prime I.two_mem_T
    (AddressLeaf.levelPrimes_mem hLS I.pos hk.ne I.S0_sub_T I.k_sub_T)
  obtain ⟨he, hs⟩ := heven hk G
  exact EvenReading.addressDensityLeaf_of_genuineEven hcomp hbranch
    ⟨I.labelData, I.Sunit, I.T, C, hk, G, I.m₁_primes, I.Sunit_avoid, I.Sunit_sub_T,
      I.k_sub_T, I.m₂_primeFactors.le, hC, hodd, I.oddFilter, I.preparedFilter, he, hs⟩

/-- **The seed at the selection's normalization** (PROVED): `kSplitSeed_of_selection` with
`C = C₀`. -/
theorem kSplitSeed_at_selection {ℓ : ℕ} {W : WData ℓ} (I : CoordInputs W)
    {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ} {hstar : ℤ}
    (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) {hk : W.kfin < 0}
    (G : GenuineEvenSource C₀ hk I.T) {B : ℕ} (Q : SeedInputs I.labelData G B) :
    KSplitSeed W I.labelData (RevGen I.T G.r) :=
  kSplitSeed_of_selection I.labelData G A hkA rfl hS Q

end ZInQ.Contrib.OneProof.MsFinalGlue
