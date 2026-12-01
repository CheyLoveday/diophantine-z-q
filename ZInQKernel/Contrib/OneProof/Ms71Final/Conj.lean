import ZInQKernel.Contrib.OneProof.Ms7Final.Conj

/-!
# The core producer, edition MS7.1: `hS2N` and `hN` discharged

`Ms7Final.Conj.coreFamily6_ofGapsMS7` asks `hS2N` (every prime of `2 · N(E_ℓ)` lies in the
support of the index datum) and `hN` as inputs. Both are PROVED here: `hS2N` from BCDT through
`GenuineSelmerW.hS2N_of_avoidSet_subset` (the avoid set is the first part of the support of the
index datum), and `hN` is `Ms6Final.EmptyChain.coreFamily6_hN` (from the modular newform print).

* `producer_hS2N`, `producer_hN` (PROVED);
* `coreFamily6_ofGapsMS71` (definition): `coreFamily6_ofGapsMS7` with these two inputs replaced by
  the prints `bcdt` and `hM`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms71Final.Conj

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD coreFamily6_ofGapsMS7)

/-- **The producer's `hS2N`** (PROVED from BCDT): at every `(ℓ, h)` the primes of
`2 · N(E_ℓ)` lie in the avoid set, which is contained in the support of the index datum. -/
theorem producer_hS2N (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) :
    ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S :=
  fun _ _ hadm => hS2N_of_avoidSet_subset bcdt hadm.1 Finset.subset_union_left

/-- **The producer's `hN`** (PROVED from the modular newform print). -/
theorem producer_hN (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) :
    ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ) :=
  coreFamily6_hN hM

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The core family, edition MS7.1** (definition): `Ms7Final.Conj.coreFamily6_ofGapsMS7` with
`hS2N := producer_hS2N bcdt` and `hN := producer_hN hM`; every other input verbatim. -/
def coreFamily6_ofGapsMS71 {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (E : Ms7E10.ChainsE10 milne
      (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel) (producer_hN hM) ccl
      (Ms7E11.hconj_proved D₀ kSel serre cmj))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  coreFamily6_ofGapsMS7 hGD h51 h23 hlcd hloc hglob (producer_hS2N bcdt D₀ kSel)
    (producer_hN hM) ccl E σB noChain

end ZInQ.Contrib.OneProof.Ms71Final.Conj
