import ZInQKernel.Contrib.OneProof.Ms5Final.Core

/-!
# The core family at the admissible indices with a companion, from the isolated statements

Manuscript `diophantine_zq.tex`, tex 2595–2603, 3500–3702, 3705–3876, 3877–3892, 4142–4194 (4150:
`U_x = ∅`), 4385–4451, 4470–4472.

* **`coreFamily5_ofGaps`** (definition): `CoreFamily5` from the prints, the primes of `2N` in the
  support of the index data and the primes of `3ℓ` dividing `2N` at admissible `ℓ` (`hN`; at an
  admissible `ℓ` it is `cal2_hN`), `CCLData`, and the isolated statements at the indices where
  the cores are asked. The companion fact of the index datum is no longer an input: it is a
  binder of `CoreFamily5`.
* `coreFamily5_ofGaps_hN` (PROVED): the input `hN` from the modular newform print.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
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
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

attribute [local instance] Classical.propDecidable

section Producer

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The core family from the isolated statements**, at the admissible indices with a
companion (tex 2595–2603, 3500–3702, 3705–3876, 3877–3892, 4142–4194, 4385–4451, 4470–4472): at
an address with an unused prime `addrCoreOf`, at an address without one `addrCoreEmpty`.
Definition. -/
def coreFamily5_ofGaps {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoef C₀ T D₀ ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F),
      MovingConjInversion (coreChar hc))
    (chains : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      ChainGap (corePI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
        milne iwasawa
        (coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          hU (hconj ℓ h hadm F hc))
        (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
        (coreHrk hc))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc hU (hconj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (hconj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc hU (hconj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (hconj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (pad : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ → PadPlaces (C := coreCoef C₀ T D₀ ℓ h hadm.1) (coreChar hc) x)
    (echains : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StageChainInputs (emptyPresentationOf (coreEI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)))
        milne iwasawa genuineCochainsInjective_proved
        (coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)).Gs
        (e2ProviderOnS (emptyPresentationOf (coreEI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
            h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)))
          (fun t _ => e2Empty (coreEI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
            h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0))
            (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
            (coreHrk hc) t)))
    (eσB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)).r 0) ⊕ Unit) ⊕
        Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)).r 2) ≃
      Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)).r 1) ⊕
        (Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0)).r 3) ⊕ Unit))
    (start : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      StartLamPinned (echains ℓ h hadm hcf F hFa hc x h0).toChains) :
    CoreFamily5 C₀ T D₀ serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      addrCoreOf (corePI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
        (coreMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          hU (hconj ℓ h hadm F hc))
        (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
        (coreHrk hc) (chains ℓ h hadm hcf F hFa hc x hU) (σB ℓ h hadm hcf F hFa hc x hU)
    else
      have h0 : unusedAt F x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      addrCoreEmpty (coreEI hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc h0 (hconj ℓ h hadm F hc)
          (pad ℓ h hadm F hc x h0))
        (coreEMD h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          h0 (hconj ℓ h hadm F hc) (pad ℓ h hadm F hc x h0))
        (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
        (coreHrk hc) (echains ℓ h hadm hcf F hFa hc x h0) (eσB ℓ h hadm hcf F hFa hc x h0)
        (start ℓ h hadm hcf F hFa hc x h0)

/-- **The input `hN` of the producer at admissible `ℓ`** (PROVED): `cal2_hN` from the modular
newform print. -/
theorem coreFamily5_hN (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) :
    ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ) :=
  fun _ hadm => cal2_hN hM hadm

end Producer

end ZInQ.Contrib.OneProof.Ms5Final
