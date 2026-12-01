import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Core
import ZInQKernel.Contrib.OneProof.Ms5Final.CoreProducer

/-!
# The core family over the slot from the isolated statements, with no pad places

Manuscript `diophantine_zq.tex`, tex 2595–2603, 3500–3702, 3877–3892, 4142–4194 (4150: when
`U_x = ∅` there is no chain), 4385–4451, 4470–4472.

`Ms5Final.coreFamily5_ofGaps` builds an `AddrCore` also at the addresses with no unused prime,
from the empty presentation `emptyPresentationOf`, which needs the input `pad : PadPlaces`: two
places the text does not have. Here, generic in the base `D₀` and a choice `kSel`:

* `coreCoefK`, `coreCharK`, `corePIK`, `coreMDK` (definitions), `coreHrkK` (PROVED): the editions
  of `Ms4Repair.coreCoef`, `coreChar`, `corePI`, `coreMD`, `coreHrk` over `idxDataK D₀ kSel` (the
  originals are these at `kSel = kSelection C₀ T`);
* **`coreFamily6_ofGaps`** (definition): `CoreFamily6 D₀ kSel …` from the prints, `hS2N`, `hN` and
  `CCLData` at admissible `ℓ`, `MovingConjInversion`, the step data `chains` and orientation `σB`
  at the addresses with an unused prime (as in `coreFamily5_ofGaps`), and at the addresses with
  no unused prime the no-chain model `noChain : NoChainCore …` (the limit model of `C_∅` over the
  text's support, no pad). **`PadPlaces` is not an input.**
* `coreFamily6_hN` (PROVED): the input `hN` from the modular newform print.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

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
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

attribute [local instance] Classical.propDecidable

section Family

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)

/-- **The coefficient datum of the cores at `(ℓ, h)`**: the companion over `postSupport3`
(`Ms4Repair.coreCoef` for a choice `kSel`). Definition. -/
abbrev coreCoefK (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) : TateCoef (Ecurve ℓ) :=
  @companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin (postSupport3 D₀ kSel ℓ h 0)
    (@pkg2_full ℓ _ _ _ (pkg2_elliptic hℓ) _ (postSupport3_six hℓ))

variable {D₀ kSel} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The character of the cores of a family**: the chosen witness of `CharOver`. Definition. -/
abbrev coreCharK {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) :
    GenuineFamilyMovingCharacter (coreCoefK D₀ kSel ℓ h hℓ).K ℓ F.Q :=
  (Classical.choose hc).toGenuineFamilyMovingCharacter

/-- **The presentation inputs of a core with an unused prime** (`Ms4Repair.corePI` for a choice
`kSel`). Definition. -/
abbrev corePIK {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharK hc)) :
    @PresentationInputs ℓ (coreCoefK D₀ kSel ℓ h hℓ) (idxDataK D₀ kSel ℓ h).toRCData F x
      (coreCharK hc) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hℓ)
  charPresentationInputs (coreCharK hc) (Classical.choose_spec hc).1 hcf hadm hS2N hℓ hN hU hconj

/-- The moving primes of the character of the cores avoid `k`. PROVED. -/
theorem coreHrkK {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (t : ℕ) :
    ¬ ((coreCharK hc).r (t + 1) : ℤ) ∣ (idxDataK D₀ kSel ℓ h).toRCData.kfin :=
  hrk_of_inputsOver (coreCharK hc) (Classical.choose_spec hc).2 t

/-- **The model data of a core with an unused prime**, along `famU` (`Ms4Repair.coreMD` for a
choice `kSel`). Definition. -/
abbrev coreMDK {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharK hc)) :
    ModelData (corePIK hcf hS2N hN hadm hc hU hconj) famU :=
  modelDataOf (corePIK hcf hS2N hN hadm hc hU hconj) h410 h51 h28 h23 hlcd hloc hglob hcf.1
    famU_le

end Family

section Producer

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The core family over the slot from the isolated statements**, at the admissible indices with
a companion (tex 2595–2603, 3500–3702, 3877–3892, 4142–4194, 4385–4451, 4470–4472): at an address
with an unused prime the address core `addrCoreOf` (inputs as in `coreFamily5_ofGaps`), at an
address without one the no-chain model `noChain` (support `S₀`, no pad). No `PadPlaces`.
Definition. -/
def coreFamily6_ofGaps {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc))
    (chains : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      ChainGap (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
        milne iwasawa
        (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
          hU (hconj ℓ h hadm F hc))
        (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
        (coreHrkK hc))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc hU (hconj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (hconj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc hU (hconj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (hconj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain
        (addrCoreOf (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
          (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
            hU (hconj ℓ h hadm F hc))
          (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
          (coreHrkK hc) (chains ℓ h hadm hcf F hFa hc x hU) (σB ℓ h hadm hcf F hFa hc x hU))
        hU
    else
      .noChain (noChain ℓ h hadm hcf F hFa hc x (Finset.not_nonempty_iff_eq_empty.mp hU))

/-- **The input `hN` of the producer at admissible `ℓ`** (PROVED): `cal2_hN` from the modular
newform print. -/
theorem coreFamily6_hN (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform) :
    ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ) :=
  fun _ hadm => cal2_hN hM hadm

end Producer

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
