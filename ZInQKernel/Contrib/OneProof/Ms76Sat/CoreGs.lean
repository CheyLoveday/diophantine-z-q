import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.All
import ZInQKernel.Contrib.OneProof.Ms7Mx.E10
import ZInQKernel.Contrib.OneProof.Ms76Sat.NoChain
import ZInQKernel.Contrib.OneProof.Ms76Sat.ZeroRetention

/-!
# Satisfiability, editions MS7.5/7.6: the core producer at the empty-shape stages

The producer of the core family (`Ms6Final.EmptyChain.coreFamily6_ofGaps`) reads its model data
`coreMDK` (the retained stages `Gs` of `Ms4Address.modelDataOf`). At an address with an unused
prime it asks the step data `chains` (MS7.5: from the empty models `EM`, tex 4391–4406), the
padded index bijection `σB` (tex 3877–3892) and, at an address with none, the no-chain model.

Here the retained stages are restricted to `Gs′ = Gs ∩ G″`, where `G″` is the set of stages at
which the model of `C_∅` has one fixed shape (`Ms7Mx.EM.modelDataEM`, from
`Ms7Mx.EM.emptyShape_exists_core_mattuck`). At `Gs′`:

* the empty models are `Ms7Mx.EM.emptyModelsEM` (PROVED from the Milne prints and the companion
  fact, with no count row);
* the index bijection is `Ms7Mx.EM.sigmaBOf_mattuck` (PROVED: the Euler characteristic of the
  retained model vanishes);
* the no-chain model is `Ms76Sat.noChainProved` (PROVED).

* `coreMDKGs` (definition): the model data at `Gs′` (`r` unchanged);
* `chainsGs`, `σBGs` (definitions): the producer's `chains`, `σB` at `coreMDKGs`;
* **`coreFamilyGs`** (definition): the core family at `Gs′`; its only input beyond the prints,
  BCDT, `ModularNewform` and the proved conjugation inversion is the coefficient data `ccl`.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The model data of a core with an unused prime at the empty-shape stages** `Gs′ = Gs ∩ G″`
(`Ms7Mx.EM.modelDataEM` at `coreMDK`; the ranks are unchanged). Definition. -/
abbrev coreMDKGs {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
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
  ZInQ.Contrib.OneProof.Ms7Mx.EM.modelDataEM (corePIK hcf hS2N hN hadm hc hU hconj)
    (coreMDK h410 h51 h28 h23 hlcd hloc hglob hcf hS2N hN hadm hc hU hconj)
    (ZInQ.Contrib.OneProof.Ms7Mx.EM.emptyShape_exists_core_mattuck h410 h51 h28 h23 hlcd hloc
      hglob hcf hS2N hN hadm hc hU hconj)

section Producer

variable (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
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

/-- **The producer's step data at `Gs′`** (tex 4153, 4157–4175, 4391–4406): the models
`emptyModelsEM`, the zero retention chain `zeroRetentionChain` (weak) and the proved
closedness, through `chainGapOf`. Definition. -/
def chainsGs : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    ChainGap (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
      milne iwasawa
      (coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
        hU (hconj ℓ h hadm F hc))
      (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
      (coreHrkK hc) :=
  fun ℓ h hadm hcf F hFa hc _ hU =>
    letI := pkg2_elliptic hadm.1
    ZInQ.Contrib.OneProof.Ms7E10.chainGapOf milne iwasawa
      ⟨ZInQ.Contrib.OneProof.Ms7Mx.EM.emptyModelsEM _ _ _,
        zeroRetentionChain _ _,
        ZInQ.Contrib.OneProof.Ms7Mx.providerClosed_e2
          (coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
            hU (hconj ℓ h hadm F hc)).hpos _⟩

/-- **The producer's index bijection at `Gs′`** (tex 3877–3892): `sigmaBOf_mattuck` (the Euler
characteristic of the retained model vanishes). Definition. -/
def σBGs : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    (Fin ((coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
        hc hU (hconj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
      Fin ((coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
        hFa hc hU (hconj ℓ h hadm F hc)).r 2) ≃
    Fin ((coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
        hc hU (hconj ℓ h hadm F hc)).r 1) ⊕
      (Fin ((coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
        hFa hc hU (hconj ℓ h hadm F hc)).r 3) ⊕ Unit) :=
  fun _ _ hadm hcf _ _ _ _ _ =>
    letI := pkg2_elliptic hadm.1
    ZInQ.Contrib.OneProof.Ms7Mx.EM.sigmaBOf_mattuck _ h410 h51 milne h23 hlcd hloc hglob hcf.1 _

/-- **The core family at the empty-shape stages** (tex 2595–2603, 3500–3702, 3877–3892,
4142–4194, 4385–4451): `coreFamily6_ofGaps` with the model data `coreMDKGs`, the step data
`chainsGs`, the index bijection `σBGs` and the no-chain models `noChainCoreOfAdmissible`.
Definition. -/
def coreFamilyGs : CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  fun ℓ h hadm hcf F hFa hc x =>
    letI := pkg2_elliptic hadm.1
    if hU : (unusedAt F x).Nonempty then
      .chain
        (addrCoreOf (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
          (coreMDKGs h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
            hU (hconj ℓ h hadm F hc))
          (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
          (coreHrkK hc)
          (chainsGs milne iwasawa h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj ℓ h hadm hcf F
            hFa hc x hU)
          (σBGs milne h410 h51 h23 hlcd hloc hglob hS2N hN hconj ℓ h hadm hcf F hFa hc x hU))
        hU
    else
      .noChain (noChainCoreOfAdmissible hFa (hS2N ℓ h hadm) (hN ℓ hadm)
        (Finset.not_nonempty_iff_eq_empty.mp hU))

end Producer

end ZInQ.Contrib.OneProof.Ms76Sat
