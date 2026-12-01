import ZInQKernel.Contrib.OneProof.Ms75Final.Final
import ZInQKernel.Contrib.OneProof.Ms71Final.Conj

/-!
# Theorem 5.3, edition MS7.5: the produced core family

The core family is no longer an input: it is produced by `Ms71Final.Conj.coreFamily6_ofGapsMS71`,
with the chains of the producer built by `Ms7Mx.chainsE10_of_emptyModels` (the provider closure
PROVED, the retention chain the zero chain).

* `CoreInputsMS75` (definition, data): what the producer asks beyond its prints: the coefficient
  data `ccl`, the empty models `EM` (`Ms7Mx.EmptyModelsE10`, in place of the chains), the padded
  index bijection `σB` and the no-chain cores `noChain`;
* `coreMS75` (definition): the produced core family.

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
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
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (coreFamily6_ofGapsMS71 producer_hS2N producer_hN)

/-- **The inputs of the core producer, edition MS7.5** (definition, data): what
`Ms71Final.Conj.coreFamily6_ofGapsMS71` asks beyond its prints (`bcdt`, `hM`, `hGD`, `h51`, `h23`,
`hlcd`, `hloc`, `hglob`), with its chains `E` replaced by the empty models `EM`
(`Ms7Mx.chainsE10_of_emptyModels`: the provider closure PROVED, the retention chain the zero
chain). The other fields are the producer's binders, verbatim. -/
structure CoreInputsMS75 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT: the coefficient data of the core coefficients -/
  ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1)
  /-- MANUSCRIPT (tex 4391–4406): the empty models at every retained stage of the chains -/
  EM : Ms7Mx.EmptyModelsE10 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
    (producer_hS2N bcdt D₀ kSel) (producer_hN hM) (Ms7E11.hconj_proved D₀ kSel serre cmj)
  /-- INTERFACE (tex 3877–3892): the padded index bijection of the core model -/
  σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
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
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit)
  /-- INTERFACE (tex 4142–4155, 4221–4227, 4391–4451): the no-chain cores -/
  noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le

/-- **The core family of edition MS7.5** (definition): the producer
`Ms71Final.Conj.coreFamily6_ofGapsMS71` at the prints and the inputs `K`, with the chains
`Ms7Mx.chainsE10_of_emptyModels` from the empty models `K.EM`. -/
def coreMS75 {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
    {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
    {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
    {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
    {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
    {h51 : MilneADT_I_5_1_totallyComplex}
    {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
    {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness} (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS75 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  coreFamily6_ofGapsMS71 (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
    (Ms7Mx.chainsE10_of_emptyModels milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
      (producer_hS2N bcdt D₀ kSel) (producer_hN hM) K.ccl
      (Ms7E11.hconj_proved D₀ kSel serre cmj) K.EM)
    K.σB K.noChain

end ZInQ.Contrib.OneProof.Ms75Final
