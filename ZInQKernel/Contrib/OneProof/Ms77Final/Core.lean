import ZInQKernel.Contrib.OneProof.Ms75Final.WithE9
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.ProducerProved

/-!
# Theorem 5.3, edition MS7.7: the core inputs with the proved moving-primes split

`CoreInputsMS77` is `Ms75Final.CoreInputsMS75WithE9` (edition 2) without `hsplit`: the moving primes
of the chosen character split, PROVED (`Ms7Mx.E9.hsplitProved`). The start pins of `C_∅` stay an
explicit input.

* **`CoreInputsMS77`** (definition, data), **`CoreInputsMS77.toE9`** (definition).

Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCI)

/-- **The core inputs of edition MS7.7** (definition, data): the fields of
`Ms75Final.CoreInputsMS75WithE9` without `hsplit` (PROVED). -/
structure CoreInputsMS77 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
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
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The core inputs of edition MS7.5 (variant `WithE9`) from those of edition MS7.7**
(definition): `hsplit` is the proved split. -/
def CoreInputsMS77.toE9
    (K : CoreInputsMS77 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    Ms75Final.CoreInputsMS75WithE9 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  EM := K.EM
  σB := K.σB
  hsplit := Ms7Mx.E9.hsplitProved
  pins := K.pins

end ZInQ.Contrib.OneProof.Ms77Final
