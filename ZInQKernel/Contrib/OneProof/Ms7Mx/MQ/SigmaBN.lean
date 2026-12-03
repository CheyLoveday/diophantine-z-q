import ZInQKernel.Contrib.OneProof.Ms7Mx.EMN.ProducerNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_MQ_SigmaB

/-!
# Edition D: the core inputs without the orientation and without the empty-support models

Generated from edition B's `Ms7Mx.MQ.CoreInputsMS77GQNB` and `CoreInputsMS77GQNB.toMS77G`: the
field `EM` dropped and the target `EMN.CoreInputsMS77GNNB` (the core with the empty-support models
PROVED). The orientation is `σB := MQ.coreSigmaBNB` as there: its type is stated at `coreMDKNB`,
and the restricted model data keep its rank tuple (`EMN.coreMDN_rNB`, `rfl`). With
`CoreInputsMS77GQNB.toQN`: edition C's inputs give the new ones (`EM` forgotten).
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6NB idxDataK coreCoefK coreMDKNB)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCINB ncPrints)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNB)

section Core

/-- **The inputs of the core producer of edition MS7.7 without the orientation** (definition,
data): the fields `ccl` and `pins` of `CCLIQ.CoreInputsMS77GNB`, without `EM` (the empty-support
models are PROVED, `EMN.coreEMNB`); the orientation `σB` is `coreSigmaBNB` (PROVED count). -/
structure CoreInputsMS77GQNNB (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT (Cai–Chen–Liu, Theorem 2.15; tex 2914–2936): the coefficient data of the core
  coefficients, the print asked only over an imaginary quadratic field of discriminant `≠ −3, −4`,
  at the indices with a companion fact -/
  ccl : CCLG D₀ kSel
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCINB bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}
/-- **The new inputs give the inputs of the core with the empty-support models PROVED**
(definition): `σB := coreSigmaBNB`. -/
def CoreInputsMS77GQNNB.toMS77GN
    (K : CoreInputsMS77GQNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  σB := coreSigmaBNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob
  pins := K.pins

/-- **Edition C's core inputs give the new ones** (`EM` forgotten: the new structure asks strictly
less). Definition. -/
def CoreInputsMS77GQNB.toQN
    (K : CoreInputsMS77GQNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GQNNB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  pins := K.pins

end Core

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
