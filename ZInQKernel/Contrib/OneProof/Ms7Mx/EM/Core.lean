import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.MovingSplit

/-!
# The empty-support shape at the cores, with the split of the moving primes proved

Manuscript `diophantine_zq.tex`, tex 3566, 3677, 4066 (the moving primes split) and tex 4391–4406
(the initial states of the chain).

At a core address with an unused prime (`corePIK`, `coreMDK`), the character is `coreCharK hc`,
whose moving primes split by `movingPrimesSplit_coreCharK` (from the companion fact). So the shape
statement of `emptyShape_exists` holds there without a split hypothesis:

* **`emptyShape_exists_core`** (PROVED from the named prints, the count leaf `MilneADT_I_3_3_count`
  and the companion fact): `EmptyShapeOn (corePIK …) (coreMDK …)`. With it, the variant
  `modelDataEM (corePIK …) (coreMDK …) (emptyShape_exists_core …)`, the empty models
  `emptyModelsEM` at its retained stages and `sigmaBOf` at its ranks rest on the prints, the count
  leaf and the companion fact only.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EM

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.Ms4Address (MovingConjInversion)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharK corePIK coreMDK)
open ZInQ.Contrib.OneProof.Ms4Final (CharOver)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (MilneADT_I_3_3_count movingPrimesSplit_coreCharK)

/-- **The empty-support shape at a core address** (tex 4391–4406, 3566, 3677): the shape statement
on the retained stages of `coreMDK`, with the split of the moving primes discharged by
`movingPrimesSplit_coreCharK`. Kind: PROVED from the named prints, `MilneADT_I_3_3_count` and the
companion fact. -/
theorem emptyShape_exists_core {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
    {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ}
    {hℓ : 0 < ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hS : MilneADT_I_3_3_count)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharK hc)) :
    EmptyShapeOn (corePIK hcf hS2N hN hadm hc hU hconj)
      (coreMDK h410 h51 h28 h23 hlcd hloc hglob hcf hS2N hN hadm hc hU hconj) :=
  emptyShape_exists _ h410 h51 h28 h23 hlcd hloc hglob hS hcf
    (movingPrimesSplit_coreCharK hcf hc) _

end ZInQ.Contrib.OneProof.Ms7Mx.EM
