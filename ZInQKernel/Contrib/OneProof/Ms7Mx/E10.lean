import ZInQKernel.Contrib.OneProof.Ms7Mx.ProviderClosed
import ZInQKernel.Contrib.OneProof.Ms7E10.Adapter

/-!
# The step data `E : ChainsE10` from the empty-support models alone

Manuscript `diophantine_zq.tex`, tex 4153, 4157–4175, 4391–4406.

`ChainsE10` (lane E10) bundles three statements at every core address with an unused prime:
`EmptyModels` (one model shape of `C_∅` along the retained stages), `RetentionChain` (lane RC30's
retentions along the chain) and `ProviderClosed` (lane E2's classes are cocycles). This file
discharges the last two and narrows the binder to the first:

* `addrRetentionChain` (definition): a `RetentionChain`, by the zero data of
  `nonempty_retentionChain`. **Weak**: zero data satisfy the statement, so this discharge carries
  no arithmetic. The genuine retention data (the orthogonal complex `C_{P⊥}`, the cup products
  with their isotropy homotopies, the paired strict lift) are not constructed in the tree:
  `StepRetention` has no constructor other than its own `mk`;
* `EmptyModelsE10` (definition): the remaining input, `EmptyModels` at every core address with an
  unused prime, at the producer's own retained stages;
* **`chainsE10_of_emptyModels`** (definition): the producer's binder `E : ChainsE10 …`, of its exact
  type, from `EmptyModelsE10`, with `ProviderClosed` from `providerClosed_e2` (PROVED; the
  retained stages are positive) and the retention chain `addrRetentionChain` (weak);
* `adm_eleven_mx`, `addrProviderClosed_eleven`, `chainsE10_eleven` (PROVED): the discharges at
  `ℓ = 11`.

A necessary condition on `EmptyModels`: the block shape `(m₀, m₀ + 1 + m₁, m₁ + 1 + m₂, m₂)` has
alternating rank sum `0` and the model is a homotopy retract, so every inhabitant forces the
residual Euler characteristic of `C_∅` to vanish at every retained stage (tex 4185–4193,
4391–4406).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E10
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)

/-! ### At one address -/

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **A retention chain at an address, by zero data** (definition; weak): the witness of
`nonempty_retentionChain`. Zero data satisfy `RetentionChain`, so it carries no arithmetic. -/
def addrRetentionChain (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ}
    (M : ModelData I U) : RetentionChain (stagedPresentationOf I) M.Gs :=
  Classical.choice (nonempty_retentionChain _)

end Address

/-! ### The producer's binder -/

section Producer

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger}

/-- **The remaining E10 input** (definition, the isolated statement of tex 4391–4406): models of
`C_∅` of one shape along the producer's retained stages, at every core address with an unused
prime. -/
def EmptyModelsE10 (milne : MilneADT_I_2_8)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc)) : Type :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (ZInQ.Manuscript.RC.Wiring.unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    EmptyModels (stagedPresentationOf (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU
        (hconj ℓ h hadm F hc)))
      (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
        hU (hconj ℓ h hadm F hc)).Gs

/-- **The producer's binder `E : ChainsE10 …` from the empty-support models** (definition; the
adapter): at every core address with an unused prime, the models are the input, the retention
chain is `addrRetentionChain` (weak) and the closedness is `providerClosed_e2` (PROVED; the
retained stages are positive). Generic in every parameter, so it fills the binder at any
instantiation of the producers. -/
def chainsE10_of_emptyModels (milne : MilneADT_I_2_8)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc))
    (EM : EmptyModelsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN hconj) :
    ChainsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    ⟨EM ℓ h hadm hcf F hFa hc x hU, addrRetentionChain _ _,
      providerClosed_e2 (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm)
        (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc)).hpos _⟩

end Producer

/-! ### `ℓ = 11` -/

section Eleven

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger}

/-- **`ℓ = 11` is admissible** (PROVED). -/
theorem adm_eleven_mx : Adm 11 :=
  ⟨by norm_num, Irreducible.squarefree (by norm_num : Nat.Prime 11), by norm_num⟩

/-- **`ProviderClosed` at `ℓ = 11`** (PROVED): the discharge has no restriction on `ℓ`; at every
core address of `ℓ = 11` with an unused prime it holds for the producer's own presentation,
retained stages and provider. -/
theorem addrProviderClosed_eleven (milne : MilneADT_I_2_8)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc))
    (h : ℤ) (hcf : CompanionFact (idxDataK D₀ kSel 11 h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel 11 h).toRCData.S (idxDataK D₀ kSel 11 h).toRCData.kfin)
    (hc : CharOver serre cmj adm_eleven_mx.1 (idxDataK D₀ kSel 11 h).toRCData.kfin F)
    (x : Addr F.b) (hU : (ZInQ.Manuscript.RC.Wiring.unusedAt F x).Nonempty) :
    letI := pkg2_elliptic adm_eleven_mx.1
    ProviderClosed
      (stagedPresentationOf (corePIK hcf (hS2N 11 h adm_eleven_mx) (hN 11 adm_eleven_mx) hFa hc
        hU (hconj 11 h adm_eleven_mx F hc)))
      (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N 11 h adm_eleven_mx)
        (hN 11 adm_eleven_mx) hFa hc hU (hconj 11 h adm_eleven_mx F hc)).Gs
      (e2ProviderOnS _ (fun t _ => addrE2 _ (ccl 11 h adm_eleven_mx).cp
        (ccl 11 h adm_eleven_mx).emb (ccl 11 h adm_eleven_mx).κ (ccl 11 h adm_eleven_mx).print
        hcf (coreHrkK hc) t)) :=
  letI := pkg2_elliptic adm_eleven_mx.1
  providerClosed_e2 (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N 11 h adm_eleven_mx)
    (hN 11 adm_eleven_mx) hFa hc hU (hconj 11 h adm_eleven_mx F hc)).hpos _

/-- **The step data at `ℓ = 11` from the models** (definition): the adapter at `ℓ = 11`. -/
def chainsE10_eleven (milne : MilneADT_I_2_8)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial)
    (hlcd : ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo)
    (hloc : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneLocalFiniteness)
    (hglob : ZInQ.Contrib.RC53Assist.InnerLimitArith.MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc))
    (EM : EmptyModelsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN hconj)
    (h : ℤ) (hcf : CompanionFact (idxDataK D₀ kSel 11 h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel 11 h).toRCData.S (idxDataK D₀ kSel 11 h).toRCData.kfin)
    (hc : CharOver serre cmj adm_eleven_mx.1 (idxDataK D₀ kSel 11 h).toRCData.kfin F)
    (x : Addr F.b) (hU : (ZInQ.Manuscript.RC.Wiring.unusedAt F x).Nonempty) :
    letI := pkg2_elliptic adm_eleven_mx.1
    AddrStepGap (corePIK hcf (hS2N 11 h adm_eleven_mx) (hN 11 adm_eleven_mx) hFa hc hU
        (hconj 11 h adm_eleven_mx F hc))
      (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N 11 h adm_eleven_mx)
        (hN 11 adm_eleven_mx) hFa hc hU (hconj 11 h adm_eleven_mx F hc))
      (ccl 11 h adm_eleven_mx).cp (ccl 11 h adm_eleven_mx).emb (ccl 11 h adm_eleven_mx).κ
      (ccl 11 h adm_eleven_mx).print hcf (coreHrkK hc) :=
  chainsE10_of_emptyModels milne h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj EM 11 h
    adm_eleven_mx hcf F hFa hc x hU

end Eleven

end ZInQ.Contrib.OneProof.Ms7Mx
