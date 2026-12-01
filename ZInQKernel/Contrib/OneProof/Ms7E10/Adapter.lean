import ZInQKernel.Contrib.OneProof.Ms7E10.StepData

/-!
# The adapter: the producer's argument `chains` from the isolated step data

Manuscript `diophantine_zq.tex`, tex 4142–4194 (4153, 4157–4175), 4391–4406.

The core producer `EmptyChain.coreFamily6_ofGaps` takes, at every core address with an unused
prime (`U_x ≠ ∅`), the argument `chains`, of type `ChainGap …` (an `@[reducible]` definition whose
value is `StageChainInputs (stagedPresentationOf I) h28 hI genuineCochainsInjective_proved M.Gs
(e2ProviderOnS …)`). Here:

* `AddrStepGap I M …` (definition): the three isolated statements of `StepData` at the
  constructed presentation, retained stages and lane E2's provider;
* `stagedPresentationOf_ps_pos` (PROVED): at an address with an unused prime the chain is not
  empty;
* **`chainGapOf`** (definition): the exact `ChainGap` from `AddrStepGap`, every pin PROVED
  (`StepGap.toInputs`); **`addrStepGapOf`** (definition): the converse, so `AddrStepGap` is no
  stronger than `ChainGap`;
* `ChainsE10` (definition), **`chainsOfE10`** (definition): the producer's argument `chains`, of
  its exact type, from the isolated step data at every core; **`coreFamily6_ofE10`**
  (definition): the core family with `chains` replaced by the isolated step data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E10

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

attribute [local instance] Classical.propDecidable

/-! ### At one address -/

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The isolated step data at the constructed presentation, retained stages and provider**
(tex 4153, 4157–4175, 4391–4406). Definition. -/
abbrev AddrStepGap (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ}
    (M : ModelData I U) (cp : CSTParam (Ecurve ℓ)) (emb : Qbar →ₐ[ℚ] ℂ)
    (κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
    (print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ))
    (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) : Type 1 :=
  StepGap (stagedPresentationOf I) M.Gs
    (e2ProviderOnS (stagedPresentationOf I) (fun t _ => addrE2 I cp emb κ print hcf hrk t))

/-- **At an address with an unused prime the chain is not empty**: its length is `|U_x|`.
PROVED. -/
theorem stagedPresentationOf_ps_pos (I : PresentationInputs (D := D) (x := x) G) :
    0 < (stagedPresentationOf I).ps.length := by
  change 0 < (unusedAt F x).toList.length
  rw [Finset.length_toList]
  exact Finset.card_pos.mpr I.hU

/-- **The producer's step data from the isolated statements** (tex 4153, 4157–4175,
4391–4406): the exact `ChainGap`, with every pin PROVED (`StepGap.toInputs`). Definition. -/
def chainGapOf (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ} {M : ModelData I U}
    {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)}
    {hcf : CompanionFact D} {hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin}
    (Q : AddrStepGap I M cp emb κ print hcf hrk) : ChainGap I h28 hI M cp emb κ print hcf hrk :=
  Q.toInputs M.hpos (stagedPresentationOf_ps_pos I)

/-- **The isolated statements from the producer's step data** (`StepGap.ofInputs`): they are no
stronger than `ChainGap`. Definition. -/
def addrStepGapOf {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ} {M : ModelData I U}
    {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)}
    {hcf : CompanionFact D} {hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin}
    (Qc : ChainGap I h28 hI M cp emb κ print hcf hrk) : AddrStepGap I M cp emb κ print hcf hrk :=
  StepGap.ofInputs Qc

/-- The retentions of the produced step data are the given ones. PROVED (`rfl`). -/
theorem chainGapOf_R (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ} {M : ModelData I U}
    {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K}
    {print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)}
    {hcf : CompanionFact D} {hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin}
    (Q : AddrStepGap I M cp emb κ print hcf hrk) : (chainGapOf h28 hI Q).R = Q.chain.R :=
  rfl

end Address

/-! ### At the core producer -/

section Producer

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The isolated step data at every core address with an unused prime** (tex 4153, 4157–4175,
4391–4406): the binder type of the producer's `chains`, with `ChainGap` replaced by
`AddrStepGap`. Definition. -/
def ChainsE10 (milne : MilneADT_I_2_8)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc)) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    AddrStepGap (corePIK hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc hU (hconj ℓ h hadm F hc))
      (coreMDK h410 h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa hc
        hU (hconj ℓ h hadm F hc))
      (ccl ℓ h hadm).cp (ccl ℓ h hadm).emb (ccl ℓ h hadm).κ (ccl ℓ h hadm).print hcf
      (coreHrkK hc)

/-- **The producer's argument `chains`, of its exact type, from the isolated step data**
(`chainGapOf` at every core address with an unused prime). Definition. -/
def chainsOfE10 {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    {h410 : MilneADT_I_4_10_totallyComplex} {h51 : MilneADT_I_5_1_totallyComplex}
    {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
    {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}
    {hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S}
    {hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)}
    {ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1)}
    {hconj : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingConjInversion (coreCharK hc)}
    (E : ChainsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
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
        (coreHrkK hc) :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)

/-- **The core family with the step data built from the isolated statements**: the producer
`coreFamily6_ofGaps` with `chains := chainsOfE10 E`. Definition. -/
def coreFamily6_ofE10 {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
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
    (E : ChainsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj)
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
  coreFamily6_ofGaps h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj (chainsOfE10 E) σB noChain

/-- The core family of `coreFamily6_ofE10` is the producer's at `chains := chainsOfE10 E`.
PROVED (`rfl`). -/
theorem coreFamily6_ofE10_eq {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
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
    (E : ChainsE10 milne h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj) σB noChain :
    coreFamily6_ofE10 (iwasawa := iwasawa) h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj E σB
        noChain =
      coreFamily6_ofGaps h410 h51 h23 hlcd hloc hglob hS2N hN ccl hconj (chainsOfE10 E) σB
        noChain :=
  rfl

end Producer

end ZInQ.Contrib.OneProof.Ms7E10
