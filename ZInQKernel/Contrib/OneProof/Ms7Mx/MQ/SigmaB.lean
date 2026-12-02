import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RelaxedCount
import ZInQKernel.Contrib.OneProof.Ms7Mx.CCLIQ.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount

/-!
# The padded index bijection of the core models, PROVED (`K.σB`)

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892, the padded index
bijection), Lemma `ex:limits-inner-limit` (tex 4391–4399) and the counts of tex 4519–4575.

The field `σB` of `CCLIQ.CoreInputsMS77G` asks, at every core with an unused prime, a bijection
`(Fin r₀ ⊕ 1) ⊕ Fin r₂ ≃ Fin r₁ ⊕ (Fin r₃ ⊕ 1)` for the rank tuple `r` of the minimal retained
models (`coreMDK`). These are the residual ranks of the full-chain complex
`stagedCx P s (chainT …)` at a retained stage, so `r₀ + r₂ = r₁ + r₃` (`stagedT_heul`) and the
bijection exists.

* **`modelData_euler`** (PROVED from the prints): `r 0 + r 2 = r 1 + r 3` for model data of a
  presentation input along any ultrafilter;
* **`coreSigmaB`** (definition, from the PROVED count): the field `σB`;
* `CoreInputsMS77GQ` (data): the fields of `CCLIQ.CoreInputsMS77G` without `σB`;
  `CoreInputsMS77GQ.toMS77G` (definition) fills it with `coreSigmaB`, `CoreInputsMS77G.toQ`
  (definition) forgets it;
* **`coreMS77_toMS77G_Q`** (PROVED, `rfl`): at the new inputs the core family `coreMS77` is the
  producer `coreFamily6G` at the orientation `coreSigmaB`.

Kinds: definitions and PROVED.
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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6 idxDataK coreCoefK coreMDK)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCI ncPrints)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

/-! ### Euler characteristic zero for the minimal retained models -/

section Euler

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The rank tuple of the minimal retained models has Euler characteristic zero**
(tex 4391–4399, 4519–4575): for model data of a presentation input, `r 0 + r 2 = r 1 + r 3`.
The ranks are the residual ranks of `stagedCx P s (chainT …)` at a retained stage `s`
(`ModelData.hr`, a `U`-large set, so nonempty). Kind: PROVED from the prints. -/
theorem modelData_euler (I : PresentationInputs (D := D) (x := x) G)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    {U : Ultrafilter ℕ} (M : Ms4Address.ModelData I U) : M.r 0 + M.r 2 = M.r 1 + M.r 3 := by
  obtain ⟨s, hs⟩ := M.hG.exists
  have hr := M.hr s hs
  have e := fun T => stagedT_heul (stagedPresentationOf I) h410 h51 h28 h23 hlcd hloc hglob
    (stagedPresentationOf_hpl I) hk0 (pinned_of I)
    (Ms7Mx.EM.stagedKummerResidualCount_mattuck (stagedPresentationOf I)) T s
  rw [← hr 0, ← hr 1, ← hr 2, ← hr 3]
  exact e _

end Euler

/-! ### The orientation of the core models and the inputs without it -/

section Core

/-- **The padded index bijection of the core models** (tex 3877–3892): the field `σB` of
`CCLIQ.CoreInputsMS77G`, from Euler characteristic zero of the minimal retained models
(`modelData_euler`). Kind: definition (from the PROVED count). -/
def coreSigmaB (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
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
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit) :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    Fintype.equivOfCardEq (by
      have e := modelData_euler _ (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf.1
        (coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc))
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega)

/-- **The inputs of the core producer of edition MS7.7 without the orientation** (definition,
data): the fields `ccl`, `EM` and `pins` of `CCLIQ.CoreInputsMS77G`; the orientation `σB` is
`coreSigmaB` (PROVED count). -/
structure CoreInputsMS77GQ (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) : Type 1 where
  /-- PRINT (Cai–Chen–Liu, Theorem 2.15; tex 2914–2936): the coefficient data of the core
  coefficients, the print asked only over an imaginary quadratic field of discriminant `≠ −3, −4`,
  at the indices with a companion fact -/
  ccl : CCLG D₀ kSel
  /-- MANUSCRIPT (tex 4391–4406): the empty models at every retained stage of the chains -/
  EM : Ms7Mx.EmptyModelsE10 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
    (producer_hS2N bcdt D₀ kSel) (producer_hN hM) (Ms7E11.hconj_proved D₀ kSel serre cmj)
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The new inputs give the inputs of edition MS7.7** (definition): `σB := coreSigmaB`. -/
def CoreInputsMS77GQ.toMS77G
    (K : CoreInputsMS77GQ D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  EM := K.EM
  σB := coreSigmaB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob
  pins := K.pins

/-- **The inputs of edition MS7.7 give the new ones** (definition): `σB` forgotten. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ.CoreInputsMS77G.toQ
    (K : CoreInputsMS77G D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GQ D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  EM := K.EM
  pins := K.pins

/-- **Fit with the core producer** (PROVED, `rfl`): at the new inputs the core family of
edition MS7.7 is `coreFamily6G` at the guarded data, the step data from the empty models, the
orientation `coreSigmaB` and the genuine no-chain cores at the start pins. -/
theorem coreMS77_toMS77G_Q (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS77GQ D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    coreMS77 iwasawa K.toMS77G =
      coreFamily6G (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl
        (chainsE10G_of_emptyModels milne bcdt hM hGD h51 h23 hlcd hloc hglob K.ccl K.EM)
        (coreSigmaB D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob)
        (noChainProducerG bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob) K.ccl K.pins) :=
  rfl

/-- Forgetting and refilling the orientation is the identity on the new inputs (PROVED, `rfl`). -/
example (K : CoreInputsMS77GQ D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    K.toMS77G.toQ = K :=
  rfl

end Core

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
