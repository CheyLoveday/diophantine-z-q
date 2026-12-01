import ZInQKernel.Contrib.OneProof.Ms4Repair.CoreGaps

/-!
# The core family of the final theorem from the isolated statements

Manuscript `diophantine_zq.tex`, tex 2595–2603, 3500–3702, 3705–3876, 3877–3892, 4142–4194 (4150:
`U_x = ∅`), 4385–4451, 4470–4472.

`CoreFamily C₀ T D₀ serre cmj milne iwasawa` asks for an address core at every `ℓ > 0`, `h`,
admissible family `F` carrying a character over the companion (`CharOver`, whose chosen witness is
the character of the core) and address `x`. Here:

* `hrk_of_inputsOver` (PROVED): the moving primes of a character with `InputsOver k` do not
  divide `k`;
* `CCLData` (data): the Cai–Chen–Liu print over `K` with its parametrization, embedding and
  identification;
* `coreCoef`, `coreChar`, `corePI`, `coreEI`, `coreMD`, `coreEMD` (definitions): the coefficient
  datum, the character, the presentation inputs and the model data of the cores;
* **`coreFamily_ofGaps`** (definition): `CoreFamily` from the prints, the companion facts of the
  index data, the primes of `2N` in their support and of `3ℓ` dividing `2N`, `CCLData`, and the
  isolated statements: `MovingConjInversion` of each character, the step data and the
  orientation `σB` at every address, and at the addresses with no unused prime the two places of
  the one index (`PadPlaces`) and the start pin.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar CCLThm2_15AppliedWithUnits)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3E2.NormCochain (CSTParam FullAnchor)

attribute [local instance] Classical.propDecidable

/-- **The moving primes avoid `k`** (tex 2920–2921, 3677): the moving prime of each stage is
outside the excluded set (`r_good`), which contains the primes of `k` (`InputsOver k`). PROVED. -/
theorem hrk_of_inputsOver {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
    (G : GenuineFamilyMovingCharacter K ℓ Q) {k : ℤ} (hover : Ms2Heegner.InputsOver k G)
    (t : ℕ) : ¬ (G.r (t + 1) : ℤ) ∣ k := by
  intro hd
  exact (G.r_good (t + 1)).2.2.2.1 ((hover (t + 1)).2 _ (G.r_prime (t + 1)) hd)

/-- **The Cai–Chen–Liu print over `K`** (tex 2914–2936) with its parametrization, embedding and
identification. Definition (data). -/
structure CCLData {ℓ : ℕ} (C : TateCoef (Ecurve ℓ)) where
  /-- the modular parametrization data -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of `ℚ̄` -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification `ℚ̄ ≃ K̄` -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K
  /-- the print (Cai–Chen–Liu, Trans. AMS 370 (2018), Theorem 2.15) -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K (FullAnchor (Ecurve ℓ) C.K cp emb κ)

section Family

variable (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
  (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)

/-- **The coefficient datum of the cores at `(ℓ, h)`**: the companion over `postSupport3`.
Definition. -/
abbrev coreCoef (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) : TateCoef (Ecurve ℓ) :=
  @companionCoef ℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin (postSupport3 D₀ (kSelection C₀ T) ℓ h 0)
    (@pkg2_full ℓ _ _ _ (pkg2_elliptic hℓ) _ (postSupport3_six hℓ))

variable {C₀ T D₀} {serre : SerreThm3} {cmj : CMjInteger}

/-- **The character of the cores of a family**: the chosen witness of `CharOver`. Definition. -/
abbrev coreChar {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) :
    GenuineFamilyMovingCharacter (coreCoef C₀ T D₀ ℓ h hℓ).K ℓ F.Q :=
  (Classical.choose hc).toGenuineFamilyMovingCharacter

/-- **The presentation inputs of a core with an unused prime.** Definition. -/
abbrev corePI {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreChar hc)) :
    @PresentationInputs ℓ (coreCoef C₀ T D₀ ℓ h hℓ) (idxData C₀ T D₀ ℓ h).toRCData F x
      (coreChar hc) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D₀ (kSelection C₀ T) ℓ h 0) (postSupport3_six hℓ)
  charPresentationInputs (coreChar hc) (Classical.choose_spec hc).1 hcf hadm hS2N hℓ hN hU hconj

/-- **The inputs of the empty presentation of a core without an unused prime.** Definition. -/
abbrev coreEI {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) {x : Addr F.b}
    (h0 : unusedAt F x = ∅) (hconj : MovingConjInversion (coreChar hc))
    (pp : PadPlaces (C := coreCoef C₀ T D₀ ℓ h hℓ) (coreChar hc) x) :
    @EmptyInputs ℓ (coreCoef C₀ T D₀ ℓ h hℓ) (idxData C₀ T D₀ ℓ h).toRCData F x (coreChar hc) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D₀ (kSelection C₀ T) ℓ h 0) (postSupport3_six hℓ)
  charEmptyInputs (coreChar hc) (Classical.choose_spec hc).1 hcf hadm hS2N hℓ hN h0 hconj pp

end Family

section Producer

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}

/-- The moving primes of the character of the cores avoid `k`. PROVED. -/
theorem coreHrk {ℓ : ℕ} {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (t : ℕ) :
    ¬ ((coreChar hc).r (t + 1) : ℤ) ∣ (idxData C₀ T D₀ ℓ h).toRCData.kfin :=
  hrk_of_inputsOver (coreChar hc) (Classical.choose_spec hc).2 t

/-- **The model data of a core with an unused prime**, along `famU`. Definition. -/
abbrev coreMD {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreChar hc)) :
    ModelData (corePI hcf hS2N hN hadm hc hU hconj) famU :=
  modelDataOf (corePI hcf hS2N hN hadm hc hU hconj) h410 h51 h28 h23 hlcd hloc hglob hcf.1
    famU_le

/-- **The model data of a core without an unused prime**, along `famU`. Definition. -/
abbrev coreEMD {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ} {hℓ : 0 < ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) {x : Addr F.b}
    (h0 : unusedAt F x = ∅) (hconj : MovingConjInversion (coreChar hc))
    (pp : PadPlaces (C := coreCoef C₀ T D₀ ℓ h hℓ) (coreChar hc) x) :
    ModelDataP (emptyPresentationOf (coreEI hcf hS2N hN hadm hc h0 hconj pp)) famU :=
  modelDataEmptyOf (coreEI hcf hS2N hN hadm hc h0 hconj pp) h410 h51 h28 h23 hlcd hloc hglob
    hcf.1 famU_le

/-- **The core family from the isolated statements** (tex 2595–2603, 3500–3702, 3705–3876,
3877–3892, 4142–4194, 4385–4451, 4470–4472): at an address with an unused prime `addrCoreOf`, at
an address without one `addrCoreEmpty`. Definition. -/
def coreFamily_ofGaps {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : ∀ (ℓ : ℕ) (h : ℤ), 0 < ℓ → CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), 0 < ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxData C₀ T D₀ ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, 0 < ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ), CCLData (coreCoef C₀ T D₀ ℓ h hℓ))
    (hconj : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F),
      MovingConjInversion (coreChar hc))
    (chains : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hℓ
      ChainGap (corePI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc hU (hconj ℓ h hℓ F hc))
        milne iwasawa
        (coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
          hU (hconj ℓ h hℓ F hc))
        (ccl ℓ h hℓ).cp (ccl ℓ h hℓ).emb (ccl ℓ h hℓ).κ (ccl ℓ h hℓ).print (hcf ℓ h hℓ)
        (coreHrk hc))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hℓ
      (Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm
          hc hU (hconj ℓ h hℓ F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ)
          hadm hc hU (hconj ℓ h hℓ F hc)).r 2) ≃
      Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm
          hc hU (hconj ℓ h hℓ F hc)).r 1) ⊕
        (Fin ((coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ)
          hadm hc hU (hconj ℓ h hℓ F hc)).r 3) ⊕ Unit))
    (pad : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ → PadPlaces (C := coreCoef C₀ T D₀ ℓ h hℓ) (coreChar hc) x)
    (echains : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hℓ
      StageChainInputs (emptyPresentationOf (coreEI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
          h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)))
        milne iwasawa genuineCochainsInjective_proved
        (coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
          h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)).Gs
        (e2ProviderOnS (emptyPresentationOf (coreEI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
            h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)))
          (fun t _ => e2Empty (coreEI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
            h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0))
            (ccl ℓ h hℓ).cp (ccl ℓ h hℓ).emb (ccl ℓ h hℓ).κ (ccl ℓ h hℓ).print (hcf ℓ h hℓ)
            (coreHrk hc) t)))
    (eσB : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hℓ
      (Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm
          hc h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)).r 0) ⊕ Unit) ⊕
        Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ)
          hadm hc h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)).r 2) ≃
      Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm
          hc h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)).r 1) ⊕
        (Fin ((coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ)
          hadm hc h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0)).r 3) ⊕ Unit))
    (start : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hℓ
      StartLamPinned (echains ℓ h hℓ F hadm hc x h0).toChains) :
    CoreFamily C₀ T D₀ serre cmj milne iwasawa :=
  fun ℓ h hℓ F hadm hc x =>
    letI := pkg2_elliptic hℓ
    if hU : (unusedAt F x).Nonempty then
      addrCoreOf (corePI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc hU (hconj ℓ h hℓ F hc))
        (coreMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
          hU (hconj ℓ h hℓ F hc))
        (ccl ℓ h hℓ).cp (ccl ℓ h hℓ).emb (ccl ℓ h hℓ).κ (ccl ℓ h hℓ).print (hcf ℓ h hℓ)
        (coreHrk hc) (chains ℓ h hℓ F hadm hc x hU) (σB ℓ h hℓ F hadm hc x hU)
    else
      have h0 : unusedAt F x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      addrCoreEmpty (coreEI (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc h0 (hconj ℓ h hℓ F hc)
          (pad ℓ h hℓ F hc x h0))
        (coreEMD h410 h51 milne h23 hlcd hloc hglob (hcf ℓ h hℓ) (hS2N ℓ h hℓ) (hN ℓ hℓ) hadm hc
          h0 (hconj ℓ h hℓ F hc) (pad ℓ h hℓ F hc x h0))
        (ccl ℓ h hℓ).cp (ccl ℓ h hℓ).emb (ccl ℓ h hℓ).κ (ccl ℓ h hℓ).print (hcf ℓ h hℓ)
        (coreHrk hc) (echains ℓ h hℓ F hadm hc x h0) (eσB ℓ h hℓ F hadm hc x h0)
        (start ℓ h hℓ F hadm hc x h0)

end Producer

end ZInQ.Contrib.OneProof.Ms4Repair
