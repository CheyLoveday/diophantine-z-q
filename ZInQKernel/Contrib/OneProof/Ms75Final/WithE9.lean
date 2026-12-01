import ZInQKernel.Contrib.OneProof.Ms75Final.Theorem
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Producer

/-!
# Theorem 5.3, edition MS7.5, variant with the genuine no-chain cores (separate variant)

This variant is kept apart from `restrictedConverseGenuine_of_leavesMS75`: its no-chain cores are
built over the companion field of the core coefficients, so their construction reads that
field's definitions.

The producer's no-chain cores `noChain` (any `NoChainCore`) are replaced by the genuine no-chain
cores `Ms7Mx.E9.noChainProducer` (tex 4142–4155, 4391–4451), from:

* `hsplit`: the moving primes of the chosen character split (tex 3566, 3677), kind M;
* `pins`: the start pairing of `C_∅` at every stage (tex 3705–3876), kind M;
* `hS`: the local count of Milne ADT I Lemma 3.3, p. 41 (`Ms7Mx.E9.MilneADT_I_3_3_count`), a print.

The produced core family then carries its genuine pins (`Ms7Mx.E9.coreGenuine9Of`).

* `CoreInputsMS75WithE9`, `CoreInputsMS75WithE9.toCore` (definitions);
* `coreGenuine9_withE9` (definition): the genuine pins of the produced core family;
* **`restrictedConverseGenuine_of_leavesMS75WithE9`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms75Final

section Inputs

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
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (MilneADT_I_3_3_count StartPin0 noChainPresOf coreNCI
  noChainProducer ncPrints coreGenuine9Of)

/-- **The inputs of the core producer with the genuine no-chain cores** (definition, data): the
fields of `CoreInputsMS75` with `noChain` replaced by `hsplit`, `pins` and the print `hS`. -/
structure CoreInputsMS75WithE9 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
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
  /-- MANUSCRIPT (tex 3566, 3677): the moving primes of the chosen character split -/
  hsplit : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (F : Family)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F),
      MovingPrimesSplit (coreCharK hc).toFamily
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCI bcdt hM ℓ h hadm hcf F hFa hc x h0)) s
  /-- PRINT: Milne ADT I, Lemma 3.3, p. 41 (the local index count) -/
  hS : MilneADT_I_3_3_count


variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
  {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {milne : MilneADT_I_2_8}
  {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}

/-- **The genuine no-chain cores fill the producer's `noChain`** (definition): the inputs of
`CoreInputsMS75` with `noChain := Ms7Mx.E9.noChainProducer …`. -/
def CoreInputsMS75WithE9.toCore
    (K : CoreInputsMS75WithE9 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS75 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  EM := K.EM
  σB := K.σB
  noChain := noChainProducer bcdt hM (ncPrints hGD h51 milne h23 hlcd hloc hglob K.hS) K.ccl
    K.hsplit K.pins

/-- **The genuine pins of the produced core family** (definition, `Ms7Mx.E9.coreGenuine9Of`). -/
def coreGenuine9_withE9 (iwasawa : IwasawaGenerators)
    (K : CoreInputsMS75WithE9 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    Ms7E9.CoreGenuine9 (coreMS75 iwasawa K.toCore) :=
  coreGenuine9Of (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob K.hS K.ccl
    (Ms7Mx.chainsE10_of_emptyModels milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
      (producer_hS2N bcdt D₀ kSel) (producer_hN hM) K.ccl
      (Ms7E11.hconj_proved D₀ kSel serre cmj) K.EM)
    K.σB K.hsplit K.pins

end Inputs

section Thm

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinal UnitFinal w6hAddrData_ofCore6R)
open ZInQ.Contrib.OneProof.Ms72Final (TateRepIntertwining eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74)

/-- **Theorem 5.3, edition MS7.5, with the genuine no-chain cores** (PROVED): the theorem
`restrictedConverseGenuine_of_leavesMS75` at the core inputs `K.toCore`. -/
theorem restrictedConverseGenuine_of_leavesMS75WithE9 (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (hHF : Ms7HK.HasseFrobeniusQuadratic)
    (hTI : TateRepIntertwining) (hFNS : Ms7HK.FrobNonScalarPrime)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : CalibrationBookProps)
    (K : CoreInputsMS75WithE9 D₀ (kSelectionG C₀ T) serre Lv.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.P.bcdt (hM3 Lv) B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6
        (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T) C₀ T ℓ h).withHstar h))
    (hP : PrimRegularFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore) Θ)
    (hε : UnitFinal Lv (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore) Θ)
    (pins : SetupPins74 Lv
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (L : RCLeavesMS75 Lv hWN hW hR
      (EmptyChain.coordBase6 (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T Θ pins
      serre (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51 B
      (eichlerShimuraReduction_of_intertwining hHF hTI hFNS)
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6R (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)
          (D := pinLstarG (thetaAt Lv (EmptyChain.coordBase6
            (coreMS75 (Ms7E23.iwasawa_of_JW jw nsw) K.toCore)) C₀ T Θ hadm hSel hG) C₀)
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining hHF hTI hFNS))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS75 Lv hBFH hWN hW hR C₀ T D₀ serre q21 q23 q28 jw nsw
    hHF hTI hFNS rloc rglob p51 B K.toCore Θ hP hε pins hTa L

end Thm

end ZInQ.Contrib.OneProof.Ms75Final
