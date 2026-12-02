import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.SigmaB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CCLIQ_Chain
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_NoChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Package
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_W6HPackage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_NoChain_ProducerProved
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E10
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms4Final_Addr_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_E9_MovingSplit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_Small_LevelSupport
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E11_Hconj
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E6_Reg_PrimChar
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E9_BaseZero_Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7Mx_CCLIQ_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_EmptyChain_Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms2Calibration_MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.SigmaB`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreFamily6G4 idxDataK coreCoefK coreMDKG4)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2N producer_hN)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (StartPin0 noChainPresOf coreNCIG4 ncPrints)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ

section Core

/-- **The padded index bijection of the core models** (tex 3877–3892): the field `σB` of
`CCLIQ.CoreInputsMS77GG4`, from Euler characteristic zero of the minimal retained models
(`modelData_euler`). Kind: definition (from the PROVED count). -/
def coreSigmaBG4 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDKG4 (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedG4 D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDKG4 (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedG4 D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDKG4 (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedG4 D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDKG4 (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm)
          hFa hc hU (Ms7E11.hconj_provedG4 D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit) :=
  fun ℓ h hadm hcf F hFa hc x hU =>
    letI := pkg2_elliptic hadm.1
    Fintype.equivOfCardEq (by
      have e := modelData_euler _ (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf.1
        (coreMDKG4 (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
          (producer_hS2N bcdt D₀ kSel ℓ h hadm) (producer_hN hM ℓ hadm) hFa
          hc hU (Ms7E11.hconj_provedG4 D₀ kSel serre cmj ℓ h hadm F hc))
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega)

/-- **The inputs of the core producer of edition MS7.7 without the orientation** (definition,
data): the fields `ccl`, `EM` and `pins` of `CCLIQ.CoreInputsMS77GG4`; the orientation `σB` is
`coreSigmaBG4` (PROVED count). -/
structure CoreInputsMS77GQG4 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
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
  EM : Ms7Mx.EmptyModelsE10G4 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob
    (producer_hS2N bcdt D₀ kSel) (producer_hN hM) (Ms7E11.hconj_provedG4 D₀ kSel serre cmj)
  /-- MANUSCRIPT (tex 3705–3876): the start pairing of `C_∅` at every stage -/
  pins : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
      (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOverG4 serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (h0 : unusedAt F x = ∅),
      letI := pkg2_elliptic hadm.1
      ∀ s, StartPin0 (noChainPresOf (coreNCIG4 bcdt hM ℓ h hadm hcf F hFa hc x h0)) s

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {bcdt : ZInQ.Manuscript.PoleS12.BCDTThmA}
  {hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform}
  {hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo}
  {h51 : MilneADT_I_5_1_totallyComplex}
  {h23 : MilneADT_I_2_3_trivial} {hlcd : MilneLocalDimensionTwo}
  {hloc : MilneLocalFiniteness} {hglob : MilneGlobalFiniteness}
/-- **The new inputs give the inputs of edition MS7.7** (definition): `σB := coreSigmaBG4`. -/
def CoreInputsMS77GQG4.toMS77G
    (K : CoreInputsMS77GQG4 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob) :
    CoreInputsMS77GG4 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob where
  ccl := K.ccl
  EM := K.EM
  σB := coreSigmaBG4 D₀ kSel serre cmj milne bcdt hM hGD h51 h23 hlcd hloc hglob
  pins := K.pins

end Core

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
