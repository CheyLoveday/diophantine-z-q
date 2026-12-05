import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC
attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO
noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Uniform (Lambda lambdaHalfToFrac)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB)
section Final

variable {Lv : GenusLeavesNB} {C₀ : CNGNC} {T : ℕ → ℤ → Finset ℕ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
/-- **Regularity at `t = 0` at every character the final theorem reads** (the hypothesis of tex
4153 at the addresses `x` of the final families `F` of the final datum at every guarded index
`(ℓ, h, δ)`). Definition (a Prop). -/
def PrimRegularFinalNBNCS8 (Lv : GenusLeavesNB)
    (core : CoreFamily6NBS8 D₀ (kSelectionGNC C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv (coordBase6NBS8 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMGNC (thetaAtNBNC Lv (coordBase6NBS8 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOverNB serre Lv.cmJ hadm (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    CorePrimRegularAtNBS8 core ℓ h hadm hcf F hFa hc x

/-- **The unit identity at every character the final theorem reads with an unused prime**
(tex 4150–4152). Definition (a Prop). -/
def UnitFinalNBNCS8 (Lv : GenusLeavesNB)
    (core : CoreFamily6NBS8 D₀ (kSelectionGNC C₀ T) serre Lv.cmJ milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetupNC ((dataMGNC (base3GNBNC Lv (coordBase6NBS8 core) C₀ T) C₀ T ℓ h).withHstar h)) : Prop :=
  ∀ (ℓ : ℕ) (h δ : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) (Co Ce : ℤ) (F : Family)
    (_ : ((dataMGNC (thetaAtNBNC Lv (coordBase6NBS8 core) C₀ T Θ hadm hSel hG) C₀ T ℓ h).withChoices h
      δ).toRCData.FinalFamilyAt Co Ce F)
    (hFa : F.Admissible (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.S
      (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin)
    (hc : CharOverNB serre Lv.cmJ hadm (EmptyChain.idxDataK D₀ (kSelectionGNC C₀ T) ℓ h).toRCData.kfin F)
    (x : Addr F.b),
    (unusedAt F x).Nonempty → CoreUnitAtNBS8 core ℓ h hadm hcf F hFa hc x

end Final

end ZInQ.Contrib.OneProof.Ms7E6
