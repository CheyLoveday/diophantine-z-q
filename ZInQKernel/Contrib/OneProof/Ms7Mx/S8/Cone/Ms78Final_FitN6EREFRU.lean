import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFRU
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FinalN6R
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_MQ_RepPNNB
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms7Mx_MQ_SigmaBN
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RF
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

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFRU` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

noncomputable section

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda)
namespace ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]
  {C : TateCoef (Ecurve ℓ)}
  {D : RCData ℓ}
  {F : Family}
  {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}
/-- **The unit identity of a core slot at an address with an unused prime** (tex 4147–4152,
4185–4194): the slot is an address core (`ZInQ.Contrib.OneProof.Ms7Mx.SlotView.NoChainCoreV.hU0`), whose corrected coordinate is a
`Λ`-unit times its primitive coordinate (`AddrCore.exists_unit_uTildeLim`). Kind: PROVED. -/
theorem exists_unit_of_nonemptyS8 (S : ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8 C D F x Ψ U hU h28 hI)
    (hne : (unusedAt F x).Nonempty) :
    ∃ ε : Lambdaˣ, S.uT = algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * S.uP := by
  cases S with
  | chain K =>
    obtain ⟨ε, h⟩ := K.exists_unit
    exact ⟨ε, h⟩
  | noChain N => exact absurd N.hU0 hne.ne_empty

end ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8

namespace ZInQ.Contrib.OneProof.Ms7E6

/-- **The unit identity holds for every core family** (tex 4147–4152, 4185–4194): at every
character the final theorem reads with an unused prime, `ũ_x = ε_x u_{prim,x}` with
`ε_x ∈ Λ^×` (`ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8.exists_unit_of_nonempty`). Kind: PROVED. -/
theorem unitFinalNBNC_of_coresS8 {C₀ : Ms6Final.CNGNC} {T : ℕ → ℤ → Finset ℕ}
    {D₀ : ∀ ℓ : ℕ, ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At}
    {milne : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {iwasawa : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesNB) core Θ :
    UnitFinalNBNCS8 (C₀ := C₀) (T := T) (D₀ := D₀) (serre := serre) (milne := milne)
      (iwasawa := iwasawa) Lv core Θ := by
  intro ℓ h δ hadm hcf hSel hG Co Ce F _ hFa hc x hne
  have := Ms2Final.pkg2_elliptic hadm.1
  exact ZInQ.Contrib.OneProof.Ms7Mx.S8.CoreSlotS8.exists_unit_of_nonemptyS8 (core ℓ h hadm hcf F hFa hc x) hne

end ZInQ.Contrib.OneProof.Ms7E6
