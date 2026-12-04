import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.Ms7Mx_SlotView_SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8

/-! S8 phase-2 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV` (generated): its declarations over the phase-2
slot types and the S8 package (the fixed targets of `Ms7Mx.S8` and `Ms7Mx.SlotView` in place of the
phase-1 ones), every other member renamed with the suffix `S8`. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
open scoped Classical in
/-- **The switching source of one phase-2 slot** (tex 4150, 4834–5194; as
`SlotView.SlotSourceMS7V`): the chain view's switching leaves at a chain slot, the tied switching
chains of the view at a no-chain slot (for the family character `Ψ`). Definition. -/
def SlotSourceMS7VS8 (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) : AddrSlotV2 C D F x U hU → Prop
  | .chain V => ChainSwitchLeavesV V
  | .noChain V => ∃ N : Ms7E9.NoChainPres C D F x Ψ.toFamily, NoChainSwitchLeaves9V N V

/-- **The source gives the selected source** (as `SlotView.chosenSlotSourceV_of_MS7V`):
identical at a chain slot; at a no-chain view through
`noChainSwitchLeavesV_of_noChainSwitchLeaves9V`. PROVED. -/
theorem chosenSlotSourceV_of_MS7VS8 (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (B : AddrSlotV2 C D F x U hU)
    (h : SlotSourceMS7VS8 Ψ B) : ChosenSlotSourceVS8 B := by
  cases B with
  | chain V => exact h
  | noChain V =>
    obtain ⟨N, hN⟩ := h
    classical
    exact noChainSwitchLeavesV_of_noChainSwitchLeaves9V N V hN

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
/-- **The switching source over the package with views** (as `Ms7Final.SwitchInputsMS7`).
Definition. -/
def SwitchInputsMS7VS8 (pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotSourceMS7VS8 (pkg.fam Co Ce F hF).Ψ ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter into the selected source with views** (as
`Ms7Final.chosenSwitchInputsE_of_MS7`). PROVED. -/
theorem chosenSwitchInputsEV_of_MS7VS8 {pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W} (h : SwitchInputsMS7VS8 pkg) :
    ChosenSwitchInputsEVS8 pkg :=
  fun Co Ce F hF x => chosenSlotSourceV_of_MS7VS8 _ _ (h Co Ce F hF x)

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
