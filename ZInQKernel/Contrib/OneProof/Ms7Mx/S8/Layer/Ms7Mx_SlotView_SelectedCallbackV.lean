import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8

/-! S8 phase-2 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV` (generated): its declarations over the phase-2
slot types and the S8 package (the fixed targets of `Ms7Mx.S8` and `Ms7Mx.SlotView` in place of the
phase-1 ones), every other member renamed with the suffix `S8`. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt mem_lambdaHalf_iff_regularAt)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
/-- **The selected source of a phase-2 slot** (tex 4150, 4976–5194; as `SlotView.ChosenSlotSourceV`):
the chain view's switching leaves at a chain address, the view's switching chains at a no-chain
address. Definition. -/
def ChosenSlotSourceVS8 : AddrSlotV2 C D F x U hU → Prop
  | .chain V => ChainSwitchLeavesV V
  | .noChain V => NoChainSwitchGapV V

/-- **The selected source proves regularity of either phase-2 slot** (as
`SlotView.chosen_slot_regularAtV`; the chain case `ChainView.regularAt`). PROVED. -/
theorem chosen_slot_regularAtVS8 (B : AddrSlotV2 C D F x U hU)
    (I : ChosenSlotSourceVS8 B) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) : RegularAt P B.uPrim := by
  cases B with
  | chain V => exact V.regularAt I P hP h2
  | noChain V => exact V.regularAt I P hP h2

/-- **The normal-domain intersection gives membership in `Λ[1/2]`** (as
`Ms7E2.chosen_slot_uPrim_mem`). PROVED. -/
theorem chosen_slot_uPrim_memVS8 (B : AddrSlotV2 C D F x U hU)
    (I : ChosenSlotSourceVS8 B) : B.uPrim ∈ lambdaHalfToFrac.range :=
  (mem_lambdaHalf_iff_regularAt _).mpr fun P _ hP h2 => chosen_slot_regularAtVS8 B I P hP h2

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
/-- **The selected source over the package with views** (as `Ms7E2.ChosenSwitchInputsE`).
Definition. -/
def ChosenSwitchInputsEVS8 (pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ChosenSlotSourceVS8 ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter to the generic assembly callback with views** (as
`Ms7E2.ms7e2_prim_regular_selected`). PROVED. -/
theorem ms7e2_prim_regular_selectedVS8 (pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W)
    (I : ChosenSwitchInputsEVS8 pkg) : PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun Co Ce F hF x =>
    inLamHalf_of_isTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
      (chosen_slot_uPrim_memVS8 _ (I Co Ce F hF x))

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
