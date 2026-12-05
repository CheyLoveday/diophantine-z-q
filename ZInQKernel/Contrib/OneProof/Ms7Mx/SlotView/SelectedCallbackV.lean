import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7E2.SelectedCallback

/-!
# Generic regularity from selected switching diagrams, over the slot with the view

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4976–5194),
tex 4150 (no chain when `U_x = ∅`).

The selected-diagram callback of `Ms7E2.SelectedCallback` over `AddrSlotV`. At a chain slot the
source is main's `Ms7E2.ChosenSwitchAt`; at a no-chain slot it is the view's switching chains
(`NoChainSwitchGapV`), started at the start stage of a representative.

* `ChosenSlotSourceV` (definition, Prop), `chosenSlotSourceV_noChain_iff` (PROVED);
* **`chosen_slot_regularAtV`**, **`chosen_slot_uPrim_memV`** (PROVED);
* `ChosenSwitchInputsEV` (definition, Prop) and **`ms7e2_prim_regular_selectedV`** (PROVED).

Provenance (c).
-/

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

/-- **The selected source of a slot with the view** (tex 4150, 4976–5194; as
`Ms7E2.ChosenSlotSource`): main's selected source at a chain, the view's switching chains at a
no-chain address. Definition. -/
def ChosenSlotSourceV : AddrSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7E2.ChosenSwitchAt A
  | .noChain V => NoChainSwitchGapV V

/-- **The selected source proves regularity of either slot with the view** (as
`Ms7E2.chosen_slot_regularAt`). PROVED. -/
theorem chosen_slot_regularAtV (B : AddrSlotV C D F x Ψ U hU h28 hI)
    (I : ChosenSlotSourceV B) (P : Ideal Lambda) [P.IsPrime]
    (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) : RegularAt P B.uPrim := by
  cases B with
  | chain A hn => exact Ms7E2.chosen_address_regularAt A I P hP h2
  | noChain V => exact V.regularAt I P hP h2

/-- **The normal-domain intersection gives membership in `Λ[1/2]`** (as
`Ms7E2.chosen_slot_uPrim_mem`). PROVED. -/
theorem chosen_slot_uPrim_memV (B : AddrSlotV C D F x Ψ U hU h28 hI)
    (I : ChosenSlotSourceV B) : B.uPrim ∈ lambdaHalfToFrac.range :=
  (mem_lambdaHalf_iff_regularAt _).mpr fun P _ hP h2 => chosen_slot_regularAtV B I P hP h2

/-- At a no-chain view the selected source is definitionally the view's switching chains.
PROVED. -/
theorem chosenSlotSourceV_noChain_iff (V : View C D F x U hU) :
    ChosenSlotSourceV (AddrSlotV.noChain V : AddrSlotV C D F x Ψ U hU h28 hI) ↔
      NoChainSwitchLeavesV V := Iff.rfl

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The selected source over the package with views** (as `Ms7E2.ChosenSwitchInputsE`).
Definition. -/
def ChosenSwitchInputsEV (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    ChosenSlotSourceV ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter to the generic assembly callback with views** (as
`Ms7E2.ms7e2_prim_regular_selected`). PROVED. -/
theorem ms7e2_prim_regular_selectedV (pkg : GenuineSelmerPackageV W)
    (I : ChosenSwitchInputsEV pkg) : PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun Co Ce F hF x =>
    inLamHalf_of_isTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
      (chosen_slot_uPrim_memV _ (I Co Ce F hF x))

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
