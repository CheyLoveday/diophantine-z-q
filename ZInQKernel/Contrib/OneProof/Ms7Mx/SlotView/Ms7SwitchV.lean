import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV

/-!
# The switching source of the final edition over the slot with the view

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4976–5194), the
derivative switch (tex 4834–4933), tex 4150 (no chain when `U_x = ∅`).

The source of `Ms7Final.Switch` over `AddrSlotV`. At a chain slot it is main's selected-diagram
source `Ms7E2.ChosenSwitchAt`; at a no-chain view it is the view's switching chains with every
switch tied to the padless derivative Selmer complexes (`NoChainSwitchLeaves9V`, for a no-chain
presentation of the slot's address and family character).

* `SlotSourceMS7V` (definition, Prop), `SwitchInputsMS7V pkg` (definition, Prop);
* **`chosenSlotSourceV_of_MS7V`**, **`chosenSwitchInputsEV_of_MS7V`** (PROVED): they compose into
  the selected source with views, hence into the regularity callback
  (`primRegularityInputsHPK_of_MS7V`, PROVED).

Provenance (c).
-/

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
/-- **The switching source of one slot with the view** (tex 4150, 4834–5194; as
`Ms7Final.SlotSourceMS7`): the selected-diagram source at a chain slot, the tied switching chains
of the view at a no-chain slot. Definition. -/
def SlotSourceMS7V : AddrSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7E2.ChosenSwitchAt A
  | .noChain V => ∃ N : Ms7E9.NoChainPres C D F x Ψ.toFamily, NoChainSwitchLeaves9V N V

/-- **The source gives the selected source with views** (as `Ms7Final.chosenSlotSource_of_MS7`):
identical at a chain slot; at a no-chain view through
`noChainSwitchLeavesV_of_noChainSwitchLeaves9V`. PROVED. -/
theorem chosenSlotSourceV_of_MS7V (B : AddrSlotV C D F x Ψ U hU h28 hI)
    (h : SlotSourceMS7V B) : ChosenSlotSourceV B := by
  cases B with
  | chain A hne => exact h
  | noChain V =>
    obtain ⟨N, hN⟩ := h
    classical
    exact noChainSwitchLeavesV_of_noChainSwitchLeaves9V N V hN

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The switching source over the package with views** (as `Ms7Final.SwitchInputsMS7`).
Definition. -/
def SwitchInputsMS7V (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotSourceMS7V ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter into the selected source with views** (as
`Ms7Final.chosenSwitchInputsE_of_MS7`). PROVED. -/
theorem chosenSwitchInputsEV_of_MS7V {pkg : GenuineSelmerPackageV W} (h : SwitchInputsMS7V pkg) :
    ChosenSwitchInputsEV pkg :=
  fun Co Ce F hF x => chosenSlotSourceV_of_MS7V _ (h Co Ce F hF x)

/-- The package regularity leaf from the switching source with views. PROVED. -/
theorem primRegularityInputsHPK_of_MS7V {pkg : GenuineSelmerPackageV W}
    (h : SwitchInputsMS7V pkg) : PrimRegularityInputsHPK W.toRCData :=
  ms7e2_prim_regular_selectedV pkg (chosenSwitchInputsEV_of_MS7V h)

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
