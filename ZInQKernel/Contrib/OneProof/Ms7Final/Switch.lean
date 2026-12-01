import ZInQKernel.Contrib.OneProof.Ms7E2.SelectedCallback
import ZInQKernel.Contrib.OneProof.Ms7E9.Assembly.Switch

/-!
# The switching source of the final edition: selected diagrams at chain slots, the genuine tie at
no-chain slots

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4976–5194), the
derivative switch (tex 4834–4933), tex 4150 (no chain when `U_x = ∅`).

At a chain slot the source is the selected-diagram source `Ms7E2.ChosenSwitchAt` (the raw universal
switching leaves are refuted at nonterminal starts). At a no-chain slot it is the switching chains
of the start stage with every switch tied to the padless derivative Selmer complexes of `C_∅`
(`Ms7E9.NoChainSwitchLeaves9`, for a no-chain presentation of the slot's address and family
character with the text's support), in place of the tie `True`.

* `SlotSourceMS7` (definition, `Prop`), `SwitchInputsMS7 pkg` (definition, `Prop`);
* **`chosenSlotSource_of_MS7`**, **`chosenSwitchInputsE_of_MS7`** (PROVED): the two compose into
  lane E2's slot source, hence into the generic regularity callback
  (`Ms7E2.ms7e2_prim_regular_selected`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Final

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

section Address

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

open scoped Classical in
/-- **The switching source of one slot** (tex 4150, 4834–5194): the selected-diagram source at a
chain slot, the genuinely tied no-chain switching chains at a no-chain slot. Definition. -/
def SlotSourceMS7 : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7E2.ChosenSwitchAt A
  | .noChain L => ∃ N : Ms7E9.NoChainPres C D F x Ψ.toFamily, Ms7E9.NoChainSwitchLeaves9 N L

/-- **The source of the final edition gives lane E2's slot source** (PROVED): identical at a chain
slot; at a no-chain slot through `Ms7E9.noChainSwitchLeaves_of_noChainSwitchLeaves9`. -/
theorem chosenSlotSource_of_MS7 (B : AddrSlot C D F x Ψ U hU h28 hI) (h : SlotSourceMS7 B) :
    Ms7E2.ChosenSlotSource B := by
  cases B with
  | chain A hne => exact h
  | noChain L =>
    obtain ⟨N, hN⟩ := h
    classical
    exact Ms7E9.noChainSwitchLeaves_of_noChainSwitchLeaves9 N L hN

end Address

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The switching source over the slot package** (tex 4834–5194). Definition. -/
def SwitchInputsMS7 (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotSourceMS7 ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter into lane E2's package source** (PROVED). -/
theorem chosenSwitchInputsE_of_MS7 {pkg : GenuineSelmerPackageE W} (h : SwitchInputsMS7 pkg) :
    Ms7E2.ChosenSwitchInputsE pkg :=
  fun Co Ce F hF x => chosenSlotSource_of_MS7 _ (h Co Ce F hF x)

end Package

end ZInQ.Contrib.OneProof.Ms7Final
