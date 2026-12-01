import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Tie
import ZInQKernel.Contrib.OneProof.Ms7E9.NoChain.Model

/-!
# The switching leaf over the slot with the genuine tie at a no-chain slot

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4976–5194), the
derivative switch (tex 4834–4933), the inner limit (tex 4391–4451) and tex 4150 (no chain when
`U_x = ∅`).

MS6's switching leaf `Ms6Final.EmptyChain.SwitchLeavesE` asks at a no-chain slot the switching
chains of the start stage with the tie `True`. Here:

* `SlotSwitchLeaves9` (definition, `Prop`): at a chain slot exactly MS6's (and MS3's) per-address
  statement `SwitchLeavesAt A false`; at a no-chain slot, for the no-chain presentation of the
  address (the text's support `S₀(s)` for the slot's address and the family's moving character,
  no pad), the switching chains of the start stage with every switch tied to the padless
  derivative Selmer complexes of `C_∅` (`NoChainSwitchLeaves9`, the ties `noChainTieNq`,
  `noChainTieQ`: stage data at the chain support `∅`);
* **`SwitchLeavesE9 pkg`** (definition, `Prop`);
* **`slotSwitchLeaves_of_9`**, **`SwitchLeavesE9.toE`** (PROVED): the adapters into MS6's slot leaf
  and leaf `sw`.

At `U_x = ∅` there is no chain step, so the chain support of the tie is `∅` and the start
configuration of every switching chain is the start stage of the slot (`hc₀`); at a no-chain slot
built from a core with a genuine pin, that start stage is built from the limit of the genuine
models of `C_∅` (`NoChainGenuine.limCxL_eq`, `NoChainGenuine.startStage_model`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (SwitchLeavesAt NoChainSwitchLeaves SlotSwitchLeaves
  SwitchLeavesE)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

open scoped Classical in
/-- **The switching leaf of one slot, with the genuine tie at a no-chain slot** (tex 4150,
4834–5194). Definition. -/
def SlotSwitchLeaves9 : AddrSlot C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => SwitchLeavesAt A false
  | .noChain L => ∃ N : NoChainPres C D F x Ψ.toFamily, NoChainSwitchLeaves9 N L

/-- **The adapter into MS6's slot leaf** (PROVED). -/
theorem slotSwitchLeaves_of_9 (A : AddrSlot C D F x Ψ U hU h28 hI) (h : SlotSwitchLeaves9 A) :
    SlotSwitchLeaves A := by
  cases A with
  | chain A hne => exact h
  | noChain L =>
    obtain ⟨N, hN⟩ := h
    classical
    exact noChainSwitchLeaves_of_noChainSwitchLeaves9 N L hN

section Package

variable {W : WData ℓ}

/-- **The switching leaf over the package with the slot, with the genuine tie at the no-chain
slots** (tex 4834–5194). Definition. -/
def SwitchLeavesE9 (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    SlotSwitchLeaves9 ((pkg.fam Co Ce F hF).addr x)

/-- **The adapter into MS6's leaf `sw`** (PROVED). -/
theorem SwitchLeavesE9.toE {pkg : GenuineSelmerPackageE W} (h : SwitchLeavesE9 pkg) :
    SwitchLeavesE pkg :=
  fun Co Ce F hF x => slotSwitchLeaves_of_9 _ (h Co Ce F hF x)

end Package

end ZInQ.Contrib.OneProof.Ms7E9
