import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RepP

/-!
# Base zero with the view: the witnesses of the narrowed leaf fixed

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376); the support conditions read by the
stage comparisons (tex 2720–2741, 2729–2730, 4489–4490, 2839, 5276–5277); no chain when
`U_x = ∅` (tex 4150).

As the slot part of `Ms7Mx.MQ.RepP`, over the slot and the core with the view: at a chain slot the
inputs with the witnesses fixed, `MQ.BaseZeroInputs4LMxP` (the chain branch of the tree,
unchanged), and the condition `PkInStageSupport`; at a no-chain address the base-zero model at the
view and no condition.

* `SlotPkV`, `CoreSlotPkV`, `PackageSlotPkV` (definitions, `Prop`); `slotPk_toSlot_retargetV`
  (PROVED): retargeting and packaging a core with the view keep the condition;
* `SlotBaseZero9AtMxPV`, `BaseZeroLeafE9MxPV` (definitions, `Prop`);
* `SlotBaseZero9AtMxPV.toMx`, **`BaseZeroLeafE9MxPV.toMx`** (PROVED): given the condition, the
  leaf with the witnesses fixed gives `BaseZeroLeafE9MxV`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (DivTowersAll BaseZeroInputs4LMxP)

section Slots

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **`PkInStageSupport` at a slot with the view**: at a chain slot, for its package; at a
no-chain address, no condition. Definition (`Prop`). -/
def SlotPkV : AddrSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7Mx.E4.PkInStageSupport A.P A.Gs
  | .noChain _ => True

/-- **`PkInStageSupport` at a core with the view**. Definition (`Prop`). -/
def CoreSlotPkV : CoreSlotV C D F x Ψ U hU h28 hI → Prop
  | .chain A _ => Ms7Mx.E4.PkInStageSupport A.P A.Gs
  | .noChain _ => True

/-- **Retargeting and packaging a core with the view keep the condition** (as
`MQ.slotPk_toSlot_retarget`). PROVED. -/
theorem slotPk_toSlot_retargetV (D' : RCData ℓ) :
    ∀ (s : CoreSlotV C D F x Ψ U hU h28 hI), CoreSlotPkV s → ∀ hp ht,
      SlotPkV ((s.retarget D').toSlot hp ht)
  | .chain _ _, hs, _, _ => hs
  | .noChain _, _, _, _ => trivial

end Slots

section Leaf

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Base zero at a slot with the view of the address `0`, with the witnesses fixed**: at a
chain slot, `MQ.BaseZeroInputs4LMxP`; at a no-chain address, the base-zero model at the view.
Definition (`Prop`). -/
def SlotBaseZero9AtMxPV {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (hcomp : CompanionFactSeven W.toRCData) (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ)
    (hDT : DivTowersAll ℓ) : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, BaseZeroInputs4LMxP A hcomp hM hls hadm hDT
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- **The slot leaf with the witnesses fixed gives the narrowed slot leaf with the view**, given
the condition at the slot. PROVED. -/
theorem SlotBaseZero9AtMxPV.toMx {C : TateCoef (Ecurve ℓ)} {F : Family}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : DivTowersAll ℓ} :
    ∀ {a : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI}, SlotPkV a →
      SlotBaseZero9AtMxPV hcomp hls hadm hDT a → SlotBaseZero9AtMxV hcomp hls hadm a
  | .chain _ _, hp, h => fun hM => (h hM).toMx hp
  | .noChain _, _, h => h

/-- **The base-zero leaf with the view, with the witnesses fixed** (tex 4330–4376). Definition
(`Prop`). -/
def BaseZeroLeafE9MxPV (pkg : GenuineSelmerPackageV W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxPV hcomp hls hadm hDT ((pkg.fam Co Ce F hF).addr 0)

/-- **The condition at the address-`0` slots of a package with the view**. Definition
(`Prop`). -/
def PackageSlotPkV (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    SlotPkV ((pkg.fam Co Ce F hF).addr 0)

/-- **New ⇒ old with the view**: given the condition at the address-`0` slots, the leaf with the
witnesses fixed gives `BaseZeroLeafE9MxV`. PROVED. -/
theorem BaseZeroLeafE9MxPV.toMx {pkg : GenuineSelmerPackageV W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {hDT : DivTowersAll ℓ} (hP : PackageSlotPkV pkg)
    (h : BaseZeroLeafE9MxPV pkg hcomp hls hadm hDT) : BaseZeroLeafE9MxV pkg hcomp hls hadm :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxPV.toMx (hP Co Ce F hF) (h hSel hk Co Ce F hF)

end Leaf

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
