import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms75Final.Post

/-!
# The narrowed base-zero leaf with the view (edition MS7.5)

Manuscript `diophantine_zq.tex`, base zero (tex 4330–4376, with the stage comparisons
tex 3933–3968, 4005–4018, 5315–5335); no chain when `U_x = ∅` (tex 4150).

As the base-zero part of `Ms75Final.Post`, over the slot with the view: at a chain slot the
narrowed inputs `Ms75Final.BaseZeroInputs4LMx` (the stage comparisons built, the chain branch of
the tree, unchanged); at a no-chain address the base-zero model at the view.

* `SlotBaseZero9AtMxV`, **`BaseZeroLeafE9MxV`** (definitions, `Prop`);
* `SlotBaseZero9AtMxV.toE9`, **`BaseZeroLeafE9MxV.toE9`** (PROVED): the narrowed leaves give the
  restored leaves with the view.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms75Final (BaseZeroInputs4LMx)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Slot

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- **Base zero at a slot with the view of the address `0`, narrowed** (tex 4330–4376, 4150): at
a chain slot, the narrowed inputs; at a no-chain address, the base-zero model at the view.
Definition (`Prop`). -/
def SlotBaseZero9AtMxV (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) :
    AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, BaseZeroInputs4LMx A hcomp hM hls hadm
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- **The narrowed slot leaf gives the restored slot leaf with the view** (PROVED). -/
theorem SlotBaseZero9AtMxV.toE9 {hcomp : CompanionFactSeven W.toRCData}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ} :
    ∀ {a : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI}, SlotBaseZero9AtMxV hcomp hls hadm a →
      SlotBaseZero9AtV hcomp a
  | .chain _ _, h => fun hM => (h hM).toL
  | .noChain _, h => h

end Slot

/-- **The narrowed base-zero leaf over the package with the view** (tex 4330–4376): under the
rank hypotheses, at every final family, the narrowed base zero at the slot of the address `0`.
Definition (`Prop`). -/
def BaseZeroLeafE9MxV (pkg : GenuineSelmerPackageV W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxV hcomp hls hadm ((pkg.fam Co Ce F hF).addr 0)

/-- **The narrowed leaf gives the restored leaf with the view** (PROVED). -/
theorem BaseZeroLeafE9MxV.toE9 {pkg : GenuineSelmerPackageV W}
    {hcomp : CompanionFactSeven W.toRCData} {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3}
    {hadm : Adm ℓ} (h : BaseZeroLeafE9MxV pkg hcomp hls hadm) : BaseZeroLeafE9V pkg hcomp :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxV.toE9 (h hSel hk Co Ce F hF)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
