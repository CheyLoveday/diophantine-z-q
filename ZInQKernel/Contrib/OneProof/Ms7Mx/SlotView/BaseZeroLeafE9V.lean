import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Leaf

/-!
# The restored base-zero slot leaf with the view

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5)
(tex 3895–3968), the fixed orientations (tex 2914–2936), the ultrafilter (tex 4401–4406) and
tex 4150 (no chain when `U_x = ∅`).

As `Ms7E9.BaseZero.Leaf`, over the slot with the view: at a chain slot the inputs
`Ms7E9.BaseZeroInputs4L` over its address package (the chain branch of the tree, unchanged); at a
no-chain address the base-zero model at the view, `BaseZeroViewModel` (no functional entry of
the stage matrices is read).

* `SlotBaseZero9AtV`, `SlotBaseZero9V`, **`BaseZeroLeafE9V`** (definitions, `Prop`);
* `SlotBaseZero9AtV.model` (PROVED): the base-zero model at every slot with the view;
* **`BaseZeroLeafE9V.toE`** (PROVED): the leaf `BaseZeroLeafV`, given the moving character over
  the companion at every final family; `BaseZeroLeafE9V.toE_w6hNBV` (PROVED): the same at a
  final package with the view, as `Ms7E9.BaseZeroLeafE9.toE_w6hNB`.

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
open ZInQ.Contrib.OneProof.Ms7E9 (BaseZeroInputs4L)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Slot

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- **Base zero at a slot with the view of the address `0`** (tex 4330–4376, 4150): at a chain
slot, the inputs over its address package (whenever the moving character is over the companion);
at a no-chain address, the base-zero model at the view. Definition (`Prop`). -/
def SlotBaseZero9AtV (hcomp : CompanionFactSeven W.toRCData) :
    AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, Nonempty (BaseZeroInputs4L A hcomp hM)
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- **The base-zero model at every slot with the view** (PROVED): at a chain slot by
`Ms7E9.BaseZeroInputs4L.toSlotModel`, at a no-chain address as given. -/
theorem SlotBaseZero9AtV.model {hcomp : CompanionFactSeven W.toRCData} :
    ∀ {a : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI}, SlotBaseZero9AtV hcomp a →
      InputsOver W.toRCData.kfin Ψ → BaseZeroModelAt a
  | .chain _ hne, h, hM => (h hM).elim fun M => toSlotModelV M hne
  | .noChain _, h, _ => h

end Slot

/-- **Base zero at the slot of the address `0` of a family package with the view**
(tex 4330–4376). Definition (`Prop`). -/
def SlotBaseZero9V {C : TateCoef (Ecurve ℓ)} {F : Family} {h28 : MilneADT_I_2_8}
    {hI : IwasawaGenerators} (hcomp : CompanionFactSeven W.toRCData)
    (fam : FamilyPackageV C W.toRCData F h28 hI) : Prop :=
  SlotBaseZero9AtV hcomp (fam.addr 0)

/-- **The restored base-zero leaf over the package with the view** (tex 4330–4376): under the
rank hypotheses, at every final family, base zero at the slot of the address `0`. Definition
(`Prop`). -/
def BaseZeroLeafE9V (pkg : GenuineSelmerPackageV W) (hcomp : CompanionFactSeven W.toRCData) :
    Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9V hcomp (pkg.fam Co Ce F hF)

/-- **The restored leaf gives the leaf `BaseZeroLeafV`** (PROVED), given the moving character
over the companion at every final family. -/
theorem BaseZeroLeafE9V.toE {pkg : GenuineSelmerPackageV W}
    {hcomp : CompanionFactSeven W.toRCData} (h : BaseZeroLeafE9V pkg hcomp)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ) :
    BaseZeroLeafV pkg :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtV.model (h hSel hk Co Ce F hF) (hM Co Ce F hF)

/-- **The restored leaf gives the leaf `BaseZeroLeafV` at a final package with the view** (as
`Ms7E9.BaseZeroLeafE9.toE_w6hNB`): over a package with the view whose moving characters are over
the companion at every final family (at the final package, `Ms2Final.w6hFamΨ_inputsOverNB`).
PROVED (`BaseZeroLeafE9V.toE`). -/
theorem BaseZeroLeafE9V.toE_w6hNBV {pkg : GenuineSelmerPackageV W}
    {hcomp' : CompanionFactSeven W.toRCData}
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ)
    (h : BaseZeroLeafE9V pkg hcomp') : BaseZeroLeafV pkg :=
  h.toE hM

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
