import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.PkgS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV

/-!
# Base zero over the S8 package: the base-zero text at a chain slot of the address `0`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5)
(tex 3895–3968); no chain when `U_x = ∅` (tex 4150).

The copies of SV1's base-zero readers (`SlotView.BaseZeroV`, `BaseZeroLocalV`, `BaseZeroLeafE9V`,
`BaseZeroPostV`, `BaseZeroRepPV`) over the phase-2 slot at the address `0`, with SV1's parameter
lists. A phase-2 chain slot is a chain view (the faithful tied core) and carries no address package;
its base-zero input is **the base-zero text at the datum** (`BaseZeroLeafModelText`, the chain case of
the current leaf `BaseZeroLeafInputsText`), at the datum's own coordinate `u_{prim,0}` (ruling (h) of
the integrator, 12:18Z, edition 2; edition 1 read the tree's inputs over an address package at the
address `0`, which cannot be built over the datum, see the P3 checkpoint README), **asked at a
conductor-one anchor base point of the package's anchor data `anc = (cp, emb, κ)`**
(`BaseZeroTextAnchorS8`: for SOME Heegner point datum and SOME full anchor at `anc`, the text at
`MsHeegnerStages.anchorBasePoint`, the descended trace to `E(K)`; edition 3, adb 18:12Z: at the
headline `anc` is the Cai–Chen–Liu data of the core inputs). The no-chain branch is SV1's, at the
view.

* `BaseZeroTextAtS8` (definition: the Heegner property of a point `P₀` over `C.K` and the core of the
  text at `P₀`), `AncS8` (the anchor data), `BaseZeroTextAnchorS8` (definition: the text at a
  conductor-one anchor base point);
* `BaseZeroModelAtS8`, **`BaseZeroLeafS8`** (definitions; `BaseZeroLeafS8` is the counted base-zero
  input with both branches), `BaseZeroLeafS8.toText` (PROVED);
* `SlotBaseZero9AtS8`, `SlotBaseZero9S8`, `BaseZeroLeafE9S8` (definitions), `SlotBaseZero9AtS8.model`,
  `BaseZeroLeafE9S8.toE` (PROVED);
* `SlotBaseZero9AtMxS8`, `BaseZeroLeafE9MxS8` (definitions), their `toE9` (PROVED);
* `SlotPkS8`, `CoreSlotPkS8`, `PackageSlotPkS8` (definitions: no condition, there is no address
  package at a phase-2 slot), `slotPk_toSlot_retargetS8`, `packageSlotPkS8_holds`,
  `SlotBaseZero9AtMxPS8`, `BaseZeroLeafE9MxPS8` (definitions), their `toMx` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (DivTowersAll)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

section Slot

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The base-zero text at a fixed base point** `P₀` over the coefficient field: `P₀` is the Heegner
point of the datum's `k`, and the core of the base-zero text holds at `P₀` (the chain case of
`BaseZeroLeafModelText` with `K := C.K`, `P := P₀`). Definition (`Prop`). -/
def BaseZeroTextAtS8 (D : RCData ℓ) (F : Family) (P₀ : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    Prop :=
  HeegnerDataSqrt (Ecurve ℓ) inferInstance (D.kfin : ℚ) C.K P₀ ∧ Nonempty (BaseZeroCoreText D F P₀)

/-- **The anchor data over the coefficient field**: a Cai–Chen–Liu parameter, an embedding of `Q̄`,
and an identification of `Q̄` with an algebraic closure of `C.K`. Definition (data). -/
abbrev AncS8 (C : TateCoef (Ecurve ℓ)) : Type :=
  ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ) ×
    (ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ) ×
    (ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)

/-- **The base-zero text at a conductor-one anchor base point**: for SOME Heegner point datum `Dh` and
SOME full anchor `hA` at the anchor data `(cp, emb, κ)`, the base-zero text at the base point
`MsHeegnerStages.anchorBasePoint hA` (the descended trace to `E(K)` of the conductor-one point over
`Gal(H₁/K)`, `MsHeegnerStages.anchorBasePoint_spec`). Definition (`Prop`). -/
def BaseZeroTextAnchorS8 (D : RCData ℓ) (F : Family)
    (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
    (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
    (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K) : Prop :=
  ∃ (Dh : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ))
    (hA : ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ Dh),
    BaseZeroTextAtS8 D F (ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint hA)

/-- **The base-zero model of a phase-2 slot at the address `0`**: at a chain view, the base-zero
text at the datum at a conductor-one anchor base point of the anchor data `an` (its coordinate is the
datum's `u_{prim,0}`); at the no-chain view, the view's model. Definition. -/
def BaseZeroModelAtS8 (an : AncS8 C) :
    AddrSlotV2 C D F 0 U hU → Prop
  | .chain _ => BaseZeroTextAnchorS8 D F an.1 an.2.1 an.2.2
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- **The condition at a phase-2 slot** (as `SlotView.SlotPkV`): none (a phase-2 slot carries no
address package; the condition of the tree read the package at a chain slot). Definition (`Prop`). -/
def SlotPkS8 {x : Addr F.b} (_a : AddrSlotV2 C D F x U hU) : Prop :=
  True

/-- **The condition at a phase-2 core slot** (as `SlotView.CoreSlotPkV`): none, as `SlotPkS8`.
Definition (`Prop`). -/
def CoreSlotPkS8 {x : Addr F.b} (_A : CoreSlotV2 C D F x Ψ U hU) : Prop :=
  True

/-- Retargeting and packaging a core slot keep the condition (as `SlotView.slotPk_toSlot_retargetV`).
PROVED. -/
theorem slotPk_toSlot_retargetS8 {x : Addr F.b} (D' : RCData ℓ)
    (s : CoreSlotV2 C D F x Ψ U hU) (_hs : CoreSlotPkS8 s) (hp ht) :
    SlotPkS8 ((CoreSlotV2.retargetS8 D' s).toSlot hp ht) :=
  trivial

end Slot

section Leaves

variable {W : WData ℓ}

/-- **The base-zero leaf over the S8 package** (tex 4330–4376): under the rank hypotheses, at every
final family, the base-zero model of the slot at the address `0` (the text at a chain view, the view's
model at the no-chain view). Definition. -/
def BaseZeroLeafS8 (pkg : PackageS8 W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      BaseZeroModelAtS8 pkg.anc ((pkg.fam Co Ce F hF).addr 0)

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (as `SlotView.BaseZeroLeafV.toText`).
PROVED. -/
theorem BaseZeroLeafS8.toText {pkg : PackageS8 W} (h : BaseZeroLeafS8 pkg) :
    BaseZeroLeafInputsText W.toRCData := fun hSel hk Co Ce F hF => by
  have hM := h hSel hk Co Ce F hF
  revert hM
  cases (pkg.fam Co Ce F hF).addr 0 with
  | chain V =>
    rintro ⟨_, hA, hH, ⟨T⟩⟩
    exact ⟨⟨inferInstance, pkg.C.K, ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint hA, hH, T⟩⟩
  | noChain V =>
    rintro ⟨M⟩
    obtain ⟨T⟩ := M.nonempty_text hSel
    exact ⟨⟨‹_›, pkg.C.K, M.P, M.heegner, T⟩⟩

section Slot9

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- **Base zero at a phase-2 slot of the address `0`** (as `SlotView.SlotBaseZero9AtV`): at a chain
view, the base-zero text at the datum; at the no-chain view, the view's model. Definition (`Prop`). -/
def SlotBaseZero9AtS8 (_hcomp : CompanionFactSeven W.toRCData)
    (an : AncS8 C) :
    AddrSlotV2 C W.toRCData F 0 U hU → Prop
  | .chain _ => BaseZeroTextAnchorS8 W.toRCData F an.1 an.2.1 an.2.2
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- The base-zero model at every phase-2 slot of the address `0`. PROVED. -/
theorem SlotBaseZero9AtS8.model {hcomp : CompanionFactSeven W.toRCData}
    {an : AncS8 C} :
    ∀ {a : AddrSlotV2 C W.toRCData F 0 U hU}, SlotBaseZero9AtS8 hcomp an a →
      InputsOver W.toRCData.kfin Ψ → BaseZeroModelAtS8 an a
  | .chain _, h, _ => h
  | .noChain _, h, _ => h

/-- **Base zero at a phase-2 slot of the address `0`, narrowed** (as `SlotView.SlotBaseZero9AtMxV`).
Definition (`Prop`). -/
def SlotBaseZero9AtMxS8 (_hcomp : CompanionFactSeven W.toRCData)
    (_hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (_hadm : Adm ℓ)
    (an : AncS8 C) :
    AddrSlotV2 C W.toRCData F 0 U hU → Prop
  | .chain _ => BaseZeroTextAnchorS8 W.toRCData F an.1 an.2.1 an.2.2
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- The narrowed slot leaf gives the restored slot leaf. PROVED. -/
theorem SlotBaseZero9AtMxS8.toE9 {hcomp : CompanionFactSeven W.toRCData}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    {an : AncS8 C} :
    ∀ {a : AddrSlotV2 C W.toRCData F 0 U hU}, SlotBaseZero9AtMxS8 hcomp hls hadm an a →
      SlotBaseZero9AtS8 hcomp an a
  | .chain _, h => h
  | .noChain _, h => h

/-- **Base zero at a phase-2 slot of the address `0`, with the witnesses fixed** (as
`SlotView.SlotBaseZero9AtMxPV`): at a chain view, the base-zero text at the datum; at the no-chain
view, the view's model. Definition (`Prop`). -/
def SlotBaseZero9AtMxPS8 (_hcomp : CompanionFactSeven W.toRCData) (_hls : Ms7E1.LevelSupport3)
    (_hadm : Adm ℓ) (_hDT : DivTowersAll ℓ) (an : AncS8 C) :
    AddrSlotV2 C W.toRCData F 0 U hU → Prop
  | .chain _ => BaseZeroTextAnchorS8 W.toRCData F an.1 an.2.1 an.2.2
  | .noChain V => Nonempty (BaseZeroViewModel C V)

/-- The slot leaf with the witnesses fixed gives the narrowed slot leaf. PROVED. -/
theorem SlotBaseZero9AtMxPS8.toMx {hcomp : CompanionFactSeven W.toRCData}
    {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : DivTowersAll ℓ}
    {an : AncS8 C} :
    ∀ {a : AddrSlotV2 C W.toRCData F 0 U hU}, SlotPkS8 a →
      SlotBaseZero9AtMxPS8 hcomp hls hadm hDT an a → SlotBaseZero9AtMxS8 hcomp hls hadm an a
  | .chain _, _, h => h
  | .noChain _, _, h => h

end Slot9

/-- **Base zero at the slot of the address `0` of a phase-2 family package** (as
`SlotView.SlotBaseZero9V`). Definition (`Prop`). -/
def SlotBaseZero9S8 {C : TateCoef (Ecurve ℓ)} {F : Family} (hcomp : CompanionFactSeven W.toRCData)
    (fam : FamilyPackageV2 C W.toRCData F) (an : AncS8 C) : Prop :=
  SlotBaseZero9AtS8 hcomp an (fam.addr 0)

/-- **The restored base-zero leaf over the S8 package** (as `SlotView.BaseZeroLeafE9V`).
Definition (`Prop`). -/
def BaseZeroLeafE9S8 (pkg : PackageS8 W) (hcomp : CompanionFactSeven W.toRCData) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9S8 hcomp (pkg.fam Co Ce F hF) pkg.anc

/-- **The restored leaf gives the leaf `BaseZeroLeafS8`**, given the moving character over the
companion at every final family. PROVED. -/
theorem BaseZeroLeafE9S8.toE {pkg : PackageS8 W} {hcomp : CompanionFactSeven W.toRCData}
    (h : BaseZeroLeafE9S8 pkg hcomp)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ) :
    BaseZeroLeafS8 pkg :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtS8.model (h hSel hk Co Ce F hF) (hM Co Ce F hF)

/-- The same at a final package (as `SlotView.BaseZeroLeafE9V.toE_w6hNBV`). PROVED. -/
theorem BaseZeroLeafE9S8.toE_w6hNBS8 {pkg : PackageS8 W} {hcomp' : CompanionFactSeven W.toRCData}
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ)
    (h : BaseZeroLeafE9S8 pkg hcomp') : BaseZeroLeafS8 pkg :=
  h.toE hM

/-- **The narrowed base-zero leaf over the S8 package** (as `SlotView.BaseZeroLeafE9MxV`).
Definition (`Prop`). -/
def BaseZeroLeafE9MxS8 (pkg : PackageS8 W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3) (hadm : Adm ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxS8 hcomp hls hadm pkg.anc ((pkg.fam Co Ce F hF).addr 0)

/-- The narrowed leaf gives the restored leaf. PROVED. -/
theorem BaseZeroLeafE9MxS8.toE9 {pkg : PackageS8 W} {hcomp : CompanionFactSeven W.toRCData}
    {hls : ZInQ.Contrib.OneProof.Ms7E1.LevelSupport3} {hadm : Adm ℓ}
    (h : BaseZeroLeafE9MxS8 pkg hcomp hls hadm) : BaseZeroLeafE9S8 pkg hcomp :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxS8.toE9 (h hSel hk Co Ce F hF)

/-- **The condition at the address-`0` slots of the S8 package** (none, see `SlotPkS8`).
Definition (`Prop`). -/
def PackageSlotPkS8 (pkg : PackageS8 W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    SlotPkS8 ((pkg.fam Co Ce F hF).addr 0)

/-- The condition holds at every S8 package. PROVED. -/
theorem packageSlotPkS8_holds (pkg : PackageS8 W) : PackageSlotPkS8 pkg :=
  fun _ _ _ _ => trivial

/-- **The base-zero leaf over the S8 package, with the witnesses fixed** (as
`SlotView.BaseZeroLeafE9MxPV`; the `rep` leaf). Definition (`Prop`). -/
def BaseZeroLeafE9MxPS8 (pkg : PackageS8 W) (hcomp : CompanionFactSeven W.toRCData)
    (hls : Ms7E1.LevelSupport3) (hadm : Adm ℓ) (hDT : DivTowersAll ℓ) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9AtMxPS8 hcomp hls hadm hDT pkg.anc ((pkg.fam Co Ce F hF).addr 0)

/-- **New ⇒ old over the S8 package**: given the condition at the address-`0` slots, the leaf with
the witnesses fixed gives `BaseZeroLeafE9MxS8`. PROVED. -/
theorem BaseZeroLeafE9MxPS8.toMx {pkg : PackageS8 W} {hcomp : CompanionFactSeven W.toRCData}
    {hls : Ms7E1.LevelSupport3} {hadm : Adm ℓ} {hDT : DivTowersAll ℓ} (hP : PackageSlotPkS8 pkg)
    (h : BaseZeroLeafE9MxPS8 pkg hcomp hls hadm hDT) : BaseZeroLeafE9MxS8 pkg hcomp hls hadm :=
  fun hSel hk Co Ce F hF => SlotBaseZero9AtMxPS8.toMx (hP Co Ce F hF) (h hSel hk Co Ce F hF)

end Leaves

end ZInQ.Contrib.OneProof.Ms7Mx.S8
