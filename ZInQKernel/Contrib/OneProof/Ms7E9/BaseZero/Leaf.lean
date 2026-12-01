import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Local

/-!
# The restored base-zero slot leaf (lane E9)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5)
(tex 3895–3968), the fixed orientations (tex 2914–2936), the ultrafilter (tex 4401–4406) and
tex 4150 (no chain when `U_x = ∅`).

Lane MS6 asks base zero at the slot of the address `0` at the level of the model
`BaseZeroSlotModel` (the point, its Heegner data, the central comparison, `ι`, the stages and
`hkappa` are inputs), because the derivation of lane MS4 was typed over a global package. With
the re-editions over the address package (`Local.lean`), the chain slot asks again only the
inputs of lane MS4, `BaseZeroInputs4L`; the no-chain slot is unchanged.

* `SlotBaseZero9At`, `SlotBaseZero9`, **`BaseZeroLeafE9`** (definitions, `Prop`);
* `SlotBaseZero9At.model` (PROVED): the slot model at every slot;
* **`BaseZeroLeafE9.toE`** (PROVED): the leaf of lane MS6, given the moving character over the
  companion at every final family;
* `inputs4L_ofMS4`, `slotModel_ofGS` (definitions), **`baseZeroLeafE9_of_MS4`** (PROVED): the
  inputs of lane MS4 over a pinned package give the restored leaf over its slot package;
* **`w6hPkgE_inputsOver`** (PROVED), **`BaseZeroLeafE9.toE_w6h`** (PROVED): for the final
  package of lane MS6, the moving character is over the companion, so the restored leaf gives the
  leaf `rep` of `PostLeavesMS6`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E9

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver InputsOverCompanion GrossHeegnerOrbitOrientation)
open ZInQ.Contrib.OneProof.Ms3Interface (E2AnchorPin)
open ZInQ.Contrib.OneProof.Ms2Final (w6hFamΨ_inputsOver)
open ZInQ.Contrib.OneProof.Ms4Final (BaseZeroInputs4)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot FamilyPackageE GenuineSelmerPackageE)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel BaseZeroLeafE pkgToE w6hPkgE
  W6hAddrDataE)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Slot

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8}
  {hI : IwasawaGenerators}

/-- **Base zero at a slot of the address `0`** (tex 4330–4376, 4150): at a chain slot, the inputs
of lane MS4 over its address package (whenever the moving character is over the companion); at a
no-chain slot, the slot model of lane MS6 (unchanged). Kind: definition (`Prop`). -/
def SlotBaseZero9At (hcomp : CompanionFactSeven W.toRCData) :
    AddrSlot C W.toRCData F 0 Ψ U hU h28 hI → Prop
  | .chain A _ => ∀ hM : InputsOver W.toRCData.kfin Ψ, Nonempty (BaseZeroInputs4L A hcomp hM)
  | .noChain N => Nonempty (BaseZeroSlotModel C N.L)

/-- **The slot model at every slot** (PROVED): at a chain slot by
`BaseZeroInputs4L.toSlotModel`, at a no-chain slot as given. -/
theorem SlotBaseZero9At.model {hcomp : CompanionFactSeven W.toRCData} :
    ∀ {a : AddrSlot C W.toRCData F 0 Ψ U hU h28 hI}, SlotBaseZero9At hcomp a →
      InputsOver W.toRCData.kfin Ψ → Nonempty (BaseZeroSlotModel C a.toLimitSTE)
  | .chain _ hne, h, hM => (h hM).map (·.toSlotModel hne)
  | .noChain _, h, _ => h

end Slot

/-- **Base zero at the slot of the address `0` of a family package with the slot**
(tex 4330–4376). Kind: definition (`Prop`). -/
def SlotBaseZero9 {C : TateCoef (Ecurve ℓ)} {F : Family} {h28 : MilneADT_I_2_8}
    {hI : IwasawaGenerators} (hcomp : CompanionFactSeven W.toRCData)
    (fam : FamilyPackageE C W.toRCData F h28 hI) : Prop :=
  SlotBaseZero9At hcomp (fam.addr 0)

/-- **The restored base-zero leaf over the package with the slot** (tex 4330–4376): under the
rank hypotheses, at every final family, base zero at the slot of the address `0`. Kind:
definition (`Prop`). -/
def BaseZeroLeafE9 (pkg : GenuineSelmerPackageE W) (hcomp : CompanionFactSeven W.toRCData) :
    Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      SlotBaseZero9 hcomp (pkg.fam Co Ce F hF)

/-- **The restored leaf gives the leaf of lane MS6** (PROVED), given the moving character over
the companion at every final family. -/
theorem BaseZeroLeafE9.toE {pkg : GenuineSelmerPackageE W} {hcomp : CompanionFactSeven W.toRCData}
    (h : BaseZeroLeafE9 pkg hcomp)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ) :
    BaseZeroLeafE pkg :=
  fun hSel hk Co Ce F hF => SlotBaseZero9At.model (h hSel hk Co Ce F hF) (hM Co Ce F hF)

section Embed

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}

/-- **The stage data of the fixed orientation over the address package `A = pkg.at_ hF 0` have
the Kummer coordinates of those of lane MS4** (PROVED: every construction agrees by definition;
the fibre inputs, defined by cases on the stage, agree stage by stage). -/
theorem majStagesL_jay_ofMS4 {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K} (pin : E2AnchorPin pkg hF cp emb κ)
    (hM : InputsOverCompanion pkg hF) (hM' : InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ)
    (gross : GrossHeegnerOrbitOrientation pkg.C.K (Ecurve ℓ) cp emb κ) :
    (majStagesL (A := pkg.toGenuineSelmerPackage.at_ hF 0) hcomp hM'
        ⟨pin.d_eq, pin.cp_eq, pin.emb_eq, pin.κ_eq⟩ gross).jay =
      (Ms4Final.majStages hcomp hM pin gross).jay := by
  funext s a
  cases s with
  | zero => rfl
  | succ t => rfl

/-- **The inputs of lane MS4 over a pinned package give the inputs over its address package at
`0`** (every field copied; the pin repackaged; `hjay` through `majStagesL_jay_ofMS4`).
Definition. -/
def inputs4L_ofMS4 {hM : InputsOverCompanion pkg hF} (M : BaseZeroInputs4 pkg hF hcomp hM)
    (hM' : InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ) :
    BaseZeroInputs4L (pkg.toGenuineSelmerPackage.at_ hF 0) hcomp hM' where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  stagePin := ⟨M.stagePin.d_eq, M.stagePin.cp_eq, M.stagePin.emb_eq, M.stagePin.κ_eq⟩
  gross := M.gross
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  kp := M.kp
  sm := M.sm
  si := M.si
  dim0 := M.dim0
  dim1 := M.dim1
  dim2 := M.dim2
  dim3 := M.dim3
  hjay := by
    rw [majStagesL_jay_ofMS4 M.stagePin hM hM' M.gross]
    exact M.hjay

/-- **The model over a pinned package as a slot model on the package's inner-limit datum**
(fields copied). Definition. -/
def slotModel_ofGS (M : BaseZeroModelGS pkg hF) :
    BaseZeroSlotModel pkg.C (pkg.toGenuineSelmerPackage.at_ hF 0).Q.toSTUS.toLimitSTE where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  stages := M.stages
  hkappa := M.hkappa

end Embed

/-- **The inputs of lane MS4 give the restored leaf over the slot package** (PROVED): at a chain
slot the inputs are copied (`inputs4L_ofMS4`); at a no-chain slot the model `toO.toModel` of
lane MS4 is read on the package's inner-limit datum. So the restored leaf asks no more than the
leaf `rep` of lane MS4 wherever a pinned package exists. -/
theorem baseZeroLeafE9_of_MS4 {pkg : GenuineSelmerPackageK W}
    {hcomp : CompanionFactSeven W.toRCData}
    (hMs : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion pkg hF)
    (rep : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputs4 pkg hF hcomp (hMs Co Ce F hF))) :
    BaseZeroLeafE9 (pkgToE pkg.toGenuineSelmerPackage) hcomp := by
  intro hSel hk Co Ce F hF
  show SlotBaseZero9At hcomp
    (Ms6Final.EmptyChain.AddrSlot.ofPackage (pkg.toGenuineSelmerPackage.at_ hF 0))
  unfold Ms6Final.EmptyChain.AddrSlot.ofPackage
  split
  · intro hM'
    exact (rep hSel hk Co Ce F hF).map (inputs4L_ofMS4 · hM')
  · exact (rep hSel hk Co Ce F hF).map fun M => slotModel_ofGS M.toO.toModel

section W6h

open ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring.KernelFields

variable {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]

/-- **The moving character of the final package of lane MS6 is over the companion** at every
final family (PROVED: its family character is `w6hFamΨ`, `w6hFamΨ_inputsOver`). -/
theorem w6hPkgE_inputsOver (addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOver W.toRCData.kfin ((w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam Co Ce F hF).Ψ :=
  fun _ _ _ hF => w6hFamΨ_inputsOver hcomp hS2N hF.1 hS hcm hℓ hT

/-- **The restored leaf gives the leaf `rep` of `PostLeavesMS6`** for the final package of lane
MS6 (PROVED). -/
theorem BaseZeroLeafE9.toE_w6h {addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S}
    {hcomp' : CompanionFactSeven W.toRCData}
    (h : BaseZeroLeafE9 (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp') :
    BaseZeroLeafE (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  h.toE (w6hPkgE_inputsOver addr)

end W6h

end ZInQ.Contrib.OneProof.Ms7E9
