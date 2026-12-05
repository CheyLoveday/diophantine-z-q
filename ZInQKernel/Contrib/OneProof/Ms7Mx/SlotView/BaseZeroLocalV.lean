import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7E9.BaseZero.Local

/-!
# Base zero at a chain slot with the view, from the address package alone

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), the retained
boundary (4.5) (tex 3895–3968), the fixed orientations at `N` (tex 2914–2936) and the one fixed
nonprincipal ultrafilter (tex 4401–4406); no chain when `U_x = ∅` (tex 4150).

The re-editions of `Ms7E9.BaseZero.Local` are typed over an address package `A` at the address `0`
and produce the slot model on the inner-limit datum of the chain slot of `A`. At a slot with the
view the chain branch is the chain branch of the tree, so the producer applies there unchanged.
At a no-chain address there is no address package: the view's stage matrices are those of its
class start, and the base-zero model at the view (`BaseZeroViewModel`) stays an input.

* **`toSlotModelV`** (PROVED): the base-zero model of the chain slot with the view
  from the inputs `Ms7E9.BaseZeroInputs4L` over its address package;
* `baseZeroModelAt_chain_iffV` (PROVED): at a chain slot with the view, the model is the slot model
  of the tree.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer (AddressPackage)
open ZInQ.Contrib.OneProof.GenuineSelmerW (CompanionFactSeven)
open ZInQ.Contrib.OneProof.Ms2Heegner (InputsOver)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (AddrSlot)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (BaseZeroSlotModel)
open ZInQ.Contrib.OneProof.Ms7E9 (BaseZeroInputs4L)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {C : TateCoef (Ecurve ℓ)} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **At a chain slot with the view, the base-zero model is the slot model of the tree** on the
inner-limit datum of the address package. PROVED (`Iff.rfl`). -/
theorem baseZeroModelAt_chain_iffV (A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI)
    (hne : (unusedAt F 0).Nonempty) :
    BaseZeroModelAt (AddrSlotV.chain A hne : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI) ↔
      Nonempty (BaseZeroSlotModel C (AddrSlot.chain A hne).toLimitSTE) :=
  Iff.rfl

/-- **The base-zero model of the chain slot with the view from the inputs over its address
package** (tex 4330–4376): `Ms7E9.BaseZeroInputs4L.toSlotModel` on the chain branch, which is
the chain branch of the tree. PROVED. -/
theorem toSlotModelV {A : AddressPackage C W.toRCData F 0 Ψ U hU h28 hI} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOver W.toRCData.kfin Ψ} (M : BaseZeroInputs4L A hcomp hM)
    (hne : (unusedAt F 0).Nonempty) :
    BaseZeroModelAt (AddrSlotV.chain A hne : AddrSlotV C W.toRCData F 0 Ψ U hU h28 hI) :=
  ⟨M.toSlotModel hne⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
