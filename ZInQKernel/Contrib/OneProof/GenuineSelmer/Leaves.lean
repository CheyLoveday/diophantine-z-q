import ZInQKernel.Contrib.OneProof.GenuineSelmer.Clearing
import ZInQKernel.Contrib.OneProof.GenuineSelmer.BaseZero
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Calibration
import ZInQKernel.Contrib.OneProof.GenuineSelmer.PrimRegular

/-!
# The post leaves over one genuine Selmer package, and Theorem 5.3 from them

Manuscript `diophantine_zq.tex`, the branch split (tex 2584–2593) and the post leaves of
Theorem 5.3 (tex 2595–2603, 3987–4141, 4142–4194, 4330–4376, 4976–5197, 5208–5645).

`PostLeavesSR W` asks the common-coordinate leaf as a proposition and every other post leaf
independently, so each leaf can choose its own field, ultrafilter, moving character and
coordinates. `PostLeavesG W` carries one `GenuineSelmerPackage W` and states every post leaf over
that one value:

* `pkg`: the package (data); the common-coordinate leaf is its `toGenuineSR` (PROVED);
* `clearing : ClearingLeafG pkg`: field `C.K`, new places and signs from the moving character,
  genuine `v_q` and `η`;
* `base_zero : BaseZeroLeafG pkg`: field `C.K`, the family's ultrafilter, `u_prim` the package's
  coordinate at `x = 0`;
* `prim_regular : PrimRegularG pkg`: the package's primitive coordinates lie in `Λ[1/2]`;
* `calibration : CalibrationLeafG pkg`: no free period, ratio `|a| γ / κ`, `u_prim` from the
  package;
* `companion`, `address`: as in `PostLeavesSR` (not Selmer-side data).

PROVED:

* **`PostLeavesG.toPostLeavesSR`**: the package leaves imply the current leaves `PostLeavesSR`;
* `PostLeavesG.toPostLeaves`: hence `PostLeaves`;
* **`restrictedConverseGenuine_of_leavesG`**: Theorem 5.3 from `Prints` and the leaves with
  `Post := Nonempty (PostLeavesG ·)`, through the existing assembly
  `restrictedConverseGenuine_of_leavesBr`, unchanged;
* `rcLeavesBrSR_of_leavesG`: the branch-form leaves with `PostLeavesG` give those with
  `PostLeavesSR`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

/-- **The post leaves over one genuine Selmer package** (see the module docstring).
Kind: definition (data). -/
structure PostLeavesG {ℓ : ℕ} (W : WData ℓ) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesSR.companion` (tex 2595–2603) -/
  companion : CompanionLeaf W
  /-- as `PostLeavesSR.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- the genuine Selmer package: the shared staged objects (tex 4142–4194, 4385–4451) -/
  pkg : GenuineSelmerPackage W
  /-- the clearing leaf over the package (tex 5208–5645) -/
  clearing : ClearingLeafG pkg
  /-- the base-zero leaf over the package (tex 4330–4376) -/
  base_zero : BaseZeroLeafG pkg
  /-- the primitive-regularity leaf over the package (Proposition 9.6, tex 4915–4918) -/
  prim_regular : PrimRegularG pkg
  /-- the calibration leaf over the package (tex 3987–4141) -/
  calibration : CalibrationLeafG pkg

/-- **The package leaves imply the current leaves** (tex 2595–5645). Kind: PROVED. -/
theorem PostLeavesG.toPostLeavesSR {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesG W) :
    PostLeavesSR W :=
  haveI := h.elliptic
  { companion := h.companion
    address := h.address
    calibration := h.calibration.toH
    common_coordinate_sr := h.pkg.toGenuineSR
    prim_regular := h.prim_regular.toHPK
    clearing_model := h.clearing.toG3Q2
    base_zero := h.base_zero.toText }

/-- **The package leaves imply `PostLeaves`** (tex 2595–5645). Kind: PROVED. -/
theorem PostLeavesG.toPostLeaves {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesG W) : PostLeaves W :=
  h.toPostLeavesSR.toPostLeaves

/-- **The branch-form leaves with the package leaves give those with `PostLeavesSR`**.
Kind: definition. -/
def rcLeavesBrSR_of_leavesG (L : RCLeavesBr (fun _ W => Nonempty (PostLeavesG W))) :
    RCLeavesBr (fun _ W => PostLeavesSR W) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU =>
    let ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU
    p.toPostLeavesSR

/-- **Theorem 5.3 from `Prints` and the leaves with the post leaves over one genuine Selmer
package, asked in Branch 2 only** (PROVED): the existing assembly
`restrictedConverseGenuine_of_leavesBr` with `Post := Nonempty (PostLeavesG ·)`. -/
theorem restrictedConverseGenuine_of_leavesG (P : Prints)
    (L : RCLeavesBr (fun _ W => Nonempty (PostLeavesG W))) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBr P L (fun _ _ ⟨h⟩ => h.toPostLeaves)

end ZInQ.Contrib.OneProof.GenuineSelmer
