import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Clearing
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.BaseZero
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Calibration
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Leaves

/-!
# The post leaves over one pinned genuine Selmer package, and Theorem 5.3 from them

Manuscript `diophantine_zq.tex`, the branch split (tex 2584–2593) and the post leaves of
Theorem 5.3 (tex 2595–2603, 3987–4141, 4142–4194, 4330–4376, 4976–5197, 5208–5645).

`PostLeavesG W` states every post leaf over one `GenuineSelmerPackage W`, but its clearing leaf
keeps free Frobenius blocks, its base-zero leaf uses the faithful core with free models, its
calibration leaf has its own moving prime and `c_E`, and the package's field is free.
`PostLeavesGW W` carries one pinned package `pkg : GenuineSelmerPackageK W`
(`pkg.C.K ≃ₐ[ℚ] ℚ(√k)`), the companion facts `facts` and one constant `cE`, and states:

* `clearing : ClearingLeafGW pkg cE`: `ActualAtG` over `pkg.C`, the family's `Ψ` and `U`, so the
  Frobenius congruence is PROVED (`FrobDatum.hΦ`); the field clause from the pin;
* `base_zero : BaseZeroLeafGW pkg`: `BaseZeroCoreChain` built by `coreChainOfGenuineSR` from the
  package's witness at `x = 0` (Lemma 8.11 PROVED, `κ = ι ∘ ratKummer`);
* `prim_regular : PrimRegularG pkg`: as in `PostLeavesG`;
* `calibration : CalibrationLeafGW pkg facts cE`: the moving prime is `Ψ.r i`, the moving
  exponent `v₂(Ψ.r i − 1)`, `amov`, `chimov` the trace and sign at `Ψ.r i`, `c_E` shared with
  clearing, and the moving places tied to the package's moving support through the pin;
* `companion`, `address`: as in `PostLeavesSR`.

PROVED:

* **`PostLeavesGW.toPostLeavesSR`**: the pinned leaves imply `PostLeavesSR`;
* `PostLeavesGW.toPostLeaves`: hence `PostLeaves`;
* `rcLeavesBrSR_of_leavesGW` (definition);
* **`restrictedConverseGenuine_of_leavesGW`**: Theorem 5.3 from `Prints` and the leaves with
  `Post := Nonempty (PostLeavesGW ·)`, through the existing assembly
  `restrictedConverseGenuine_of_leavesBr`, unchanged.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.CalibrationLeaf (CompanionFacts)
open ZInQ.Contrib.OneProof.GenuineSelmer

/-- **The post leaves over one pinned genuine Selmer package** (see the module docstring).
Kind: definition (data). -/
structure PostLeavesGW {ℓ : ℕ} (W : WData ℓ) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesSR.companion` (tex 2595–2603) -/
  companion : CompanionLeaf W
  /-- as `PostLeavesSR.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- the genuine Selmer package with its field pinned to `ℚ(√k)` (tex 2720, 4142–4194,
  4385–4451) -/
  pkg : GenuineSelmerPackageK W
  /-- the companion facts of `k` (tex 2595–2603) -/
  facts : CompanionFacts W.toRCData
  /-- the constant `c_E` of the Tate image, shared by the clearing and calibration leaves -/
  cE : ℕ
  /-- the clearing leaf over the package, Frobenius congruence proved (tex 5208–5645) -/
  clearing : ClearingLeafGW pkg cE
  /-- the base-zero leaf on the package's address-0 limit chain (tex 4330–4376) -/
  base_zero : BaseZeroLeafGW pkg
  /-- the primitive-regularity leaf over the package (Proposition 9.6, tex 4915–4918) -/
  prim_regular : PrimRegularG pkg.toGenuineSelmerPackage
  /-- the calibration leaf over the package (tex 3987–4141) -/
  calibration : CalibrationLeafGW pkg facts cE

/-- **The pinned package leaves imply the current leaves** (tex 2595–5645). Kind: PROVED. -/
theorem PostLeavesGW.toPostLeavesSR {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesGW W) :
    PostLeavesSR W :=
  haveI := h.elliptic
  { companion := h.companion
    address := h.address
    calibration := h.calibration.toH
    common_coordinate_sr := h.pkg.toGenuineSelmerPackage.toGenuineSR
    prim_regular := h.prim_regular.toHPK
    clearing_model := h.clearing.toG3Q2 h.facts.neg
    base_zero := h.base_zero.toText }

/-- **The pinned package leaves imply `PostLeaves`** (tex 2595–5645). Kind: PROVED. -/
theorem PostLeavesGW.toPostLeaves {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesGW W) : PostLeaves W :=
  h.toPostLeavesSR.toPostLeaves

/-- **The clearing leaf of the pinned leaves in its actual form** (tex 5208–5252): the Frobenius
congruence is not an input. Kind: PROVED. -/
theorem PostLeavesGW.clearingActual {ℓ : ℕ} {W : WData ℓ} (h : PostLeavesGW W) :
    ZInQ.Contrib.OneProof.ClearingLeaf.ClearingInputsG3Q2Actual W.toRCData :=
  haveI := h.elliptic
  h.clearing.toActual h.facts.neg

/-- **The branch-form leaves with the pinned package leaves give those with `PostLeavesSR`**.
Kind: definition. -/
def rcLeavesBrSR_of_leavesGW (L : RCLeavesBr (fun _ W => Nonempty (PostLeavesGW W))) :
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

/-- **Theorem 5.3 from `Prints` and the leaves with the post leaves over one pinned genuine
Selmer package, asked in Branch 2 only** (PROVED): the existing assembly
`restrictedConverseGenuine_of_leavesBr` with `Post := Nonempty (PostLeavesGW ·)`. -/
theorem restrictedConverseGenuine_of_leavesGW (P : Prints)
    (L : RCLeavesBr (fun _ W => Nonempty (PostLeavesGW W))) : RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesBr P L (fun _ _ ⟨h⟩ => h.toPostLeaves)

end ZInQ.Contrib.OneProof.GenuineSelmerW
