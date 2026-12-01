import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PackageCompanion
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Companion
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.QuadConj

/-!
# Theorem 5.3 from the post leaves over the companion package

Manuscript `diophantine_zq.tex`, the branch split (tex 2584–2593) and the post leaves of
Theorem 5.3 (tex 2595–2603, 3987–4141, 4142–4194, 4330–4376, 4976–5197, 5208–5645).

`PostLeavesGW W` carries a free pinned package `pkg` and free companion facts `facts`. Here the
package is `genuineSelmerPackageK_of_companion` and the facts are the conjuncts of the companion
fact:

* **`PostLeavesGC W hℓ`** (definition, data): the companion leaf and the address leaf (as in
  `PostLeavesGW`); the inputs of `genuineSelmerPackageK_of_companion` (`hcomp`, `hS2N`, `serre`,
  `cmj`, `frobTrace`, `milne`, `iwasawa`, `S`, `full`, `addr`; `0 < ℓ` is the parameter `hℓ`); the
  shared constant `cE`; and the clearing, base-zero, primitive-regularity and calibration leaves
  over that package, the calibration leaf with `facts := companionFacts_of_companionFact hcomp`;
* `PostLeavesGC.pkg` (definition): the package (its field, ultrafilter, character and pin are
  the derived ones, `genuineSelmerPackageK_of_companion_C_K` etc.);
* **`PostLeavesGC.toPostLeavesGW`** (definition): the leaves give `PostLeavesGW`, with
  `facts := companionFacts_of_companionFact hcomp`;
* `rcLeavesBrGW_of_leavesGC` (definition): the branch-form leaves, `0 < ℓ` taken from `Adm ℓ`;
* **`restrictedConverseGenuine_of_leavesGC`** (PROVED): Theorem 5.3 from `Prints` and the leaves
  with `Post ℓ W := ∀ hℓ : 0 < ℓ, Nonempty (PostLeavesGC W hℓ)`, through
  `restrictedConverseGenuine_of_leavesGW`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

/-- **The post leaves over the companion package** (see the module docstring). The package is
`genuineSelmerPackageK_of_companion` of the fields `hcomp … addr`, and the companion facts of the
calibration leaf are those of `hcomp`. Kind: definition (data). -/
structure PostLeavesGC {ℓ : ℕ} (W : WData ℓ) (hℓ : 0 < ℓ) : Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesGW.companion` (tex 2595–2603) -/
  companion : CompanionLeaf W
  /-- as `PostLeavesGW.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
  /-- the companion fact (tex 2595–2603) -/
  hcomp : CompanionFact W.toRCData
  /-- the primes of `2N` lie in `S` -/
  hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S
  /-- PRINT: Serre's Theorem 3 (side condition of the moving character) -/
  serre : SerreThm3
  /-- PRINT: integrality of CM `j`-invariants (side condition of the moving character) -/
  cmj : CMjInteger
  /-- Frobenius traces of `E_ℓ` (side condition of the moving character) -/
  frobTrace : FrobeniusTrace (Ecurve ℓ)
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 -/
  iwasawa : IwasawaGenerators
  /-- the support of the coefficient datum (tex 2747–2781) -/
  S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))
  /-- `E[2^∞]` is rational over the support (tex 2747–2781) -/
  [full : HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
  /-- the address packages over the derived coefficient datum, ultrafilter and character -/
  addr : CompanionAddressData W hcomp hS2N serre cmj hℓ frobTrace milne iwasawa S
  /-- the constant `c_E` of the Tate image, shared by the clearing and calibration leaves -/
  cE : ℕ
  /-- the clearing leaf over the package (tex 5208–5645) -/
  clearing : ClearingLeafGW
    (genuineSelmerPackageK_of_companion hcomp hS2N serre cmj hℓ frobTrace milne iwasawa S addr) cE
  /-- the base-zero leaf over the package (tex 4330–4376) -/
  base_zero : BaseZeroLeafGW
    (genuineSelmerPackageK_of_companion hcomp hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
  /-- the primitive-regularity leaf over the package (Proposition 9.6, tex 4915–4918) -/
  prim_regular : PrimRegularG
    (genuineSelmerPackageK_of_companion hcomp hS2N serre cmj hℓ frobTrace milne iwasawa S
      addr).toGenuineSelmerPackage
  /-- the calibration leaf over the package, with the companion facts of `hcomp`
  (tex 3987–4141) -/
  calibration : CalibrationLeafGW
    (genuineSelmerPackageK_of_companion hcomp hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
    (companionFacts_of_companionFact hcomp) cE

namespace PostLeavesGC

variable {ℓ : ℕ} {W : WData ℓ} {hℓ : 0 < ℓ}

/-- The package of the leaves. Kind: definition. -/
def pkg (h : PostLeavesGC W hℓ) : @GenuineSelmerPackageK ℓ h.elliptic W :=
  haveI := h.elliptic
  haveI := h.full
  genuineSelmerPackageK_of_companion h.hcomp h.hS2N h.serre h.cmj hℓ h.frobTrace h.milne
    h.iwasawa h.S h.addr

/-- **The leaves over the companion package give the leaves over a pinned package**
(tex 2595–5645). Kind: definition. -/
def toPostLeavesGW (h : PostLeavesGC W hℓ) : PostLeavesGW W :=
  haveI := h.elliptic
  haveI := h.full
  { companion := h.companion
    address := h.address
    pkg := h.pkg
    facts := companionFacts_of_companionFact h.hcomp
    cE := h.cE
    clearing := h.clearing
    base_zero := h.base_zero
    prim_regular := h.prim_regular
    calibration := h.calibration }

end PostLeavesGC

/-- **The branch-form leaves over the companion package give those over a pinned package**,
`0 < ℓ` from `Adm ℓ`. Kind: definition. -/
def rcLeavesBrGW_of_leavesGC
    (L : RCLeavesBr (fun ℓ W => ∀ hℓ : 0 < ℓ, Nonempty (PostLeavesGC W hℓ))) :
    RCLeavesBr (fun _ W => Nonempty (PostLeavesGW W)) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU =>
    let ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1
    ⟨p.toPostLeavesGW⟩

/-- **Theorem 5.3 from `Prints` and the leaves with the post leaves over the companion package,
asked in Branch 2 only** (PROVED): `restrictedConverseGenuine_of_leavesGW` with the package
`genuineSelmerPackageK_of_companion` and the companion facts of the companion fact. Remaining
inputs, per final datum `W` (fields of `PostLeavesGC`): `companion`, `address`, `hcomp`, `hS2N`,
`serre`, `cmj`, `frobTrace`, `milne`, `iwasawa`, `S`, `full`, `addr`, `cE`, `clearing`,
`base_zero`, `prim_regular`, `calibration`. -/
theorem restrictedConverseGenuine_of_leavesGC (P : Prints)
    (L : RCLeavesBr (fun ℓ W => ∀ hℓ : 0 < ℓ, Nonempty (PostLeavesGC W hℓ))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGW P (rcLeavesBrGW_of_leavesGC L)

end ZInQ.Contrib.OneProof.GenuineSelmerW
