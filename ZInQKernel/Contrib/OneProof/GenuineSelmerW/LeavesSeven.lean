import ZInQKernel.Contrib.OneProof.GenuineSelmerW.LeavesCompanion
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PackageSeven

/-!
# Theorem 5.3 with the companion input derived from the companion leaf

Manuscript `diophantine_zq.tex`, the branch split (tex 2584–2593) and the post leaves of
Theorem 5.3 (tex 2595–2603, 3987–4141, 4142–4194, 4330–4376, 4976–5197, 5208–5645).

`PostLeavesGC W hℓ` carries a free field `hcomp : CompanionFact W`, because the package was built
from the full companion fact. The package needs only the seven conjuncts
(`genuineSelmerPackageK_of_companionSeven`), and in Branch 2 (`¬ W.OddEmptyUnit`) the companion
leaf supplies them (`companionFactSeven_of_companionLeaf`). Here:

* **`PostLeavesGS W hℓ hodd hS2N`** (definition, data): the fields of `PostLeavesGC` without
  `hcomp` and with `hS2N` a parameter; the package is
  `genuineSelmerPackageK_of_companionSeven` at the seven conjuncts of the companion leaf, and
  the calibration leaf's companion facts are those conjuncts;
* `PostLeavesGS.hcomp` (PROVED): the seven conjuncts, from `companion` and `hodd`;
* `PostLeavesGS.pkg`, **`PostLeavesGS.toPostLeavesGW`** (definitions);
* `rcLeavesBrGW_of_leavesGS` (definition): the branch-form leaves, `0 < ℓ` from `Adm ℓ`, the
  branch hypothesis from the leaves, and `hS2N` from a hypothesis on the data;
* **`restrictedConverseGenuine_of_leavesGS`** (PROVED): Theorem 5.3 from `Prints`, the leaves
  with `Post ℓ W := ∀ hℓ hodd hS2N, Nonempty (PostLeavesGS W hℓ hodd hS2N)`, and `hS2N` for
  the data of the leaves.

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

/-- **The post leaves over the companion package, the companion input taken from the companion
leaf** (see the module docstring). Parameters: `0 < ℓ`, the branch hypothesis
`¬ W.OddEmptyUnit` and `hS2N`. Kind: definition (data). -/
structure PostLeavesGS {ℓ : ℕ} (W : WData ℓ) (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S) :
    Type 1 where
  /-- `E_ℓ` is elliptic (definition) -/
  [elliptic : (Ecurve ℓ).IsElliptic]
  /-- as `PostLeavesGW.companion` (tex 2595–2603) -/
  companion : CompanionLeaf W
  /-- as `PostLeavesGW.address` (tex 2588–2593, 10268–10270) -/
  address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W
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
  addr : CompanionAddressDataSeven W (companionFactSeven_of_companionLeaf companion hodd) hS2N
    serre cmj hℓ frobTrace milne iwasawa S
  /-- the constant `c_E` of the Tate image, shared by the clearing and calibration leaves -/
  cE : ℕ
  /-- the clearing leaf over the package (tex 5208–5645) -/
  clearing : ClearingLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr) cE
  /-- the base-zero leaf over the package (tex 4330–4376) -/
  base_zero : BaseZeroLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
  /-- the primitive-regularity leaf over the package (Proposition 9.6, tex 4915–4918) -/
  prim_regular : PrimRegularG
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr).toGenuineSelmerPackage
  /-- the calibration leaf over the package, with the companion facts of the companion leaf
  (tex 3987–4141) -/
  calibration : CalibrationLeafGW
    (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
      hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
    (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd)) cE

namespace PostLeavesGS

variable {ℓ : ℕ} {W : WData ℓ} {hℓ : 0 < ℓ} {hodd : ¬ W.OddEmptyUnit}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}

/-- The seven companion conjuncts of the leaves, from the companion leaf in Branch 2.
Kind: PROVED. -/
theorem hcomp (h : PostLeavesGS W hℓ hodd hS2N) : CompanionFactSeven W.toRCData :=
  companionFactSeven_of_companionLeaf h.companion hodd

/-- The package of the leaves. Kind: definition. -/
def pkg (h : PostLeavesGS W hℓ hodd hS2N) : @GenuineSelmerPackageK ℓ h.elliptic W :=
  haveI := h.elliptic
  haveI := h.full
  genuineSelmerPackageK_of_companionSeven h.hcomp hS2N h.serre h.cmj hℓ h.frobTrace h.milne
    h.iwasawa h.S h.addr

/-- **The leaves over the companion package give the leaves over a pinned package**
(tex 2595–5645). Kind: definition. -/
def toPostLeavesGW (h : PostLeavesGS W hℓ hodd hS2N) : PostLeavesGW W :=
  haveI := h.elliptic
  haveI := h.full
  { companion := h.companion
    address := h.address
    pkg := h.pkg
    facts := companionFacts_of_companionFactSeven h.hcomp
    cE := h.cE
    clearing := h.clearing
    base_zero := h.base_zero
    prim_regular := h.prim_regular
    calibration := h.calibration }

end PostLeavesGS

/-- The post predicate of the leaves without the companion fact: for every `0 < ℓ`, the branch
hypothesis and `hS2N`, the leaves `PostLeavesGS`. Kind: definition. -/
abbrev PostGS (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∀ (hℓ : 0 < ℓ) (hodd : ¬ W.OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S),
    Nonempty (PostLeavesGS W hℓ hodd hS2N)

/-- **The branch-form leaves without the companion fact give those over a pinned package**:
`0 < ℓ` from `Adm ℓ`, the branch hypothesis from the leaves, `hS2N` from `hS2N`.
Kind: definition. -/
def rcLeavesBrGW_of_leavesGS (L : RCLeavesBr PostGS)
    (hS2N : ∀ ℓ : ℕ, Adm ℓ → ∀ h δ : ℤ, ∀ p : ℕ, p.Prime →
      p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ ((L.data ℓ h).withChoices h δ).toRCData.S) :
    RCLeavesBr (fun _ W => Nonempty (PostLeavesGW W)) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun ℓ hadm hSel h hG δ hδ hU =>
    let ⟨p⟩ := L.post ℓ hadm hSel h hG δ hδ hU hadm.1 hU (hS2N ℓ hadm h δ)
    ⟨p.toPostLeavesGW⟩

/-- **Theorem 5.3 from `Prints`, the leaves without the companion fact, and `hS2N` for the data**
(PROVED): `restrictedConverseGenuine_of_leavesGW` through `rcLeavesBrGW_of_leavesGS`. Remaining
inputs, per final datum `W` in Branch 2 (fields of `PostLeavesGS`): `companion`, `address`,
`serre`, `cmj`, `frobTrace`, `milne`, `iwasawa`, `S`, `full`, `addr`, `cE`, `clearing`,
`base_zero`, `prim_regular`, `calibration`; globally `hS2N`. -/
theorem restrictedConverseGenuine_of_leavesGS (P : Prints) (L : RCLeavesBr PostGS)
    (hS2N : ∀ ℓ : ℕ, Adm ℓ → ∀ h δ : ℤ, ∀ p : ℕ, p.Prime →
      p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ ((L.data ℓ h).withChoices h δ).toRCData.S) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesGW P (rcLeavesBrGW_of_leavesGS L hS2N)

end ZInQ.Contrib.OneProof.GenuineSelmerW
