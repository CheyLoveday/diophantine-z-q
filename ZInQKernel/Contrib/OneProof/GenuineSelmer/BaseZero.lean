import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package
import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.FaithfulBridge

/-!
# The base-zero leaf over the genuine Selmer package: the field, the ultrafilter and `u_prim`

Manuscript `diophantine_zq.tex`, Lemma 8.11 (`ex:arith-base-zero`, tex 4330–4376), Definition 8.7
(tex 3877–3892) and the field `K = ℚ(√k)` (tex 2720).

The faithful base-zero leaf (`BaseZeroLeafModelFaithful`) takes its own number field `K`, its own
ultrafilter `U` and its own generic coordinate `uprim`. Over the package:

* `BaseZeroModelG pkg hF` (definition): the faithful leaf model with
  - `K := pkg.C.K`, the package's coefficient field (no free field);
  - `hU`: the core's ultrafilter is the family package's ultrafilter;
  - `huprim`: the core's generic coordinate is the package's primitive coordinate at the address
    `x = 0`, `(pkg.at_ hF 0).uPrimG` (the value at `0` of the address-`0` limit chain);
* `BaseZeroModelG.hprimId_of_pin` (PROVED): with the pin, the core's identification `hprimId` is
  the package's `t`-expansion;
* `uprim_eq_of_core` (PROVED): conversely every faithful core over the package's address `0`
  already has `uprim = uPrimG` (`IsTExpansion.unique_left`), so the `u_prim` pin costs nothing;
* `BaseZeroLeafG pkg` (definition) and **`BaseZeroLeafG.toText`** (PROVED): the leaf on the package
  implies the current leaf `BaseZeroLeafInputsText`.

What remains free in the core (classes as in the design): the two-term model `Dm`, `zm` and the
window `CU`, `e1`, `e2`, `hd` (definable after a four-term restatement on the address-0 limit
chain), the duality block `C′`, `C`, `Z`, `j`, `c`, `z`, `ψ`, `pd1`, `pd2` (deletable with
`w := lP0`), the central comparison `central` (Lemma 8.8, manuscript-only), the genuine stages,
`pi0`, `N`, `M0` (after the `t = 0` specialization), `L` (after its exposure from lane E2), and
`κ` (after the quasi-isomorphism of Lemma 8.8).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.BaseZeroAssembly ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.BaseZeroLeaf
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The faithful base-zero model over the package** (tex 4330–4376): the Heegner data and a
faithful core over the package's field `C.K`, with the family package's ultrafilter and the
package's primitive coordinate at the address `0`. Kind: definition (data). -/
structure BaseZeroModelG (pkg : GenuineSelmerPackage W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the conductor-one Heegner point over the package's field -/
  P : (curveOver ℓ pkg.C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K P
  /-- the faithful core at `P` -/
  core : BaseZeroCoreFaithful W.toRCData F ‹_› pkg.C.K P
  /-- the core's ultrafilter is the family's (pin) -/
  hU : core.U = (pkg.fam Co Ce F hF).U
  /-- the core's generic coordinate is the package's primitive coordinate at `x = 0` (pin) -/
  huprim : core.uprim = (pkg.at_ hF 0).uPrimG

namespace BaseZeroModelG

variable {pkg : GenuineSelmerPackage W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F}

/-- **With the pin, `hprimId` is the package's `t`-expansion** (tex 4153, 4330–4337).
Kind: PROVED. -/
theorem hprimId_of_pin (M : BaseZeroModelG pkg hF) :
    IsTExpansion M.core.uprim (W.toRCData.uPrim F 0) := by
  rw [M.huprim]
  exact (pkg.at_ hF 0).uPrimG_isTExpansion

/-- **The current leaf model** (definition): forget the pins. -/
def toFaithful (M : BaseZeroModelG pkg hF) : BaseZeroLeafModelFaithful W.toRCData F where
  hE := ‹_›
  K := pkg.C.K
  P := M.P
  heegner := M.heegner
  core := M.core

end BaseZeroModelG

/-- **The `u_prim` pin is automatic**: every faithful core over the package's field has generic
coordinate `uPrimG` at the address `0` (`hprimId` and `IsTExpansion.unique_left`). Kind: PROVED. -/
theorem uprim_eq_of_core (pkg : GenuineSelmerPackage W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F)
    {P : (curveOver ℓ pkg.C.K).toAffine.Point}
    (core : BaseZeroCoreFaithful W.toRCData F ‹_› pkg.C.K P) :
    core.uprim = (pkg.at_ hF 0).uPrimG :=
  (pkg.at_ hF 0).uPrimG_unique core.hprimId

/-- **The base-zero leaf on the package** (tex 4330–4376), quantified as
`BaseZeroLeafInputsText`. Kind: definition. -/
def BaseZeroLeafG (pkg : GenuineSelmerPackage W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroModelG pkg hF)

/-- **The package leaf implies the faithful leaf** (tex 4330–4376). Kind: PROVED. -/
theorem BaseZeroLeafG.toFaithful {pkg : GenuineSelmerPackage W} (h : BaseZeroLeafG pkg) :
    BaseZeroLeafInputsFaithful W.toRCData :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map BaseZeroModelG.toFaithful

/-- **The package leaf implies the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376).
Kind: PROVED. -/
theorem BaseZeroLeafG.toText {pkg : GenuineSelmerPackage W} (h : BaseZeroLeafG pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  baseZeroLeafInputsText_of_faithful h.toFaithful

end ZInQ.Contrib.OneProof.GenuineSelmer
