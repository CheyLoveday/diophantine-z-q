import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.FaithfulCore
import ZInQKernel.Contrib.RC53Assist.DiskOrders.DegreeZero

/-!
# The base-zero leaf's torsion input `htor`, from Mordell–Weil

Manuscript `diophantine_zq.tex`, the finiteness of the rational `2`-primary torsion used at tex 5286–5287
(`H⁰` of the compact Kummer complex vanishes).

The field `kp : KummerPerfect S (curveOver ℓ C.K) hFull` of `Ms75Final.BaseZeroInputs4LAt` needs, for its
shape in degree `0` (`CalibrationShape.compactKummer_homology_zero`) and for the literature route
(`Wiring.calibrationShape_of_literature`, instance argument `hpt`), the finiteness of the `2`-primary
component of `E(K)` for `E = curveOver ℓ K = (Ecurve ℓ).baseChange K`. This file proves it from the
Mordell–Weil print `DiskOrders.MordellWeilNumberFieldPrint`; the headline's leaves supply that print as
`Ms7MW.mordellWeilNumberFieldPrint_of_weil hWeil` from their counted print field `hWeil` (Weil 1929, §20).

* `finite_twoPrimary_of_mordellWeil` (PROVED): for every elliptic curve over a number field.
* `htor_curveOver` (PROVED): at the curves `curveOver ℓ K` of the base-zero leaf.

The decidable equality on `K` (the group law of `W.toAffine.Point` and the print use one) is a binder of
the general statement and is the classical one in `htor_curveOver`, stated for a generic `K`.

Kinds: theorems (PROVED, from the print).
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.RepC

open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_primaryComponent_of_fg)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

/-- **Finite rational `2`-primary torsion from Mordell–Weil** (PROVED): over a number field `K`, the
`2`-primary component of the group of points of an elliptic curve is finite. -/
theorem finite_twoPrimary_of_mordellWeil (hMW : MordellWeilNumberFieldPrint) (K : Type) [Field K]
    [NumberField K] [hK : DecidableEq K] (W : WeierstrassCurve K) [hW : W.IsElliptic] :
    Finite (AddCommGroup.primaryComponent W.toAffine.Point 2) :=
  haveI : AddGroup.FG W.toAffine.Point := @hMW K _ _ hK W hW
  finite_primaryComponent_of_fg

open scoped Classical in
/-- **`htor` at the base-zero leaf's curves** (PROVED): the `2`-primary component of
`(curveOver ℓ K)(K)` is finite, for every number field `K`. The group law is read with the classical
decidable equality on the generic `K` (as in `CalibrationShape.compactKummer_homology_zero`), so no
instance of the specialized field is consulted. -/
theorem htor_curveOver (hMW : MordellWeilNumberFieldPrint) (ℓ : ℕ)
    [h : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] (K : Type) [Field K] [NumberField K] :
    haveI := isElliptic_curveOver h K
    Finite (AddCommGroup.primaryComponent (curveOver ℓ K).toAffine.Point 2) :=
  haveI := isElliptic_curveOver h K
  finite_twoPrimary_of_mordellWeil hMW K (curveOver ℓ K)

end ZInQ.Contrib.OneProof.Ms7Mx.RepC
