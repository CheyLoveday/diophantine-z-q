import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package
import ZInQKernel.Contrib.OneProof.PrimRegular.Unconditional

/-!
# The primitive-regularity leaf over the genuine Selmer package

Manuscript `diophantine_zq.tex`, Proposition 9.6 (`ex:arith-prim-regular`, the regularity clause:
tex 4915–4918, 4976–5197): the primitive coordinate `u_{prim,x}` lies in `Λ[1/2]`.

The wired leaf `PrimRegularityInputsHPK D` is, unconditionally, the statement
`∀ F x, InLamHalf (D.uPrim F x)` (`primRegularityInputsHPK_iff`), its switching data resting on an
artificial witness. Here the leaf is stated honestly on the package's own coordinate:

* `PrimRegularG pkg` (definition): at every address of every final family, the package's primitive
  coordinate `uPrimG ∈ Frac Λ` (the value at `0` of the limit chain of the staged presentation) lies
  in `Λ[1/2]`;
* `PrimRegularG.inLamHalf` (PROVED): then `InLamHalf (D.uPrim F x)` (through the package's
  `t`-expansion);
* **`PrimRegularG.toHPK`** (PROVED): the leaf implies the current leaf `PrimRegularityInputsHPK`;

The field `u` of the wired leaf is no longer free: it is the package's `uPrimG`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.Rings ZInQ.Contrib.CloudB3RC53

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The primitive-regularity leaf on the package** (Proposition 9.6, tex 4915–4918): the
package's primitive coordinate lies in `Λ[1/2]` at every address. Kind: definition. -/
def PrimRegularG (pkg : GenuineSelmerPackage W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    (pkg.at_ hF x).uPrimG ∈ lambdaHalfToFrac.range

/-- **`u_{prim,x}` has bounded denominators** (tex 4915–4918). Kind: PROVED. -/
theorem PrimRegularG.inLamHalf {pkg : GenuineSelmerPackage W} (h : PrimRegularG pkg)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) :
    InLamHalf (W.toRCData.uPrim F x) :=
  inLamHalf_of_isTExpansion (pkg.at_ hF x).uPrimG_isTExpansion (h Co Ce F hF x)

/-- **The package leaf implies the current leaf** `PrimRegularityInputsHPK` (tex 4976–5197).
Kind: PROVED. -/
theorem PrimRegularG.toHPK {pkg : GenuineSelmerPackage W} (h : PrimRegularG pkg) :
    PrimRegularityInputsHPK W.toRCData :=
  (PrimRegular.primRegularityInputsHPK_iff W.toRCData).mpr fun _ _ _ hF x => h.inLamHalf hF x

end ZInQ.Contrib.OneProof.GenuineSelmer
