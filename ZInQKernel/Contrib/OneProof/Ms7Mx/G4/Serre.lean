import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut

/-!
# Serre's open image at one curve, and positivity from admissibility

Manuscript `diophantine_zq.tex`, tex 3597–3605 (the fixed Tate image `Γ_d ⊂ ρ_T(G_{ℚ(μ_{2^∞})})`).

The generic-curve lemmas of the Tate wiring (`TateWiring.tateImage`, `GlueSweep.Tate.tateImageOf`,
the moving-character propositions) read Serre's printed theorem only as its conclusion at their
own curve `E`, through `TateWiring.serre_Γ_le_range E hS hE hconv`. The edition's copies of them
take that conclusion as their hypothesis:

* `SerreAtCurve E` (definition, Prop): for non-CM `E`, the image of the determinant-one part of the
  2-adic Tate representation contains `Γ_d` for some `d ≥ 2`; exactly the conclusion of
  `TateWiring.serre_Γ_le_range E` at a fixed `E`;
* **`serreAtCurve`** (PROVED): the narrowed binder `G3b.SerreSL2At` gives it at `E_ℓ`, `Adm ℓ`;
* `serreAtCurve_of_serreThm3` (PROVED): the printed theorem gives it at every curve.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G4

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- **Serre's open image at one curve** (definition, Prop): the conclusion of
`TateWiring.serre_Γ_le_range` at the curve `E`. -/
def SerreAtCurve (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  PrintsArith.HasNoCM E → ∀ hconv : TateWiring.DetTateTwoCyclotomicConverse E,
    ∃ d, 2 ≤ d ∧ Moving.Γ d ≤ (TateWiring.rhoSL E hconv).range

/-- **The narrowed binder gives the open image at `E_ℓ`** (PROVED). -/
theorem serreAtCurve (hN : G3b.SerreSL2At) {ℓ : ℕ} (hadm : Adm ℓ) :
    @SerreAtCurve (Ecurve ℓ) (G3b.ecurve_isElliptic_of_adm hadm) :=
  fun hE hconv => hN ℓ hadm hE hconv

/-- **The printed theorem gives the open image at every curve** (PROVED). -/
theorem serreAtCurve_of_serreThm3 (hS : PrintsArith.SerreThm3) (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : SerreAtCurve E :=
  fun hE hconv => TateWiring.serre_Γ_le_range E hS hE hconv

end ZInQ.Contrib.OneProof.Ms7Mx.G4
