import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateKummer`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.GlueSweep.Tate

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Moving ZInQ.Manuscript.RC.TateWiring
open scoped WeierstrassCurve MatrixGroups
/-- **Proposition `ex:arith-moving-character` over the genuine Tate image and Kummer layer**
(tex 3500–3702), with `c_E = 16 d + 21` and the genuine `a_r = E.LFunction r` (Lane RC27). Kind:
PROVED from `SerreThm3` (PRINT), `HasNoCM E`, the GLUE `FrobeniusTrace E` (`tr ρ_T(Fr_r) = a_r`,
lane RC17's `Kummer.lean`) and the fields of `MovingDataK` (lane RC4's remaining GLUE/PRINT fields
other than the four Kummer fields and `kum_surj`, with the power-residue field `frob_kummer`).
Consumer: lane RC17's `moving_character_genuineG4` (hypotheses `hdetEq` and the field `kum_surj`
discharged by `detTateTwoEqCyclotomic_holds` and `kum_surj_genuine`). -/
theorem moving_character_genuineKG4 {E : WeierstrassCurve ℚ} [E.IsElliptic] (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E)
    (hE : HasNoCM E) (hT : FrobeniusTrace E) {n : ℕ} (M : MovingDataK E n) (B : ℕ)
    (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ M.good r ∧ (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧
      ∃ ξ : M.P r →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ z ∈ M.inertia r, ξ z = y) ∧
        (∀ j, M.over2N j → ∀ z ∈ M.decomp r j ⊔ M.decompBar r j, ξ z = 0) ∧
        (∀ j, M.act j → ξ (M.q r j) = 1 ∧ ξ (M.qbar r j) = -1) ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 2 + E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 2 - E.LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 1 + E.LFunction r + r ∧
        ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ 1 - E.LFunction r + r ∧
        ∀ χ : ℤ, (χ = 1 ∨ χ = -1) →
          ¬ (2 : ℤ) ^ (cE (tateImageOfG4 E hS hE).d + 1) ∣ E.LFunction r - 2 * χ :=
  moving_character_genuine_ofG4 hS hE hT M.toMovingData B S

/-- **Proposition `ex:arith-moving-character` for `E_ℓ`** (tex 3500–3702), over the genuine Tate
image and Kummer layer, with the genuine `a_r = (E_ℓ).LFunction r` (`= r + 1 − |Ẽ_ℓ(𝔽_r)|` at
`r ∤ 6ℓ`, lane RC3's `KSplit.LFunction_curve_apply_prime`). Kind: PROVED from `SerreThm3` (PRINT),
`CMjInteger` (GLUE), the GLUE `FrobeniusTrace (E_ℓ)` (`tr ρ_T(Fr_r) = a_r`, Lane RC27) and the
fields of `MovingDataK` (lane RC4's remaining interface fields). Consumer: lane RC17's
`moving_character_ecurve_genuine` (hypotheses `P : ArithPrints` (only `P.serre` used),
`H : GlueTate` and the field `kum_surj` replaced/discharged by `SerreThm3`, `glueTate`,
`kum_surj_genuine`). -/
theorem moving_character_ecurve_genuineSG4 (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) {ℓ : ℕ}
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) {n : ℕ}
    (M : MovingDataK (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) n) (B : ℕ) (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ M.good r ∧ (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧
      ∃ ξ : M.P r →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ z ∈ M.inertia r, ξ z = y) ∧
        (∀ j, M.over2N j → ∀ z ∈ M.decomp r j ⊔ M.decompBar r j, ξ z = 0) ∧
        (∀ j, M.act j → ξ (M.q r j) = 1 ∧ ξ (M.qbar r j) = -1) ∧
        ¬ (2 : ℤ) ^ (cE (ZInQ.Contrib.OneProof.Ms7Mx.G3b.tateImageEcurveS' hS hcm hℓ).d + 1) ∣
          2 + (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (ZInQ.Contrib.OneProof.Ms7Mx.G3b.tateImageEcurveS' hS hcm hℓ).d + 1) ∣
          2 - (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r ∧
        ¬ (2 : ℤ) ^ (cE (ZInQ.Contrib.OneProof.Ms7Mx.G3b.tateImageEcurveS' hS hcm hℓ).d + 1) ∣
          1 + (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r + r ∧
        ¬ (2 : ℤ) ^ (cE (ZInQ.Contrib.OneProof.Ms7Mx.G3b.tateImageEcurveS' hS hcm hℓ).d + 1) ∣
          1 - (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r + r ∧
        ∀ χ : ℤ, (χ = 1 ∨ χ = -1) →
          ¬ (2 : ℤ) ^ (cE (ZInQ.Contrib.OneProof.Ms7Mx.G3b.tateImageEcurveS' hS hcm hℓ).d + 1) ∣
            (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LFunction r - 2 * χ :=
  @moving_character_genuineKG4 (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (ecurve_isElliptic hℓ.1)
    (ZInQ.Contrib.OneProof.Ms7Mx.G4.serreAtCurve hS hℓ)
    (ecurve_hasNoCM_of hcm hℓ.1) hT n M B S

end ZInQ.Manuscript.RC.GlueSweep.Tate
