import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.TwistDown
import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.CMj

/-!
# No CM for the quadratic twists of `E_ℓ`, from the `j`-invariant

The detector needs `E_ℓ^{(D)}` to be without CM. Main's `GlueSweep.Tate.qtwist_ecurve_hasNoCM`
supplies it through the printed-arithmetic interface. This file obtains it instead from the
`j`-invariant and the generic `Ms7Mx.R6b.hasNoCM_of_j_ne_int` (a curve over `ℚ` whose
`j`-invariant is not an integer has no CM, from `CMjInteger`):
`E_ℓ^{(D)} = E_{ℓD}` (`ThetaE.qtwist_ecurve_eq_curve`), and `j(E_m) = 35152/9` for `m ≠ 0`.

* `curve_Δ`, `curve_c₄`, `j_eq_inv_Δ_mul`: the discriminant, `c₄` and `j = Δ⁻¹ c₄³`;
* `qtwist_ecurve_j`: `j(E_ℓ^{(D)}) = 35152/9`;
* `qtwist_ecurve_hasNoCM'`: as `GlueSweep.Tate.qtwist_ecurve_hasNoCM` (integral `D`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open ZInQ.Contrib.CloudB3RC53

theorem curve_Δ (m : ℚ) : (ZInQ.Manuscript.curve m).Δ = 2304 * m ^ 6 := by
  simp [ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_c₄ (m : ℚ) : (ZInQ.Manuscript.curve m).c₄ = 208 * m ^ 2 := by
  simp [ZInQ.Manuscript.curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem j_eq_inv_Δ_mul (W : WeierstrassCurve ℚ) [W.IsElliptic] : W.j = W.Δ⁻¹ * W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']

/-- **`j(E_ℓ^{(D)}) = 35152/9`** for `ℓ > 0`, `D ≠ 0`. -/
theorem qtwist_ecurve_j {ℓ : ℕ} (hℓ : 0 < ℓ) {D : ℤ} (hD : D ≠ 0)
    [(qtwist (Ecurve ℓ) (D : ℚ)).IsElliptic] : (qtwist (Ecurve ℓ) (D : ℚ)).j = 35152 / 9 := by
  have hm : (((ℓ : ℤ) * D : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (by exact_mod_cast hℓ.ne') hD
  have hΔ : (qtwist (Ecurve ℓ) (D : ℚ)).Δ = 2304 * (((ℓ : ℤ) * D : ℤ) : ℚ) ^ 6 := by
    rw [qtwist_ecurve_eq_curve, curve_Δ]
  have hc : (qtwist (Ecurve ℓ) (D : ℚ)).c₄ = 208 * (((ℓ : ℤ) * D : ℤ) : ℚ) ^ 2 := by
    rw [qtwist_ecurve_eq_curve, curve_c₄]
  rw [j_eq_inv_Δ_mul, hΔ, hc]
  field_simp
  ring

/-- **No CM for `E_ℓ^{(D)}`** (as `GlueSweep.Tate.qtwist_ecurve_hasNoCM`, for integral `D`), from
`CMjInteger` through `Ms7Mx.R6b.hasNoCM_of_j_ne_int`. -/
theorem qtwist_ecurve_hasNoCM' (hcm : ZInQ.Manuscript.RC.PrintsArith.CMjInteger) {ℓ : ℕ}
    (hℓ : 0 < ℓ) {D : ℤ} (hD : D ≠ 0) [(qtwist (Ecurve ℓ) (D : ℚ)).IsElliptic] :
    ZInQ.Manuscript.RC.PrintsArith.HasNoCM (qtwist (Ecurve ℓ) (D : ℚ)) := by
  refine ZInQ.Contrib.OneProof.Ms7Mx.R6b.hasNoCM_of_j_ne_int hcm _ fun z hz => ?_
  rw [qtwist_ecurve_j hℓ hD] at hz
  have h9 : (z : ℚ) * 9 = 35152 := by rw [← hz]; norm_num
  have h9' : z * 9 = 35152 := by exact_mod_cast h9
  omega

end ZInQ.Manuscript.RC.ThetaE
