import ZInQKernel.Contrib.CloudB3RC53.Basic

/-!
# Theorem 5.3, Lane RC11-even: `E_ℓ` is an elliptic curve

`E_ℓ = Ecurve ℓ : y² = x³ + 2ℓ x² − 3ℓ² x = x (x − ℓ) (x + 3ℓ)` (tex L1763). Its discriminant is
`Δ = 16 a₄² (a₂² − 4 a₄) = 2304 ℓ⁶` (`ecurve_Δ`), so `E_ℓ` is elliptic for `ℓ ≠ 0`
(`ecurve_isElliptic_of_ne_zero`, PROVED).
-/

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53

/-- **The discriminant of `E_ℓ`** (PROVED): `Δ(E_ℓ) = 2304 ℓ⁶`. -/
theorem ecurve_Δ (ℓ : ℕ) : (Ecurve ℓ).Δ = 2304 * (ℓ : ℚ) ^ 6 := by
  simp only [Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **`E_ℓ` is an elliptic curve for `ℓ ≠ 0`** (PROVED). -/
theorem ecurve_isElliptic_of_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) : (Ecurve ℓ).IsElliptic where
  isUnit := by
    rw [ecurve_Δ]
    refine isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ?_))
    exact_mod_cast hℓ

end ZInQ.Manuscript.RC.Even
