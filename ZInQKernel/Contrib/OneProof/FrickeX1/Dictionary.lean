import ZInQKernel.HDecomp.ModCurves.Defs

/-!
# The Weber coordinate and `x(P)` generate the same field over `ℚ(j)`

`LeafModCurves.fieldX1 P` is `ℚ(j)(x(P))` for a point `P` of
`E_j : y² + t·xy = x³ − 36t³·x − t⁵`, `t = j − 1728` (Mathlib's `ofJNe0Or1728 j`). The literature
on `X₁(N)` (Fricke; I. S. Eum and D. H. Shin, J. Korean Math. Soc. 53 (2016), 1445–1457, eq. (3),
p. 3 of the arXiv version; Jeon–Kim–Schweizer) works instead with the Weber function
`h(P) = −2⁷3⁵ · g₂g₃/Δ · ℘(P)`, where `y'² = 4X³ − g₂X − g₃` is the model with `X = x + b₂/12`,
`y' = 2y + a₁x + a₃`, `g₂ = c₄/12`, `g₃ = c₆/216`.

* `adjoin_affine_eq`: `F(a·α + b) = F(α)` for `a ≠ 0` (any field extension).
* `weber_coeff_ofJ`: for `E_j`, `−2⁷3⁵ · g₂g₃/Δ = 12/t`, and `b₂/12 = t²/12`; so the Weber
  coordinate of `P` is the affine function `h = (12·x(P) + t²)/t` of `x(P)` (`weberX`).
* `fieldX1_eq_adjoin_weberX`: `fieldX1 P = ℚ(j)(h)`.

Reading step (not formalised): on a nonsingular complex fibre with `j ≠ 0, 1728`,
if `z` represents a nonidentity point `P` under analytic uniformisation, then
`℘(z) = x(P) + b₂/12` for the lattice of the displayed short model
(Silverman, AEC III.1 and VI.3). The algebraic definition uses `xCoord` also at the
identity, where `xCoord` is set to `0` but the analytic Weber function has a pole.
The Weber coordinate is affine in `x(P)`, not a `ℚ(j)^×`-multiple of it.
-/

set_option autoImplicit false

namespace ZInQ.Contrib.FrickeX1

open LeafModCurves WeierstrassCurve

section General

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `F(a·α + b) = F(α)` when `a ≠ 0`. -/
theorem adjoin_affine_eq (α : E) {a : F} (b : F) (ha : a ≠ 0) :
    IntermediateField.adjoin F {algebraMap F E a * α + algebraMap F E b} =
      IntermediateField.adjoin F {α} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
      (IntermediateField.mem_adjoin_simple_self F α)) (IntermediateField.algebraMap_mem _ b)
  · rw [IntermediateField.adjoin_simple_le_iff]
    set y := algebraMap F E a * α + algebraMap F E b with hy
    have hy' : y ∈ IntermediateField.adjoin F {y} := IntermediateField.mem_adjoin_simple_self F y
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha
    have hα : α = (algebraMap F E a)⁻¹ * (y - algebraMap F E b) := by
      rw [hy, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    rw [hα]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ a))
      (sub_mem hy' (IntermediateField.algebraMap_mem _ b))

end General

section Model

variable {K : Type*} [Field K]

theorem ofJ_b₂ (j : K) : (ofJNe0Or1728 j).b₂ = (j - 1728) ^ 2 := by
  simp only [ofJNe0Or1728, b₂]
  ring

theorem ofJ_c₄ (j : K) : (ofJNe0Or1728 j).c₄ = j * (j - 1728) ^ 3 := by
  simp only [ofJNe0Or1728, c₄, b₂, b₄]
  ring

theorem ofJ_c₆ (j : K) : (ofJNe0Or1728 j).c₆ = -(j * (j - 1728) ^ 5) := by
  simp only [ofJNe0Or1728, c₆, b₂, b₄, b₆]
  ring

theorem ofJ_Δ (j : K) : (ofJNe0Or1728 j).Δ = j ^ 2 * (j - 1728) ^ 9 := by
  simp only [ofJNe0Or1728, Δ, b₂, b₄, b₆, b₈]
  ring

/-- **The Weber normalisation for `ofJNe0Or1728 j`**: `−2⁷3⁵ · (c₄/12)(c₆/216)/Δ = 12/(j − 1728)`
(Eum–Shin's eq. (3): `f = −2⁷3⁵ g₂g₃/Δ · ℘`). -/
theorem weber_coeff_ofJ [CharZero K] (j : K) (hj : j ≠ 0) (ht : j - 1728 ≠ 0) :
    -(2 ^ 7 * 3 ^ 5) * ((ofJNe0Or1728 j).c₄ / 12) * ((ofJNe0Or1728 j).c₆ / 216) /
        (ofJNe0Or1728 j).Δ = 12 / (j - 1728) := by
  rw [ofJ_c₄, ofJ_c₆, ofJ_Δ]
  field_simp
  ring

/-- With `℘ = x + b₂/12`, the Weber function of a point with `x`-coordinate `x` on
`ofJNe0Or1728 j` is `(12x + (j−1728)²)/(j−1728)`. -/
theorem weber_ofJ [CharZero K] (j : K) (hj : j ≠ 0) (ht : j - 1728 ≠ 0) (x : K) :
    -(2 ^ 7 * 3 ^ 5) * ((ofJNe0Or1728 j).c₄ / 12) * ((ofJNe0Or1728 j).c₆ / 216) /
        (ofJNe0Or1728 j).Δ * (x + (ofJNe0Or1728 j).b₂ / 12) =
      (12 * x + (j - 1728) ^ 2) / (j - 1728) := by
  rw [weber_coeff_ofJ j hj ht, ofJ_b₂]
  field_simp

end Model

/-- `t = j − 1728 ∈ ℚ(j)`. -/
noncomputable def tj : Qj := RatFunc.X - 1728

theorem tj_ne_zero : tj ≠ 0 := X_sub_1728_ne_zero

/-- The Weber coordinate of `P` on `E_j`: `(12·x(P) + t²)/t`, `t = j − 1728`. -/
noncomputable def weberX (P : EjBar.toAffine.Point) : Kbar :=
  (12 * xCoord P + algebraMap Qj Kbar (tj ^ 2)) / algebraMap Qj Kbar tj

/-- `weberX P` equals the algebraic Weber expression for `EjBar`, using `xCoord P`.
The analytic interpretation applies only to nonidentity points. -/
theorem weberX_eq_weber (P : EjBar.toAffine.Point) :
    weberX P = -(2 ^ 7 * 3 ^ 5) * (EjBar.c₄ / 12) * (EjBar.c₆ / 216) / EjBar.Δ *
      (xCoord P + EjBar.b₂ / 12) := by
  have : CharZero Kbar := charZero_of_injective_algebraMap (algebraMap Qj Kbar).injective
  have hj : algebraMap Qj Kbar RatFunc.X ≠ 0 := (map_ne_zero _).2 RatFunc.X_ne_zero
  have ht : algebraMap Qj Kbar RatFunc.X - 1728 ≠ 0 := by
    rw [← map_ofNat (algebraMap Qj Kbar) 1728, ← map_sub]
    exact (map_ne_zero _).2 X_sub_1728_ne_zero
  have hb₂ : EjBar.b₂ = (algebraMap Qj Kbar RatFunc.X - 1728) ^ 2 := by
    rw [show EjBar.b₂ = algebraMap Qj Kbar Ej.b₂ from map_b₂ Ej (algebraMap Qj Kbar), Ej, ofJ_b₂]
    simp only [map_pow, map_sub, map_ofNat]
  have hc₄ :
      EjBar.c₄ = algebraMap Qj Kbar RatFunc.X * (algebraMap Qj Kbar RatFunc.X - 1728) ^ 3 := by
    rw [show EjBar.c₄ = algebraMap Qj Kbar Ej.c₄ from map_c₄ Ej (algebraMap Qj Kbar), Ej, ofJ_c₄]
    simp only [map_mul, map_pow, map_sub, map_ofNat]
  have hc₆ :
      EjBar.c₆ = -(algebraMap Qj Kbar RatFunc.X * (algebraMap Qj Kbar RatFunc.X - 1728) ^ 5) := by
    rw [show EjBar.c₆ = algebraMap Qj Kbar Ej.c₆ from map_c₆ Ej (algebraMap Qj Kbar), Ej, ofJ_c₆]
    simp only [map_neg, map_mul, map_pow, map_sub, map_ofNat]
  have hΔ :
      EjBar.Δ = algebraMap Qj Kbar RatFunc.X ^ 2 * (algebraMap Qj Kbar RatFunc.X - 1728) ^ 9 := by
    rw [show EjBar.Δ = algebraMap Qj Kbar Ej.Δ from map_Δ Ej (algebraMap Qj Kbar), Ej, ofJ_Δ]
    simp only [map_mul, map_pow, map_sub, map_ofNat]
  rw [hb₂, hc₄, hc₆, hΔ, weberX, tj]
  simp only [map_pow, map_sub, map_ofNat]
  field_simp
  ring

/-- **`fieldX1 P = ℚ(j)(h(P))`**: the Weber coordinate generates `K_N` over `ℚ(j)`. -/
theorem fieldX1_eq_adjoin_weberX (P : EjBar.toAffine.Point) :
    fieldX1 P = IntermediateField.adjoin Qj {weberX P} := by
  have ht : tj ≠ 0 := tj_ne_zero
  have h : weberX P = algebraMap Qj Kbar (12 / tj) * xCoord P + algebraMap Qj Kbar tj := by
    have ht' : algebraMap Qj Kbar tj ≠ 0 := (map_ne_zero _).2 ht
    rw [weberX, map_div₀, map_pow, map_ofNat]
    field_simp
  rw [fieldX1, h, adjoin_affine_eq _ _ (div_ne_zero (by norm_num) ht)]

end ZInQ.Contrib.FrickeX1
