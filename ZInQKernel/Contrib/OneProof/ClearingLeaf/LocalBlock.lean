import Mathlib

/-!
# The local block of the clearing leaf: `det(Φ_v − q) = t² · unit + 2w`

Pure algebra over a commutative ring `R` with a unit `u = 1 + t`; the case of interest is
`Λ = ℤ₂[[t]]` with `u = 1 + t` (`ClearingLeaf/LambdaBlock.lean`).

If `Φ ≡ u^{±1} · I₂ (mod 2)` and `q` is odd, then

  `det(Φ − q) = t² · u^{ε − 1} + 2 w`   (`ε = ±1`),

with `w` given by an explicit polynomial in the entries (`blockW`). For the two conjugate places
`w, w̄` over a split prime, with `Φ_w ≡ u · I₂` and `Φ_w̄ ≡ u⁻¹ · I₂ (mod 2)`, the product of the two
local determinants is `≡ t⁴ / u² (mod 2)` (`det_pair`). In the form of the manuscript's
`δ_q = det(z Fr_q − q) · det(z⁻¹ Fr_q − q)` with `Fr_q ≡ I₂ (mod 2)` and `z ↦ u`: `delta_mod_two`.

**Classification.** PROVED (no hypotheses beyond the stated congruences).
-/

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open Matrix

variable {R : Type*} [CommRing R]

/-- The correction term of the local block: for `Φ = c · I₂ + 2E` and `q = 2m + 1`,
`det(Φ − q) = (c − 1)² + 2 · blockW c E m`. -/
def blockW (c : R) (E : Matrix (Fin 2) (Fin 2) R) (m : ℤ) : R :=
  -2 * (m : R) * (c - 1) + 2 * (m : R) ^ 2 + (c - (2 * (m : R) + 1)) * (E 0 0 + E 1 1) +
    2 * (E 0 0 * E 1 1 - E 0 1 * E 1 0)

/-- **The determinant of `c · I₂ + 2E − q` for odd `q = 2m + 1`** (PROVED). -/
theorem det_scalar_add_two_sub_odd (c : R) (E : Matrix (Fin 2) (Fin 2) R) (m : ℤ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) R) + (2 : R) • E - (((2 * m + 1 : ℤ)) : R) • 1).det =
      (c - 1) ^ 2 + 2 * blockW c E m := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, blockW]
  push_cast
  ring

/-- For odd `q`, `q = 2 · (q / 2) + 1` (PROVED). -/
theorem odd_eq_two_mul_ediv_add_one {q : ℤ} (hq : Odd q) : q = 2 * (q / 2) + 1 := by
  have h1 : q % 2 = 1 := Int.odd_iff.mp hq
  omega

/-- **`(u^ε − 1)² = t² · u^{ε−1}` for `u = 1 + t` and `ε = ±1`** (PROVED). -/
theorem sq_zpow_sub_one (u : Rˣ) (t : R) (hu : (u : R) = 1 + t) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    (((u ^ ε : Rˣ) : R) - 1) ^ 2 = t ^ 2 * ((u ^ (ε - 1) : Rˣ) : R) := by
  rcases hε with rfl | rfl
  · simp [hu]
  · have hval : ((u ^ ((-1 : ℤ) - 1) : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) ^ 2 := by
      rw [show ((-1 : ℤ) - 1) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
    rw [hval, _root_.zpow_neg_one]
    have h : ((u⁻¹ : Rˣ) : R) * (1 + t) = 1 := by rw [← hu, Units.inv_mul]
    linear_combination (((u⁻¹ : Rˣ) : R) - 1 - ((u⁻¹ : Rˣ) : R) * t) * h

/-- **The local block lemma** (PROVED): if `Φ = u^ε · I₂ + 2E` (that is, `Φ ≡ u^{±1} · I₂ mod 2`)
with `u = 1 + t`, `ε = ±1`, and `q` is odd, then
`det(Φ − q) = t² · u^{ε − 1} + 2 · blockW (u^ε) E (q / 2)`. -/
theorem det_block (u : Rˣ) (t : R) (hu : (u : R) = 1 + t) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (Φ E : Matrix (Fin 2) (Fin 2) R) (hΦ : Φ = ((u ^ ε : Rˣ) : R) • 1 + (2 : R) • E)
    (q : ℤ) (hq : Odd q) :
    (Φ - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      t ^ 2 * ((u ^ (ε - 1) : Rˣ) : R) + 2 * blockW ((u ^ ε : Rˣ) : R) E (q / 2) := by
  have hq' : (q : R) = (((2 * (q / 2) + 1 : ℤ)) : R) := by
    exact congrArg (fun n : ℤ => (n : R)) (odd_eq_two_mul_ediv_add_one hq)
  rw [hΦ, hq', det_scalar_add_two_sub_odd, sq_zpow_sub_one u t hu ε hε]

/-- **The local block in congruence form** (PROVED): `det(Φ − q) ∈ t² · R^× + 2R`. -/
theorem det_block_exists (u : Rˣ) (t : R) (hu : (u : R) = 1 + t) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (Φ : Matrix (Fin 2) (Fin 2) R)
    (hΦ : ∃ E : Matrix (Fin 2) (Fin 2) R, Φ = ((u ^ ε : Rˣ) : R) • 1 + (2 : R) • E)
    (q : ℤ) (hq : Odd q) :
    ∃ (v : Rˣ) (w : R), (Φ - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      t ^ 2 * (v : R) + 2 * w := by
  obtain ⟨E, hE⟩ := hΦ
  exact ⟨u ^ (ε - 1), _, det_block u t hu ε hε Φ E hE q hq⟩

/-- **The two conjugate places** (PROVED): with `Φ_w ≡ u · I₂` and `Φ_w̄ ≡ u⁻¹ · I₂ (mod 2)` and `q`
odd, the product of the two local determinants is `t⁴ · u⁻² + 2W`, i.e. `≡ t⁴ / (1 + t)² (mod 2)`. -/
theorem det_pair (u : Rˣ) (t : R) (hu : (u : R) = 1 + t)
    (Φ₁ Φ₂ E₁ E₂ : Matrix (Fin 2) (Fin 2) R)
    (h₁ : Φ₁ = (u : R) • 1 + (2 : R) • E₁) (h₂ : Φ₂ = ((u⁻¹ : Rˣ) : R) • 1 + (2 : R) • E₂)
    (q : ℤ) (hq : Odd q) :
    (Φ₁ - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det *
        (Φ₂ - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      t ^ 4 * ((u⁻¹ : Rˣ) : R) ^ 2 +
        2 * (t ^ 2 * blockW ((u⁻¹ : Rˣ) : R) E₂ (q / 2) +
          t ^ 2 * ((u⁻¹ : Rˣ) : R) ^ 2 * blockW (u : R) E₁ (q / 2) +
          2 * blockW (u : R) E₁ (q / 2) * blockW ((u⁻¹ : Rˣ) : R) E₂ (q / 2)) := by
  have d₁ := det_block u t hu 1 (Or.inl rfl) Φ₁ E₁ (by simpa using h₁) q hq
  have d₂ := det_block u t hu (-1) (Or.inr rfl) Φ₂ E₂ (by simpa using h₂) q hq
  have hv : ((u ^ ((-1 : ℤ) - 1) : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) ^ 2 := by
    rw [show ((-1 : ℤ) - 1) = -((2 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
  simp only [zpow_one, sub_self, zpow_zero, Units.val_one, mul_one, _root_.zpow_neg_one] at d₁ d₂
  rw [hv] at d₂
  rw [d₁, d₂]
  ring

/-- **`δ_q` modulo 2** (PROVED): with `Fr ≡ I₂ (mod 2)` (`Fr = 1 + 2E`), the twisted Frobenii
`z Fr` and `z⁻¹ Fr` at the two conjugate places (`z ↦ u = 1 + t`) and `q` odd,
`det(u Fr − q) · det(u⁻¹ Fr − q) = t⁴ · u⁻² + 2W` for some `W`. -/
theorem delta_mod_two (u : Rˣ) (t : R) (hu : (u : R) = 1 + t)
    (Fr E : Matrix (Fin 2) (Fin 2) R) (hFr : Fr = 1 + (2 : R) • E) (q : ℤ) (hq : Odd q) :
    ∃ W : R, ((u : R) • Fr - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det *
        (((u⁻¹ : Rˣ) : R) • Fr - (q : R) • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      t ^ 4 * ((u⁻¹ : Rˣ) : R) ^ 2 + 2 * W := by
  refine ⟨_, det_pair u t hu _ _ ((u : R) • E) (((u⁻¹ : Rˣ) : R) • E) ?_ ?_ q hq⟩
  · rw [hFr, smul_add, smul_smul, smul_smul, mul_comm (u : R) 2]
  · rw [hFr, smul_add, smul_smul, smul_smul, mul_comm ((u⁻¹ : Rˣ) : R) 2]

end ZInQ.Contrib.OneProof.ClearingLeaf
