import Mathlib

/-!
# K16 / App E central calibration, (U)-core: the twisted integral model

The integral model `y² = x³ + 2c x² − 3c² x`, i.e. `[a₁, a₂, a₃, a₄, a₆] = [0, 2c, 0, −3c², 0]`.
Proved here (Mathlib only):

* `ecurveTwistInt_Δ`: `Δ = 2304 c⁶ = 2⁸ · 3² · c⁶`;
* `ecurveTwistInt_good`: for a prime `q ∤ 6` with `q ∤ c`, `q ∤ Δ`;
* `ecurveTwistInt_eq`: at `c = ℓ h` the model is `[0, 2ℓh, 0, −3ℓ²h², 0]`;
* `ecurveTwistInt_isElliptic`: for `c ≠ 0` the rational curve is elliptic (a theorem, not an
  instance).
-/

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

/-- The integral model `[0, 2c, 0, −3c², 0]`. -/
def ecurveTwistInt (c : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 2 * c, 0, -3 * c ^ 2, 0⟩

/-- **The discriminant of the twisted model** (PROVED): `Δ = 2304 c⁶`. -/
theorem ecurveTwistInt_Δ (c : ℤ) : (ecurveTwistInt c).Δ = 2304 * c ^ 6 := by
  simp only [ecurveTwistInt, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **Good reduction of the twisted model** (PROVED): for a prime `q ∤ 6` with `q ∤ c`,
`q ∤ Δ`. -/
theorem ecurveTwistInt_good {q : ℕ} {c : ℤ} (hq : q.Prime) (h6 : ¬ q ∣ 6)
    (hc : ¬ (q : ℤ) ∣ c) : ¬ (q : ℤ) ∣ (ecurveTwistInt c).Δ := by
  rw [ecurveTwistInt_Δ]
  intro h
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hp.dvd_or_dvd h with h1 | h1
  · have h2 : q ∣ 2 ^ 8 * 3 ^ 2 := by
      have h3 : ((q : ℕ) : ℤ) ∣ ((2 ^ 8 * 3 ^ 2 : ℕ) : ℤ) := by
        norm_num
        exact h1
      exact Int.natCast_dvd_natCast.mp h3
    rcases hq.dvd_mul.1 h2 with h3 | h3
    · exact h6 (dvd_trans (hq.dvd_of_dvd_pow h3) (by norm_num))
    · exact h6 (dvd_trans (hq.dvd_of_dvd_pow h3) (by norm_num))
  · exact hc (hp.dvd_of_dvd_pow h1)

/-- **The twisted model at `c = ℓ h`** (PROVED, by ring normalization). -/
theorem ecurveTwistInt_eq (ℓ : ℕ) (h : ℤ) :
    ecurveTwistInt (ℓ * h) = ⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ := by
  ext <;> simp only [ecurveTwistInt] <;> ring

/-- **The rational twisted curve is elliptic for `c ≠ 0`** (PROVED). -/
theorem ecurveTwistInt_isElliptic {c : ℤ} (hc : c ≠ 0) :
    ((ecurveTwistInt c).map (Int.castRingHom ℚ)).IsElliptic := by
  refine ⟨?_⟩
  rw [WeierstrassCurve.map_Δ, ecurveTwistInt_Δ, isUnit_iff_ne_zero]
  simp [hc]

end ZInQ.Contrib.K16LocalCone
