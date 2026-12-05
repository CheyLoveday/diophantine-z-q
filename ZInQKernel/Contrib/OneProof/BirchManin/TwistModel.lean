import ZInQKernel.Contrib.OneProof.BirchManin.Normalization
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Curve

/-!
# The twist-stable odd model

`TwistOddModel E`: every odd twist of `E` is a twist of `E₁` by an odd integer;
`twistOddModel_ecurve` (odd `ℓ`) and `twistOddModel_qtwist` (stable under odd twists);
`odd_sigma_mul_of_coprime` (the retained indices `σD` are odd).
Provenance (c).
-/

noncomputable section

open ZInQ.Contrib.CloudB3RC53

namespace ZInQ.Manuscript.RC.BirchManin

/-- Every odd twist of `E` is the twist of `E₁` by an odd integer. -/
def TwistOddModel (E : WeierstrassCurve ℚ) : Prop :=
  ∀ h : ℤ, Odd h → ∃ c : ℤ, Odd c ∧ qtwist E (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)

theorem twistOddModel_ecurve {ℓ : ℕ} (hℓ : Odd ℓ) : TwistOddModel (Ecurve ℓ) :=
  fun _ hh => qtwist_ecurve_odd hℓ hh

theorem twistOddModel_qtwist {E : WeierstrassCurve ℚ} (hE : TwistOddModel E) {k : ℤ}
    (hk : Odd k) : TwistOddModel (qtwist E (k : ℚ)) := fun h hh => by
  obtain ⟨c, hc, heq⟩ := hE (h * k) (hh.mul hk)
  refine ⟨c, hc, ?_⟩
  rw [Nonvanishing.qtwist_qtwist]
  push_cast at heq
  exact heq

/-- `σD` is odd for a sign `σ = ±1` and `D` prime to a level `N` with `4 ∣ N`. -/
theorem odd_sigma_mul_of_coprime {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {D N : ℕ} (hN : 4 ∣ N)
    (hc : D.Coprime N) : Odd (σ * (D : ℤ)) := by
  have h2 : ¬ 2 ∣ D := fun h2 => by
    have h21 : 2 ∣ Nat.gcd D N := Nat.dvd_gcd h2 (dvd_trans (by norm_num) hN)
    rw [Nat.Coprime.gcd_eq_one hc] at h21
    omega
  have hD' : (D : ℤ) % 2 = 1 := by omega
  rcases hσ with rfl | rfl <;> exact Int.odd_iff.mpr (by omega)

end ZInQ.Manuscript.RC.BirchManin
