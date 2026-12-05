import ZInQKernel.Contrib.RC53Assist.CentralBridge.GSelmerUnramified

/-!
# Good reduction of `E_ℓ^{(h)}` at places prime to `6ℓh`

`Etw ℓ h = qtwist (Ecurve ℓ) h : y² = x³ + 2ℓh x² − 3ℓ²h² x`, with discriminant
`2^8 · 3^2 · ℓ^6 · h^6`. At a finite place `w` of a number field `K` with `6ℓh ∉ w` its
coefficients are integral, its discriminant is a unit and `w ∤ 2`: `GoodAt (Etw ℓ h) w`, in the
form of G-C's `ecurve_good_at` (whose proof this follows).

* `etw_Δ` (PROVED), `goodAt_etw` (PROVED).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB

open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC53Assist.CentralBridge.Gen (GoodAt)

theorem etw_a₁ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).a₁ = 0 := rfl
theorem etw_a₃ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).a₃ = 0 := rfl

theorem etw_a₂ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).a₂ = 2 * ℓ * h := by
  simp [Etw, qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₂]
  ring

theorem etw_a₄ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).a₄ = -3 * ℓ ^ 2 * h ^ 2 := by
  simp [Etw, qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₄]
  ring

theorem etw_a₆ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).a₆ = 0 := by
  simp [Etw, qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₆]

/-- The discriminant of `E_ℓ^{(h)}`. PROVED. -/
theorem etw_Δ (ℓ : ℕ) (h : ℤ) : (Etw ℓ h).Δ = 2 ^ 8 * 3 ^ 2 * (ℓ : ℚ) ^ 6 * (h : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, etw_a₁, etw_a₂, etw_a₃, etw_a₄, etw_a₆]
  ring

variable {K : Type} [Field K] [NumberField K]

/-- **`E_ℓ^{(h)}` has good reduction at places prime to `6ℓh`.** PROVED. -/
theorem goodAt_etw (ℓ : ℕ) (h : ℤ) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((6 * ℓ * h : ℤ) : 𝓞 K) ∉ w.asIdeal) : GoodAt (Etw ℓ h) w := by
  have hdvd : ∀ a b : 𝓞 K, ((6 * ℓ * h : ℤ) : 𝓞 K) = a * b → a ∉ w.asIdeal := fun a b e ha =>
    hw (e ▸ w.asIdeal.mul_mem_right b ha)
  have h2 : (2 : 𝓞 K) ∉ w.asIdeal := hdvd 2 (3 * ℓ * h) (by push_cast; ring)
  have hint : ∀ z : ℤ, w.valuation K (algebraMap ℚ K z) ≤ 1 := fun z => by
    simpa using w.valuation_le_one (K := K) (z : 𝓞 K)
  refine ⟨fun a ha => ?_, ?_, h2⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, etw_a₁, map_zero, map_zero]
      exact zero_le
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂, etw_a₂,
        show (2 * (ℓ : ℚ) * (h : ℚ)) = ((2 * (ℓ : ℤ) * h : ℤ) : ℚ) by push_cast; ring]
      exact hint _
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃, etw_a₃, map_zero, map_zero]
      exact zero_le
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄, etw_a₄,
        show (-3 * (ℓ : ℚ) ^ 2 * (h : ℚ) ^ 2) = ((-3 * (ℓ : ℤ) ^ 2 * h ^ 2 : ℤ) : ℚ) by
          push_cast; ring]
      exact hint _
    · rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆, etw_a₆, map_zero, map_zero]
      exact zero_le
  · have hint2 : ∀ a b : ℤ, 6 * (ℓ : ℤ) * h = a * b → ((a : ℤ) : 𝓞 K) ∉ w.asIdeal := fun a b e =>
      hdvd a b (by rw [← Int.cast_mul, e])
    have hnot : ((2 ^ 8 * 3 ^ 2 * (ℓ : ℤ) ^ 6 * h ^ 6 : ℤ) : 𝓞 K) ∉ w.asIdeal := by
      intro hm
      rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_pow,
        Int.cast_pow] at hm
      rcases w.isPrime.mem_or_mem hm with hm | hm
      · rcases w.isPrime.mem_or_mem hm with hm | hm
        · rcases w.isPrime.mem_or_mem hm with hm | hm
          · exact hint2 2 (3 * ℓ * h) (by ring) (w.isPrime.mem_of_pow_mem _ hm)
          · exact hint2 3 (2 * ℓ * h) (by ring) (w.isPrime.mem_of_pow_mem _ hm)
        · exact hint2 ℓ (6 * h) (by ring) (w.isPrime.mem_of_pow_mem _ hm)
      · exact hint2 h (6 * ℓ) (by ring) (w.isPrime.mem_of_pow_mem _ hm)
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).2 hnot
    have e1 : ((Etw ℓ h).baseChange K).Δ = algebraMap ℚ K (Etw ℓ h).Δ :=
      WeierstrassCurve.map_Δ _ _
    have e2 : (Etw ℓ h).Δ = ((2 ^ 8 * 3 ^ 2 * (ℓ : ℤ) ^ 6 * h ^ 6 : ℤ) : ℚ) := by
      rw [etw_Δ]
      push_cast
      ring
    rw [e1, e2, map_intCast, ← map_intCast (algebraMap (𝓞 K) K)]
    exact this

end ZInQ.Contrib.OneProof.Ms7Mx.CalB
