import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.LFunction.Sign

/-!
# Functional equation of a weight-two newform with trivial character

For a newform `g` of weight `2` and level `M` with trivial character, the Fricke-completed
L-function `Λ s = M ^ (s / 2) * (2π) ^ (-s) * Γ(s) * L(g, s)` (on `2 < re s`) extends to an
entire function and satisfies `Λ (2 - s) = ε * Λ s` with `ε = ±1`.

This is the shape of Atkin–Lehner, Math. Ann. 185, §5 (5.4)–(5.7). The proof does not go
through the eigenform lemmas of that paper: the Fricke eigen-property of a newform with trivial
character, the entire continuation and the functional equation are taken from the vendored
newform and L-function theory, and the identification with the Dirichlet series on `2 < re s`
uses the coefficient bound there and the width-one cusp of `Γ₁(M)`.

The strong form also records the sign: `ε = I ^ 2 * w = -w`, where `w` is the eigenvalue of the
normalized Fricke operator on `g`.

## Main results

* `newformFE2_strong`: the functional equation with the sign identified as `-w`.
* `newformFE2`: the plain statement, with the `n`-th coefficient written as the period-one
  `q`-expansion coefficient.
-/

namespace ZInQ.Contrib.Ms7Mx.R17

open HeckeRing.GL2

/-- On `2 < re s`, the Fricke-completed L-function of a weight-two newform is
`M ^ (s / 2) * (2π) ^ (-s) * Γ(s)` times the Dirichlet series of its `q`-expansion
coefficients. -/
theorem frickeCompletedL_eq_LSeries (M : ℕ) [NeZero M] (g : Newform M 2) (s : ℂ)
    (hs : 2 < s.re) :
    CuspForm.frickeCompletedL g.toCuspForm (M.toPNat (NeZero.pos M)) s =
      (M : ℂ) ^ (s / 2) * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
        LSeries (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑g.toCuspForm)) s := by
  have hk : (0 : ℤ) < 2 := by decide
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk]
  have hL := CuspForm.LSeries_qExpansion_coeff_eq hk g.toCuspForm (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
  rw [Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hP : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and]
    intro h
    exact absurd h (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hM : ((M.toPNat (NeZero.pos M) : ℕ) : ℂ) = (M : ℂ) := rfl
  rw [hL, ModularForm.L, Complex.Gammaℂ_def, hM]
  field_simp

/-- Functional equation of a weight-two newform with trivial character, with the sign
identified: `ε = I ^ 2 * w = -w`, where the normalized Fricke operator acts on `g` by `w`. -/
theorem newformFE2_strong (M : ℕ) [NeZero M] (g : Newform M 2) (hχ : g.χ = 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ℂ) = Complex.I ^ (2 : ℤ) * g.frickeSign hχ ∧
      (ε : ℂ) = -g.frickeSign hχ ∧
      TauCeti.normalizedFrickeOperatorCusp 2 g.toCuspForm = g.frickeSign hχ • g.toCuspForm ∧
      ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
        (∀ s : ℂ, 2 < s.re →
          Λ s = (M : ℂ) ^ (s / 2) * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
            LSeries (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑g.toCuspForm)) s) ∧
        ∀ s : ℂ, Λ (2 - s) = ε * Λ s := by
  have hk : (0 : ℤ) < 2 := by decide
  have hD := CuspForm.differentiable_frickeCompletedL g.toCuspForm (M.toPNat (NeZero.pos M)) hk
  have hFE := g.frickeCompletedL_sub_eq hχ hk
  have hW := g.normalizedFrickeOperatorCusp_eq_frickeSign_smul hχ
  have hI : Complex.I ^ (2 : ℤ) = -1 := by
    rw [zpow_two, Complex.I_mul_I]
  rcases g.I_zpow_mul_frickeSign_eq_one_or_neg_one hχ with h | h
  · refine ⟨1, Or.inl rfl, by rw [h, Int.cast_one], ?_, hW, _, hD, frickeCompletedL_eq_LSeries M g,
      fun s => ?_⟩
    · rw [hI] at h
      linear_combination -h
    · have := hFE s
      rw [h, one_mul, Int.cast_ofNat] at this
      rw [Int.cast_one, one_mul]
      exact this
  · refine ⟨-1, Or.inr rfl, by rw [h, Int.cast_neg, Int.cast_one], ?_, hW, _, hD, frickeCompletedL_eq_LSeries M g,
      fun s => ?_⟩
    · rw [hI] at h
      rw [Int.cast_neg, Int.cast_one]
      linear_combination -h
    · have := hFE s
      rw [h, neg_one_mul, Int.cast_ofNat] at this
      rw [Int.cast_neg, Int.cast_one, neg_one_mul]
      exact this

/-- Functional equation of a weight-two newform with trivial character: there are a sign
`ε = ±1` and an entire `Λ` equal to `M ^ (s / 2) * (2π) ^ (-s) * Γ(s) * L(g, s)` on `2 < re s`
with `Λ (2 - s) = ε * Λ s`. -/
theorem newformFE2 : ∀ (M : ℕ) [NeZero M] (g : Newform M 2), g.χ = 1 →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      (∀ s : ℂ, 2 < s.re →
        Λ s = (M : ℂ) ^ (s / 2) * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
          LSeries (fun n => PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑g.toCuspForm)) s) ∧
      ∀ s : ℂ, Λ (2 - s) = ε * Λ s := by
  intro M _ g hχ
  obtain ⟨ε, hε, -, -, -, Λ, hD, hL, hFE⟩ := newformFE2_strong M g hχ
  exact ⟨ε, hε, Λ, hD, hL, hFE⟩

end ZInQ.Contrib.Ms7Mx.R17
