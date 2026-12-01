import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.ThetaJacobi
import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.UnaryDefs

/-!
# The torsion-point derivatives `θ'(u/r, 2z)` under `Γ₀(4r²)`

From the Jacobi law (`JLaw`) at `γ = [a b; c d]` with `4r² ∣ c`, differentiating in `w` at
`w₀ = (u/r)(cz+d)` and using the elliptic shift `w₀ = ud/r + λ·2z` (`λ = uc/(2r) ∈ ℤ`), the
terms in `θ` cancel and the remaining phase is `e^{-2πi k u² d} = 1` (`c = 4r²k`):

`θ'(u/r, 2γz) = (cz+d) · C · θ'(ud/r, 2z)`      (`phiU_transform`),

and summing against `ψ⁻¹(u)` for a character `ψ` modulo `r`:

`∑_u ψ⁻¹(u) θ'(u/r, 2γz) = (cz+d) · C · ψ(d) · ∑_u ψ⁻¹(u) θ'(u/r, 2z)`   (`sum_phiU_transform`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open Complex
open scoped UpperHalfPlane MatrixGroups
open ZInQ.Contrib.OneProof.Ms3HalfWeight (autDen)
open ZInQ.Contrib.OneProof.Ms7Mx.R2 (det_entries)

/-! ## Elliptic shifts -/

theorem jacobiTheta₂_add_int_mul (n : ℤ) (x τ : ℂ) :
    jacobiTheta₂ (x + n * τ) τ =
      cexp (-Real.pi * I * ((n : ℂ) ^ 2 * τ + 2 * n * x)) * jacobiTheta₂ x τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((k : ℤ) : ℂ) * τ) + τ by push_cast; ring,
      jacobiTheta₂_add_left', ih, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  | pred k ih =>
    have h := jacobiTheta₂_add_left' (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
    rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ + τ = x + ((-(k : ℤ) : ℤ) : ℂ) * τ by push_cast; ring,
      ih] at h
    set B := -Real.pi * I * (τ + 2 * (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ)) with hB
    calc jacobiTheta₂ (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
        = cexp (-B) * (cexp B * jacobiTheta₂ (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = _ := by
          rw [← h, ← mul_assoc, ← Complex.exp_add]
          congr 2
          rw [hB]
          push_cast
          ring

theorem jacobiTheta₂'_add_int_mul (n : ℤ) (x τ : ℂ) :
    jacobiTheta₂' (x + n * τ) τ =
      cexp (-Real.pi * I * ((n : ℂ) ^ 2 * τ + 2 * n * x)) *
        (jacobiTheta₂' x τ - 2 * Real.pi * I * n * jacobiTheta₂ x τ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) * τ = (x + ((k : ℤ) : ℂ) * τ) + τ by push_cast; ring,
      jacobiTheta₂'_add_left', ih, jacobiTheta₂_add_int_mul]
    have e : cexp (-Real.pi * I * (τ + 2 * (x + ((k : ℤ) : ℂ) * τ))) *
        cexp (-Real.pi * I * (((k : ℤ) : ℂ) ^ 2 * τ + 2 * ((k : ℤ) : ℂ) * x)) =
        cexp (-Real.pi * I * ((((k : ℤ) + 1 : ℤ) : ℂ) ^ 2 * τ + 2 * (((k : ℤ) + 1 : ℤ) : ℂ) * x)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e]
    push_cast
    ring
  | pred k ih =>
    have h := jacobiTheta₂'_add_left' (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ) τ
    rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ + τ = x + ((-(k : ℤ) : ℤ) : ℂ) * τ by push_cast; ring,
      ih, jacobiTheta₂_add_int_mul] at h
    set B := -Real.pi * I * (τ + 2 * (x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ)) with hB
    have e : cexp (-B) * cexp (-Real.pi * I * (((-(k : ℤ) : ℤ) : ℂ) ^ 2 * τ +
        2 * ((-(k : ℤ) : ℤ) : ℂ) * x)) =
        cexp (-Real.pi * I * (((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * τ +
          2 * ((-(k : ℤ) - 1 : ℤ) : ℂ) * x)) := by
      rw [← Complex.exp_add]; congr 1; rw [hB]; push_cast; ring
    have hBB : cexp (-B) * cexp B = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    -- `h : E_k (θ' - 2πi(-k)θ) = e^B (θ'(y) - 2πi θ(y))`, `y = x - (k+1)τ`
    set y := x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * τ with hy
    have hθy : jacobiTheta₂ y τ = cexp (-Real.pi * I * (((-(k : ℤ) - 1 : ℤ) : ℂ) ^ 2 * τ +
        2 * ((-(k : ℤ) - 1 : ℤ) : ℂ) * x)) * jacobiTheta₂ x τ := jacobiTheta₂_add_int_mul _ x τ
    have h' : jacobiTheta₂' y τ = cexp (-B) * (cexp (-Real.pi * I * (((-(k : ℤ) : ℤ) : ℂ) ^ 2 * τ +
        2 * ((-(k : ℤ) : ℤ) : ℂ) * x)) * (jacobiTheta₂' x τ - 2 * Real.pi * I *
          ((-(k : ℤ) : ℤ) : ℂ) * jacobiTheta₂ x τ)) + 2 * Real.pi * I * jacobiTheta₂ y τ := by
      rw [← hθy] at h
      rw [h, ← mul_assoc, hBB]; ring
    rw [h', hθy, ← mul_assoc, e]
    push_cast
    ring

theorem jacobiTheta₂'_add_int (n : ℤ) (x τ : ℂ) : jacobiTheta₂' (x + n) τ = jacobiTheta₂' x τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) = (x + ((k : ℤ) : ℂ)) + 1 by push_cast; ring,
      jacobiTheta₂'_add_left, ih]
  | pred k ih =>
    rw [← ih, show x + ((-(k : ℤ) : ℤ) : ℂ) = (x + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 by push_cast; ring,
      jacobiTheta₂'_add_left]

/-! ## Differentiating the Jacobi law -/

theorem im_two_mul_pos (z : ℍ) : 0 < (2 * (z : ℂ)).im := by simp [z.im_pos]

theorem deriv_law (γ : SL(2, ℤ)) (z : ℍ) (C : ℂ)
    (hC : ∀ w : ℂ, jacobiTheta₂ (w / autDen γ z) (2 * ((γ • z : ℍ) : ℂ)) =
      C * jexp γ z w * jacobiTheta₂ w (2 * z)) (w₀ : ℂ) :
    jacobiTheta₂' (w₀ / autDen γ z) (2 * ((γ • z : ℍ) : ℂ)) =
      autDen γ z * C * jexp γ z w₀ *
        (Real.pi * I * (γ 1 0 : ℂ) * w₀ / autDen γ z * jacobiTheta₂ w₀ (2 * z) +
          jacobiTheta₂' w₀ (2 * z)) := by
  set D := autDen γ z with hDdef
  have hD : D ≠ 0 := autDen_ne_zero γ z
  have hL : HasDerivAt (fun w => jacobiTheta₂ (w / D) (2 * ((γ • z : ℍ) : ℂ)))
      (jacobiTheta₂' (w₀ / D) (2 * ((γ • z : ℍ) : ℂ)) * (1 / D)) w₀ := by
    have h1 := hasDerivAt_jacobiTheta₂_fst (w₀ / D) (im_two_mul_pos (γ • z))
    have h2 : HasDerivAt (fun w : ℂ => w / D) (1 / D) w₀ := (hasDerivAt_id w₀).div_const D
    exact h1.comp w₀ h2
  have hg : HasDerivAt (fun w : ℂ => Real.pi * I * (γ 1 0 : ℂ) * w ^ 2 / (2 * D))
      (Real.pi * I * (γ 1 0 : ℂ) * w₀ / D) w₀ := by
    have := ((hasDerivAt_pow 2 w₀).const_mul (Real.pi * I * (γ 1 0 : ℂ))).div_const (2 * D)
    convert this using 1
    field_simp
    push_cast
    ring
  have hE : HasDerivAt (jexp γ z) (jexp γ z w₀ * (Real.pi * I * (γ 1 0 : ℂ) * w₀ / D)) w₀ := by
    have := hg.cexp
    unfold jexp
    exact this
  have hR : HasDerivAt (fun w => C * jexp γ z w * jacobiTheta₂ w (2 * z))
      (C * (jexp γ z w₀ * (Real.pi * I * (γ 1 0 : ℂ) * w₀ / D) * jacobiTheta₂ w₀ (2 * z) +
        jexp γ z w₀ * jacobiTheta₂' w₀ (2 * z))) w₀ := by
    have h3 := hasDerivAt_jacobiTheta₂_fst w₀ (im_two_mul_pos z)
    have := (hE.mul h3).const_mul C
    convert this using 1
    · funext w; simp only [Pi.mul_apply]; ring
  have hfun : (fun w => jacobiTheta₂ (w / D) (2 * ((γ • z : ℍ) : ℂ))) =
      (fun w => C * jexp γ z w * jacobiTheta₂ w (2 * z)) := funext hC
  rw [hfun] at hL
  have hu := hL.unique hR
  have : jacobiTheta₂' (w₀ / D) (2 * ((γ • z : ℍ) : ℂ)) =
      D * (jacobiTheta₂' (w₀ / D) (2 * ((γ • z : ℍ) : ℂ)) * (1 / D)) := by
    field_simp
  rw [this, hu]
  ring

/-! ## The transformation of `θ'(u/r, 2z)` -/

theorem phiU_transform (r : ℕ) [NeZero r] (γ : SL(2, ℤ)) (hc : 4 * (r : ℤ) ^ 2 ∣ γ 1 0)
    (u : ℤ) (z : ℍ) (C : ℂ)
    (hC : ∀ w : ℂ, jacobiTheta₂ (w / autDen γ z) (2 * ((γ • z : ℍ) : ℂ)) =
      C * jexp γ z w * jacobiTheta₂ w (2 * z)) :
    phiU r u (γ • z) = autDen γ z * C * phiU r (u * γ 1 1) z := by
  obtain ⟨k, hk⟩ := hc
  set D := autDen γ z with hDdef
  have hD : D ≠ 0 := autDen_ne_zero γ z
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  set τ : ℂ := 2 * (z : ℂ) with hτ
  set w₀ : ℂ := (u : ℂ) / r * D with hw₀
  have hdl := deriv_law γ z C hC w₀
  have hq : w₀ / D = (u : ℂ) / r := by rw [hw₀]; field_simp
  rw [hq] at hdl
  unfold phiU
  rw [hdl]
  -- the elliptic shift `w₀ = ud/r + λ τ`
  set lam : ℤ := 2 * r * k * u with hlam
  set μ : ℂ := ((u * γ 1 1 : ℤ) : ℂ) / r with hμ
  have hw : w₀ = μ + (lam : ℂ) * τ := by
    rw [hw₀, hμ, hlam, hτ, hDdef]
    unfold autDen
    rw [hk]
    field_simp
    push_cast
    ring
  rw [hw, jacobiTheta₂_add_int_mul, jacobiTheta₂'_add_int_mul]
  have hcoef : Real.pi * I * (γ 1 0 : ℂ) * (μ + (lam : ℂ) * τ) / D = 2 * Real.pi * I * lam := by
    rw [← hw, hw₀, hk, hlam]
    field_simp
    push_cast
    ring
  rw [hcoef]
  have hphase : jexp γ z (μ + (lam : ℂ) * τ) *
      cexp (-Real.pi * I * ((lam : ℂ) ^ 2 * τ + 2 * lam * μ)) = 1 := by
    unfold jexp
    rw [← Complex.exp_add]
    have : Real.pi * I * (γ 1 0 : ℂ) * (μ + (lam : ℂ) * τ) ^ 2 / (2 * autDen γ z) +
        -Real.pi * I * ((lam : ℂ) ^ 2 * τ + 2 * lam * μ) =
        ((-(k * u ^ 2 * γ 1 1) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [← hw, hw₀, ← hDdef, hk, hlam, hμ, hτ, hDdef]
      unfold autDen
      rw [hk]
      field_simp
      push_cast
      ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  calc D * C * jexp γ z (μ + (lam : ℂ) * τ) *
        (2 * Real.pi * I * lam *
            (cexp (-Real.pi * I * ((lam : ℂ) ^ 2 * τ + 2 * lam * μ)) * jacobiTheta₂ μ τ) +
          cexp (-Real.pi * I * ((lam : ℂ) ^ 2 * τ + 2 * lam * μ)) *
            (jacobiTheta₂' μ τ - 2 * Real.pi * I * lam * jacobiTheta₂ μ τ))
      = D * C * (jexp γ z (μ + (lam : ℂ) * τ) *
          cexp (-Real.pi * I * ((lam : ℂ) ^ 2 * τ + 2 * lam * μ))) * jacobiTheta₂' μ τ := by ring
    _ = D * C * jacobiTheta₂' μ τ := by rw [hphase, mul_one]

end ZInQ.Contrib.OneProof.Ms7Mx.R7
