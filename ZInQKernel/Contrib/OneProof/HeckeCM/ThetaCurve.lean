/-
Copyright (c) 2026 Lucio Patone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in this directory.
-/
import ZInQKernel.Contrib.OneProof.HeckeCM.ThetaKernel
import ZInQKernel.Contrib.OneProof.HeckeCM.ThetaSeries
import ZInQKernel.Contrib.OneProof.HeckeCM.TwistCoeff

/-!
# The theta series of `y² = x³ − 25x`

Let `aₙ` be the coefficients of the Mathlib L-series of `C_5 : y² = x³ − 25x` and
`θ(y) = ∑ aₙ e^{−2π n y}`. Then

`θ(y) = −N⁻¹ · y⁻² · θ(1 / (N y))`,  `N = 32 · 5²`.

The relation comes from `ZInQ.Contrib.HeckeCM.theta_fricke` (the theta kernels of
`ZInQKernel.Contrib.HeckeFE.Basic`), Deuring's identity `deuringCd_of_gaussPointCount` and the
Fourier identity `cdFourier_of_oddGauss`, all at `d = 5`.
-/

set_option autoImplicit false

noncomputable section

namespace CMPoints

open ZInQ.Contrib.HeckeFE

lemma curve_eq {x y : ℚ} (h : x = y) :
    (⟨0, 0, 0, -x ^ 2, 0⟩ : WeierstrassCurve ℚ) = curveD ℚ y := by
  rw [h]
  rfl

/-- `F` is an entire continuation of the Mathlib L-series of `E`, starting from the half-plane
`Re s > 3/2` (the same condition as `ZInQ.Literature.IsLContinuation`). -/
def IsEntireContinuation (E : WeierstrassCurve ℚ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s

/-- The coefficients of the Mathlib L-series of `y² = x³ − d²x`, as complex numbers. -/
def curveCoeff (d : ℕ) (n : ℕ) : ℂ :=
  (((⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction n : ℤ) : ℂ)

/-- `θ_d(y) = ∑ aₙ e^{−2π n y}`. -/
def thetaCurve (d : ℕ) (y : ℝ) : ℂ := thetaSeries (curveCoeff d) y

lemma curveCoeff_eq {d : ℕ} (hodd : d % 2 = 1) (hsq : Squarefree d) (n : ℕ) :
    curveCoeff d n = ((cmCoeffTw (d : ℤ) n : ℤ) : ℂ) := by
  have hoddZ : Odd (d : ℤ) := by exact_mod_cast Nat.odd_iff.2 hodd
  have hsqZ : Squarefree (d : ℤ) := Int.squarefree_natCast.2 hsq
  rw [curveCoeff, curve_eq (Int.cast_natCast d).symm,
    LFunction_curveD_eq_cmCoeffTw_of_odd_squarefree hoddZ hsqZ n]

lemma curveCoeff_zero {d : ℕ} (hodd : d % 2 = 1) (hsq : Squarefree d) : curveCoeff d 0 = 0 := by
  rw [curveCoeff_eq hodd hsq, cmCoeffTw_eq_gCoeff, gCoeff_zero, Int.cast_zero]

lemma LSeries_curveCoeff (d : ℕ) (s : ℂ) :
    LSeries (curveCoeff d) s = (⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s :=
  rfl

/-- `∑ ‖aₙ‖ / n^c < ∞` for `c > 3/2`. -/
lemma summable_curveCoeff {d : ℕ} (hodd : d % 2 = 1) (hsq : Squarefree d) {c : ℝ}
    (hc : 3 / 2 < c) : Summable fun n : ℕ => ‖curveCoeff d n‖ / (n : ℝ) ^ c := by
  have h := (lseriesSummable_gCoeff (B := fun p : ℕ => (p : ℤ) ∣ 2 * (d : ℤ))
    (a := fun p => jacobiSym (d : ℤ) p * cmPrime p) (twCoeff_sq_le _) (s := (c : ℂ))
    (by simpa using hc)).norm
  refine h.congr fun n => ?_
  rw [LSeries.norm_term_eq, curveCoeff_eq hodd hsq, cmCoeffTw_eq_gCoeff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gCoeff_zero]
  · rw [if_neg hn.ne']
    simp

/-- The coefficients of `C_5` are those of the Hecke character `ψ_5` (Deuring's identity). -/
lemma curveCoeff_five_eq_heckeCoeff {n : ℕ} (hn : n ≠ 0) : curveCoeff 5 n = heckeCoeff 5 n := by
  have hodd : Odd 5 := by decide
  have hsq : Squarefree 5 := Nat.prime_five.squarefree
  have hD := deuringCd_of_gaussPointCount (d := 5) (by norm_num) hsq
    ZInQ.Contrib.GaussFE.gaussPointCount
  rw [← hD n hn, cdCoeff_eq_LFunction hodd hsq hn]
  rfl

/-- **The theta relation for `C_5`.** -/
theorem thetaCurve_five_inversion {y : ℝ} (hy : 0 < y) :
    thetaSeries (curveCoeff 5) y =
      (-1 : ℂ) * ((32 * ((5 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * ((y : ℂ) ^ 2)⁻¹ *
        thetaSeries (curveCoeff 5) (1 / (32 * ((5 : ℕ) : ℝ) ^ 2 * y)) := by
  have hodd : (5 : ℕ) % 2 = 1 := by norm_num
  have hsq : Squarefree 5 := Nat.prime_five.squarefree
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hFo : CdFourier 5 := cdFourier_of_oddGauss (by norm_num) (oddGauss_prime (p := 5) (by norm_num))
  have h := ZInQ.Contrib.HeckeCM.theta_fricke (d := 5) (by norm_num) (curveCoeff 5)
    (curveCoeff_zero hodd hsq) (fun n hn => curveCoeff_five_eq_heckeCoeff hn) hFo hy
  have hJ : (jacobiSym 2 5 : ℂ) = -1 := by
    rw [jacobiSym_two_of_mod_eight (d := 5) (by norm_num)]
    norm_num
  rw [hJ] at h
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  unfold thetaSeries
  rw [h]
  set S := ∑' n : ℕ, curveCoeff 5 n * (Real.exp (-(2 * Real.pi * n) * y) : ℂ) with hS
  have hN : ((32 * ((5 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = 32 * ((5 : ℕ) : ℂ) ^ 2 := by
    push_cast
    ring
  have h5 : (32 * ((5 : ℕ) : ℂ) ^ 2) ≠ 0 := by norm_num
  have hy2 : (y : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hyC
  have key : S = (-1 : ℂ) * (32 * ((5 : ℕ) : ℂ) ^ 2)⁻¹ * ((y : ℂ) ^ 2)⁻¹ *
      (32 * ((5 : ℕ) : ℂ) ^ 2 * -1 * (y : ℂ) ^ 2 * S) := by
    field_simp
  rw [hN]
  exact key

end CMPoints
