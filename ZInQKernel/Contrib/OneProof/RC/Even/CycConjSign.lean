import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-!
# Theorem 5.3, Lane RC11-even: complex conjugation on cyclotomic fields and the sign of `χ_h`

For a cyclotomic field `L = ℚ(ζ_m)` and any embedding `ι : L → ℂ`, an automorphism `σ` with
`σ ζ = ζ⁻¹` is complex conjugation through `ι` (`comp_eq_conj_of_inv`, PROVED: roots of unity have
absolute value one). Consequently, if `s ∈ L` with `s² = h ≠ 0` and `σ s = c • s`, then
`c = sign h` (`smul_eq_sign_of_inv`, PROVED): `ι s` is real when `h > 0` and purely imaginary when
`h < 0`. This gives `χ_h(−1) = sign h` for the quadratic character of `ℚ(√h)`.
-/

namespace ZInQ.Manuscript.RC.Even.CycSign

/-- If `z² = h` with `h > 0` real, `z` is real (PROVED). -/
theorem im_eq_zero_of_sq_eq_pos {z : ℂ} {h : ℝ} (hz : z ^ 2 = (h : ℂ)) (hpos : 0 < h) :
    z.im = 0 := by
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
  rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h0 | h0
  · exfalso
    rw [h0] at hre
    nlinarith [mul_self_nonneg z.im]
  · exact h0

/-- If `z² = h` with `h < 0` real, `z` is purely imaginary (PROVED). -/
theorem re_eq_zero_of_sq_eq_neg {z : ℂ} {h : ℝ} (hz : z ^ 2 = (h : ℂ)) (hneg : h < 0) :
    z.re = 0 := by
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
  rcases mul_eq_zero.mp (by linarith : z.re * z.im = 0) with h0 | h0
  · exact h0
  · exfalso
    rw [h0] at hre
    nlinarith [mul_self_nonneg z.re]

/-- A root of unity in `ℂ` has conjugate equal to its inverse (PROVED). -/
theorem conj_eq_inv_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have hn : ‖z‖ = 1 := by
    have := congrArg (‖·‖) hz
    simp only [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hm).mp this
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hn
    exact zero_ne_one hn
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- **An automorphism inverting `ζ` is complex conjugation through any embedding** (PROVED). -/
theorem comp_eq_conj_of_inv {m : ℕ} [NeZero m] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {m} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (σ : L →ₐ[ℚ] L)
    (hσ : σ ζ = ζ⁻¹) (ι : L →ₐ[ℚ] ℂ) :
    ι.comp σ = (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp ι := by
  apply (hζ.powerBasis ℚ).algHom_ext
  simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, hσ, map_inv₀,
    AlgHom.restrictScalars_apply]
  change (ι ζ)⁻¹ = starRingEnd ℂ (ι ζ)
  rw [conj_eq_inv_of_pow_eq_one (NeZero.ne m)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])]

/-- **The sign of `χ_h(σ_{−1})`** (PROVED): if `σ ζ = ζ⁻¹`, `s² = h ≠ 0` and `σ s = c • s`, then
`c = 1` for `h > 0` and `c = −1` for `h < 0`. -/
theorem smul_eq_sign_of_inv {m : ℕ} [NeZero m] {L : Type*} [Field L] [Algebra ℚ L]
    [IsCyclotomicExtension {m} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (σ : L →ₐ[ℚ] L)
    (hσ : σ ζ = ζ⁻¹) (ι : L →ₐ[ℚ] ℂ) {s : L} (hs : s ≠ 0) {h : ℚ} (hh : h ≠ 0)
    (hs2 : s ^ 2 = algebraMap ℚ L h) {c : ℚ} (hc : σ s = c • s) :
    c = if 0 < h then 1 else -1 := by
  have hconj : ι (σ s) = starRingEnd ℂ (ι s) := by
    have := congrArg (fun f : L →ₐ[ℚ] ℂ => f s) (comp_eq_conj_of_inv hζ σ hσ ι)
    simpa using this
  have hιs : ι s ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff ι ι.toRingHom.injective]
    exact hs
  have hsq : ι s ^ 2 = ((h : ℝ) : ℂ) := by
    rw [← map_pow, hs2, AlgHom.commutes]
    simp
  have hcs : starRingEnd ℂ (ι s) = (c : ℂ) * ι s := by
    rw [← hconj, hc, map_rat_smul, Rat.smul_def]
  split_ifs with hpos
  · have him : (ι s).im = 0 := im_eq_zero_of_sq_eq_pos hsq (by exact_mod_cast hpos)
    have hfix : starRingEnd ℂ (ι s) = ι s := Complex.conj_eq_iff_im.mpr him
    rw [hfix] at hcs
    have h1 : ((c : ℂ) - 1) * ι s = 0 := by linear_combination (-1 : ℂ) * hcs
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact_mod_cast sub_eq_zero.mp h2
    · exact absurd h2 hιs
  · have hneg : h < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh
    have hre : (ι s).re = 0 := re_eq_zero_of_sq_eq_neg hsq (by exact_mod_cast hneg)
    have hfix : starRingEnd ℂ (ι s) = -ι s := by
      apply Complex.ext <;> simp [hre]
    rw [hfix] at hcs
    have h1 : ((c : ℂ) + 1) * ι s = 0 := by linear_combination (-1 : ℂ) * hcs
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have : (c : ℂ) = -1 := by linear_combination h2
      exact_mod_cast this
    · exact absurd h2 hιs

end ZInQ.Manuscript.RC.Even.CycSign
