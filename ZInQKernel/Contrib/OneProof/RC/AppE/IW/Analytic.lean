import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic

/-!
# Holomorphic functions on `ℍ` form an integral domain

If `h` and `k` are holomorphic on `ℍ`, `h k = 0` and `k ≠ 0`, then `h = 0` (identity theorem on
the connected open set `ℍ`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane Filter Topology
open scoped Manifold

theorem eq_zero_of_mul_eq_zero {h k : ℍ → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) (hk0 : k ≠ 0) (hprod : ∀ z, h z * k z = 0) : h = 0 := by
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hk0
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hH := (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticOnNhd hU
  have hK := (UpperHalfPlane.mdifferentiable_iff.mp hk).analyticOnNhd hU
  have hconv : Convex ℝ U := convex_halfSpace_gt (Complex.imLm.isLinear) 0
  have hz₀U : (z₀ : ℂ) ∈ U := z₀.im_pos
  have hKz₀ : (k ∘ ofComplex) z₀ ≠ 0 := by simpa [Function.comp] using hz₀
  have hKne : ∀ᶠ w in 𝓝 (z₀ : ℂ), (k ∘ ofComplex) w ≠ 0 :=
    (hK _ hz₀U).continuousAt.eventually_ne hKz₀
  have hHzero : ∀ᶠ w in 𝓝 (z₀ : ℂ), (h ∘ ofComplex) w = 0 := by
    filter_upwards [hKne, hU.mem_nhds hz₀U] with w hw hwU
    have := hprod (ofComplex w)
    exact (mul_eq_zero.mp this).resolve_right hw
  have hfreq : ∃ᶠ w in 𝓝[≠] (z₀ : ℂ), (h ∘ ofComplex) w = 0 :=
    (hHzero.filter_mono nhdsWithin_le_nhds).frequently
  have heq := hH.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected hz₀U hfreq
  funext z
  have := heq z.im_pos
  simpa [Function.comp] using this

end ZInQ.Manuscript.RC.AppE.IW
