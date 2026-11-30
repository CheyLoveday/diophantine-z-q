/-
Copyright (c) 2026 Lucio Patone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in this directory.
-/
import ZInQKernel.Contrib.GaussFE.FunctionalEquation5

/-!
# The Fricke relation of the theta series of `C_d`, from the theta kernels

`ZInQKernel.Contrib.HeckeFE.Basic` proves the functional equation of `L(C_d, s)` from the
weight-two kernels `gaussTheta` on the shifted lattices `(a, b) + ℤ²`, their transformation law
`gaussTheta_one_div`, and the finite Fourier relation `CdFourier d`. This file uses the same three
ingredients one step earlier, before the Mellin transform: for a sequence `a` whose `n`-th term is
the sum of `c(α mod M) α` over the `α ∈ ℤ[i]` of norm `n`,

`∑ aₙ e^{−2πn/(2M²y)} = M y² (−i κ (1 + i)) ∑ aₙ e^{−2πny}`

whenever `c` satisfies the Fourier relation with constant `κ`. For the Hecke character of `C_d`
(`M = 4d`, `κ = 4d(1+i)(2/d)`) this is

`θ_d(1 / (32 d² y)) = 32 d² (2/d) y² θ_d(y)`,  `θ_d(y) = ∑ aₙ(C_d) e^{−2πny}`,

the transformation of the weight-two CM form under the Fricke involution on the imaginary axis.
No Mellin inversion and no growth estimate in vertical strips is needed.

* `latTheta`: the lattice sum `∑_α c(α mod M) α e^{−π N(α) t}`;
* `latTheta_eq_sum`: its decomposition into the kernels `gaussTheta` (as `twistedL_eq`);
* `sum_gaussThetaDual`, `fourier_latTheta`: the dual side (as `dual_eq`, `fourier_tsum_eq`);
* `latTheta_inv`: the transformation of `latTheta`;
* `tsum_exp_eq_latTheta`: grouping by the norm (as `LSeries_eq_twistedL`);
* `theta_fricke`: the statement for the coefficients `heckeCoeff d`.
-/

set_option autoImplicit false

open Complex Real Set Filter

namespace ZInQ.Contrib.HeckeCM

open ZInQ.Contrib.HeckeFE

/-- The lattice theta series `∑_{α ∈ ℤ[i]} c(α mod M) α e^{−π N(α) t}`. -/
noncomputable def latTheta (M : ℕ) (c : ZMod M × ZMod M → ℂ) (t : ℝ) : ℂ :=
  ∑' p : ℤ × ℤ, c ((p.1 : ZMod M), (p.2 : ZMod M)) * (gz 0 0 p * rexp (-π * gq 0 0 p * t))

theorem summable_latTheta (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {t : ℝ} (ht : 0 < t) :
    Summable fun p : ℤ × ℤ =>
      c ((p.1 : ZMod M), (p.2 : ZMod M)) * (gz 0 0 p * rexp (-π * gq 0 0 p * t)) := by
  set C := ∑ x, ‖c x‖
  refine Summable.of_norm_bounded (((hasSum_gaussTheta 0 0 ht).summable.norm).mul_left C)
    fun p => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun x => ‖c x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _))
    (norm_nonneg _)

/-- **Block decomposition** of the lattice theta series into the kernels `gaussTheta`. -/
theorem latTheta_eq_sum (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {t : ℝ} (ht : 0 < t) :
    latTheta M c t = ∑ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
      ((M : ℂ) * gaussTheta (((j.1 : ℝ) / M : ℝ)) (((j.2 : ℝ) / M : ℝ)) ((M : ℝ) ^ 2 * t)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hMt : 0 < (M : ℝ) ^ 2 * t := mul_pos (pow_pos hM 2) ht
  have hsum := summable_latTheta M c ht
  have h2 := (blockEquiv M).summable_iff.mpr hsum
  rw [latTheta, ← (blockEquiv M).tsum_eq]
  refine (h2.tsum_prod).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (hasSum_gaussTheta ((j.1 : ℝ) / M) ((j.2 : ℝ) / M) hMt).tsum_eq, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  simp only [Function.comp_apply]
  rw [gz_block, gq_block]
  have hc : c ((((blockEquiv M (j, q)).1 : ℤ) : ZMod M), (((blockEquiv M (j, q)).2 : ℤ) : ZMod M)) =
      c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) := by
    simp [blockEquiv_apply]
  have he : -π * ((M : ℝ) ^ 2 * gq ((j.1 : ℝ) / M) ((j.2 : ℝ) / M) q) * t =
      -π * gq ((j.1 : ℝ) / M) ((j.2 : ℝ) / M) q * ((M : ℝ) ^ 2 * t) := by ring
  rw [hc, he]
  ring

/-- The dual kernels, summed against `c`, as a lattice sum with the finite Fourier transform. -/
theorem sum_gaussThetaDual (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {x : ℝ} (hx : 0 < x) :
    ∑ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
      gaussThetaDual ((((j.1 : ℕ) : ℝ) / (M : ℝ) : ℝ)) ((((j.2 : ℕ) : ℝ) / (M : ℝ) : ℝ)) x =
    -I * ∑' p : ℤ × ℤ, fourierHat M c p * (gz 0 0 p * rexp (-π * gq 0 0 p * x)) := by
  have h := hasSum_sum (s := Finset.univ) fun (j : Fin M × Fin M) _ =>
    (hasSum_gaussThetaDual (((j.1 : ℕ) : ℝ) / (M : ℝ)) (((j.2 : ℕ) : ℝ) / (M : ℝ)) hx).mul_left
      (c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)))
  rw [← h.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [fourierHat, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Fourier relation at the level of the lattice sums. -/
theorem fourier_latTheta (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : FourierRel M c κ) (x : ℝ) :
    ∑' p : ℤ × ℤ, fourierHat M c p * (gz 0 0 p * rexp (-π * gq 0 0 p * x)) =
      κ * (1 + I) * latTheta M c (2 * x) := by
  set f := fun p : ℤ × ℤ => fourierHat M c p * (gz 0 0 p * rexp (-π * gq 0 0 p * x))
  have hsupp : Function.support f ⊆ Set.range mulOneAddI := by
    intro ν hν
    by_cases hpar : Odd (ν.1 + ν.2)
    · exact absurd (by simp [f, hF.2 ν hpar]) hν
    · rw [Int.not_odd_iff_even] at hpar
      obtain ⟨k, hk⟩ := hpar
      refine ⟨(k, k - ν.1), ?_⟩
      simp only [mulOneAddI]
      ext <;> simp; omega
  rw [← mulOneAddI_injective.tsum_eq hsupp, latTheta, ← tsum_mul_left]
  refine tsum_congr fun μ => ?_
  simp only [f, mulOneAddI]
  rw [hF.1 μ]
  have hz : gz 0 0 (μ.1 - μ.2, μ.1 + μ.2) = (1 + I) * gz 0 0 μ := by
    simp only [gz]; push_cast; ring_nf; rw [I_sq]; ring
  have hq : gq 0 0 (μ.1 - μ.2, μ.1 + μ.2) = 2 * gq 0 0 μ := by
    simp only [gq]; push_cast; ring
  have he : -π * (2 * gq 0 0 μ) * x = -π * gq 0 0 μ * (2 * x) := by ring
  rw [hz, hq, he]
  ring

/-- **Transformation of the lattice theta series** under the Fourier relation. -/
theorem latTheta_inv (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) {κ : ℂ}
    (hF : FourierRel M c κ) {x : ℝ} (hx : 0 < x) :
    latTheta M c (1 / ((M : ℝ) ^ 2 * x)) =
      (M : ℂ) * (x : ℂ) ^ 2 * (-I * (κ * (1 + I))) * latTheta M c (2 * x) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have ht : 0 < 1 / ((M : ℝ) ^ 2 * x) := by positivity
  have hmul : (M : ℝ) ^ 2 * (1 / ((M : ℝ) ^ 2 * x)) = 1 / x := by
    field_simp
  have hx2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by
    rw [Real.rpow_two]
    push_cast
    rfl
  rw [latTheta_eq_sum M c ht]
  have h1 : ∀ j : Fin M × Fin M, c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
      ((M : ℂ) * gaussTheta (((j.1 : ℝ) / M : ℝ)) (((j.2 : ℝ) / M : ℝ))
        ((M : ℝ) ^ 2 * (1 / ((M : ℝ) ^ 2 * x)))) =
      (M : ℂ) * (x : ℂ) ^ 2 * (c (((j.1 : ℤ) : ZMod M), ((j.2 : ℤ) : ZMod M)) *
        gaussThetaDual ((((j.1 : ℕ) : ℝ) / (M : ℝ) : ℝ)) ((((j.2 : ℕ) : ℝ) / (M : ℝ) : ℝ)) x) := by
    intro j
    rw [hmul, gaussTheta_one_div _ _ hx, hx2]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, sum_gaussThetaDual M c hx,
    fourier_latTheta M c hF x]
  ring

/-- **Grouping by the norm.** If `a 0 = 0` and `a n = Σ_{N(α) = n} c(α mod M) α` for `n ≠ 0`,
then `∑ aₙ e^{−2πny}` is the lattice theta series at `2y`. -/
theorem tsum_exp_eq_latTheta (M : ℕ) [NeZero M] (c : ZMod M × ZMod M → ℂ) (a : ℕ → ℂ)
    (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, n ≠ 0 →
      a n = ∑ p ∈ normFiber n, c ((p.1 : ZMod M), (p.2 : ZMod M)) * gz 0 0 p)
    {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, a n * (rexp (-(2 * π * n) * y) : ℂ) = latTheta M c (2 * y) := by
  set T := fun p : ℤ × ℤ =>
    c ((p.1 : ZMod M), (p.2 : ZMod M)) * (gz 0 0 p * rexp (-π * gq 0 0 p * (2 * y)))
  have hT : HasSum T (latTheta M c (2 * y)) := (summable_latTheta M c (by positivity)).hasSum
  set g : ℤ × ℤ → ℕ := fun p => (p.1 ^ 2 + p.2 ^ 2).toNat
  have hfib := hT.tsum_fiberwise g
  refine HasSum.tsum_eq (hfib.congr_fun fun n => ?_)
  symm
  have hset : g ⁻¹' {n} = ↑(normFiber n) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_normFiber, g]
    have : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    omega
  rw [hset, Finset.tsum_subtype' (normFiber n) T]
  have hq : ∀ p ∈ normFiber n, gq 0 0 p = (n : ℝ) := by
    intro p hp
    have h := mem_normFiber.mp hp
    simp only [gq, add_zero]
    exact_mod_cast h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ha0, zero_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := mem_normFiber.mp hp
    push_cast at h
    have h1 : p.1 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    have h2 : p.2 = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    simp [T, gz, h1, h2]
  · rw [ha n hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have he : -π * (n : ℝ) * (2 * y) = -(2 * π * n) * y := by ring
    simp only [T, hq p hp, he]
    ring

/-- **The Fricke relation for the theta series of `L(ψ_d, s)`**: if `a n = heckeCoeff d n` for
`n ≠ 0`, `a 0 = 0`, and the finite Fourier identity `CdFourier d` holds, then
`θ(1 / (32 d² y)) = 32 d² (2/d) y² θ(y)` for `θ(y) = ∑ aₙ e^{−2πny}`. -/
theorem theta_fricke {d : ℕ} (hd : d ≠ 0) (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, n ≠ 0 → a n = heckeCoeff d n) (hFo : CdFourier d) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, a n * (rexp (-(2 * π * n) * (1 / (32 * (d : ℝ) ^ 2 * y))) : ℂ) =
      32 * (d : ℂ) ^ 2 * (jacobiSym 2 d : ℂ) * (y : ℂ) ^ 2 *
        ∑' n : ℕ, a n * (rexp (-(2 * π * n) * y) : ℂ) := by
  have : NeZero d := ⟨hd⟩
  have : NeZero (4 * d) := ⟨by omega⟩
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  set c : ZMod (4 * d) × ZMod (4 * d) → ℂ := fun x => (1 / 4) * cdChar d x
  have hF : FourierRel (4 * d) c (4 * d * (1 + I) * (jacobiSym 2 d : ℂ)) :=
    fourierRel_const_mul hFo (1 / 4)
  have hac : ∀ n : ℕ, n ≠ 0 →
      a n = ∑ p ∈ normFiber n, c ((p.1 : ZMod (4 * d)), (p.2 : ZMod (4 * d))) * gz 0 0 p := by
    intro n hn
    rw [ha n hn, heckeCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, cdChar_intCast]
    ring
  have hy' : 0 < 1 / (32 * (d : ℝ) ^ 2 * y) := by positivity
  rw [tsum_exp_eq_latTheta (4 * d) c a ha0 hac hy', tsum_exp_eq_latTheta (4 * d) c a ha0 hac hy]
  have harg : 2 * (1 / (32 * (d : ℝ) ^ 2 * y)) = 1 / (((4 * d : ℕ) : ℝ) ^ 2 * y) := by
    push_cast
    field_simp
    ring
  rw [harg, latTheta_inv (4 * d) c hF hy]
  push_cast
  linear_combination (-(16 * (d : ℂ) ^ 2 * (y : ℂ) ^ 2 * (jacobiSym 2 d : ℂ) *
    latTheta (4 * d) c (2 * y)) * (I + 2)) * Complex.I_sq

end ZInQ.Contrib.HeckeCM
