import Mathlib

/-!
# The bound `h_F(A) ≥ -(3/2) g` from de Jong–Shokrieh (1.7) and Bost's Zarhin step: the arithmetic

An additive, Mathlib-only file for the row `gaudronRemondDuke163Bost`. It proves the arithmetic
that turns two printed inputs into the row's bound, with every height a real variable:

* R. de Jong and F. Shokrieh, Compositio Math. 158 (2022), §1.3, (1.7), p. 4: for a principally
  polarized abelian variety `(B, λ)` of positive dimension `n` with semistable reduction over a
  number field `k`,
  `h_F(B) ≥ -κ₀ n + (2/[k:ℚ]) (Σ_{v finite} I(B_v, λ_v) log Nv + Σ_{v | ∞} I(B_v, λ_v))`,
  where `κ₀ = log(π √2)` (p. 2), the archimedean `I` are positive (p. 2) and the finite `I` are
  nonnegative (p. 3). Here `h_F` is Faltings' original normalization ((12.1), p. 24, and
  Remark 12.1), the normalization of the row's height. The correction term is a real `L ≥ 0`.
* J.-B. Bost, Séminaire Bourbaki, exposé 795: Bost's height of an abelian variety `A` of
  dimension `g` is `h_F(A) + (g/2) log π` (his metric (2.4), p. 118); heights add on products
  ((2.7), p. 119); and on p. 155, `Z(A) = A⁴ × Â⁴` is principally polarized with
  `h(A) = (1/8) h(Z(A))`, by (2.7) and the invariance of the height under duality
  (M. Raynaud, Astérisque 127 (1985), Cor. 2.1.3, p. 207).

**The arithmetic.** In Faltings' normalization the shifts `(g/2) log π` and `(8g/2) log π` cancel,
so `h_F(Z(A)) = 8 h_F(A)` (`zarhinHeight_of_bost`). De Jong–Shokrieh at `B = Z(A)` and `n = 8g`,
with `L ≥ 0` dropped, gives `8 h_F(A) ≥ -8g log(π √2)`, so
`h_F(A) ≥ -g log(π √2) = -(g/2) log(2π²)` (`djsBostLowerFaltings`). Then `(1/2) log(2π²) < 3/2`
gives `h_F(A) ≥ -(3/2) g` (`djsBostLower`), the pointwise conclusion of
`ZInQ.HeightModelM.GaudronRemondSec9LowerGR1Weak`. The numerical bound enters as the hypothesis
`hnum`, which the fold discharges with `ZInQ.BostGR9.half_log_two_pi_sq_lt`; so this file needs
only Mathlib and proves nothing twice.

Nothing here refers to the tree's abelian varieties or heights.

No `sorry`, no `axiom`, no code that runs at build time.
-/

namespace ZInQ.HeightModelM

/-- `log(π √2) = (1/2) log(2π²)`: de Jong–Shokrieh's `κ₀` (p. 2) in the form of
`ZInQ.BostGR9.half_log_two_pi_sq_lt`. -/
private theorem log_pi_mul_sqrt_two :
    Real.log (Real.pi * √2) = 1 / 2 * Real.log (2 * Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [Real.log_mul hpi.ne' hs.ne', Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.log_mul (by norm_num) (pow_pos hpi 2).ne', Real.log_pow]
  push_cast
  ring

/-- **Zarhin's trick in Faltings' normalization** (J.-B. Bost, Séminaire Bourbaki, exposé 795:
(2.4), p. 118, and p. 155, which uses (2.7), p. 119, and M. Raynaud, Astérisque 127 (1985),
Cor. 2.1.3, p. 207). Let `g` be a natural number (the dimension of `A`) and `hA`, `hZA`,
`hBostA`, `hBostZ` real numbers: the heights of `A` and of `Z(A) = A⁴ × Â⁴` (of dimension `8g`)
in Faltings' original normalization and in Bost's. If
* `hBA : hBostA = hA + (g / 2) log π` and `hBZ : hBostZ = hZA + (8g / 2) log π` (Bost's metric
  (2.4), p. 118, for `A` and for `Z(A)`), and
* `hBost : hBostA = (1/8) hBostZ` (p. 155),

then `hZA = 8 hA`: the shift is linear in the dimension, so it cancels. -/
theorem zarhinHeight_of_bost (g : ℕ) (hA hZA hBostA hBostZ : ℝ)
    (hBA : hBostA = hA + (g : ℝ) / 2 * Real.log Real.pi)
    (hBZ : hBostZ = hZA + 8 * (g : ℝ) / 2 * Real.log Real.pi)
    (hBost : hBostA = 1 / 8 * hBostZ) : hZA = 8 * hA := by
  linarith

/-- **de Jong–Shokrieh (1.7) through Bost's Zarhin step: `h_F(A) ≥ -(g/2) log(2π²)`.** Let `g`
be a natural number (the dimension of `A`) and `hA`, `hZA`, `hBostA`, `hBostZ`, `κ₀`, `L` real
numbers such that
* `hBA`, `hBZ`, `hBost` hold as in `zarhinHeight_of_bost` (J.-B. Bost, Séminaire Bourbaki,
  exposé 795, (2.4), p. 118, and p. 155, with (2.7), p. 119, and M. Raynaud, Astérisque 127
  (1985), Cor. 2.1.3, p. 207), for the heights `hA`, `hZA` of `A` and `Z(A) = A⁴ × Â⁴` in
  Faltings' original normalization and `hBostA`, `hBostZ` in Bost's;
* `hκ₀ : κ₀ = log(π √2)` (R. de Jong and F. Shokrieh, Compositio Math. 158 (2022), p. 2);
* `hL : 0 ≤ L`, for the correction term
  `L = (2/[k:ℚ]) (Σ_{v finite} I(Z(A)_v, λ_v) log Nv + Σ_{v | ∞} I(Z(A)_v, λ_v))`, nonnegative
  by pp. 2–3 of de Jong–Shokrieh;
* `hdJS : -(κ₀ · 8g) + L ≤ hZA`: de Jong–Shokrieh (1.7), §1.3, p. 4, in Faltings' original
  normalization ((12.1), p. 24), for the principally polarized `Z(A)` of dimension `8g`.

Then `-((g / 2) log(2π²)) ≤ hA`, that is, `h_F(A) ≥ -g log(π √2)`. -/
theorem djsBostLowerFaltings (g : ℕ) (hA hZA hBostA hBostZ κ₀ L : ℝ)
    (hBA : hBostA = hA + (g : ℝ) / 2 * Real.log Real.pi)
    (hBZ : hBostZ = hZA + 8 * (g : ℝ) / 2 * Real.log Real.pi)
    (hBost : hBostA = 1 / 8 * hBostZ)
    (hκ₀ : κ₀ = Real.log (Real.pi * √2)) (hL : 0 ≤ L)
    (hdJS : -(κ₀ * (8 * (g : ℝ))) + L ≤ hZA) :
    -((g : ℝ) / 2 * Real.log (2 * Real.pi ^ 2)) ≤ hA := by
  have hZ := zarhinHeight_of_bost g hA hZA hBostA hBostZ hBA hBZ hBost
  rw [hκ₀, log_pi_mul_sqrt_two, hZ] at hdJS
  linarith

/-- **The row's bound `h_F(A) ≥ -(3/2) g`** from de Jong–Shokrieh (1.7) (Compositio Math. 158
(2022), §1.3, p. 4) and Bost's Zarhin step (Séminaire Bourbaki, exposé 795, p. 155). Under the
hypotheses `hBA`, `hBZ`, `hBost`, `hκ₀`, `hL`, `hdJS` of `djsBostLowerFaltings`, and
`hnum : (1/2) log(2π²) < 3/2` (discharged at the fold by `ZInQ.BostGR9.half_log_two_pi_sq_lt`),
`-(3/2) g ≤ hA`: the pointwise conclusion of `ZInQ.HeightModelM.GaudronRemondSec9LowerGR1Weak`
for the height `hA` in Faltings' original normalization. -/
theorem djsBostLower (g : ℕ) (hA hZA hBostA hBostZ κ₀ L : ℝ)
    (hBA : hBostA = hA + (g : ℝ) / 2 * Real.log Real.pi)
    (hBZ : hBostZ = hZA + 8 * (g : ℝ) / 2 * Real.log Real.pi)
    (hBost : hBostA = 1 / 8 * hBostZ)
    (hκ₀ : κ₀ = Real.log (Real.pi * √2)) (hL : 0 ≤ L)
    (hdJS : -(κ₀ * (8 * (g : ℝ))) + L ≤ hZA)
    (hnum : (1 / 2 : ℝ) * Real.log (2 * Real.pi ^ 2) < 3 / 2) :
    -(3 / 2) * (g : ℝ) ≤ hA := by
  have h1 := djsBostLowerFaltings g hA hZA hBostA hBostZ κ₀ L hBA hBZ hBost hκ₀ hL hdJS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith

end ZInQ.HeightModelM
