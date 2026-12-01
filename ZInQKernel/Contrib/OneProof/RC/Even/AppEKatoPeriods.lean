import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# App E, lane (d): the value normalization `hLval` from the anchor, the period comparison and the
`L`-function identity

`k3Value_eq_of_kato` takes the value normalization
`hLval : L_S(f, χ, 1) = Ω_K^ε · ι(√h) · (L_*(h)/h) · ℓ_h` (tex 7144–7153, 7175–7186). This file derives it
(PROVED, complex algebra) from three inputs:

* `hanchor` — the anchor of the central normalization `L` (tex 1826–1828, 7175–7177):
  `L_*(h) = √|h| · L(E^h, 1) / Ω_L^±`, with `Ω_L^+ = Ω_p`, `Ω_L^- = Ω_m` the fixed positive reals;
* `hLfun` — the `L`-function identity `L_S(f, χ_h, 1) = L(E^h, 1) · P` with `P ∈ ℚ` (modularity and
  twisting, then the Euler factors at `S`): lane (a)'s modularity quotation plus the finite Euler factor
  bookkeeping;
* `hper` — `KatoPeriodCompat`: Kato's period `Ω_K^ε = r · Ω_L^± · (1 or i)` with `r ∈ ℚ^×` (the
  convention `Ω_E^- = i|Ω_E^-|` of tex 7146);

together with `ι(√h)² = h`. The conclusion is `hLval` with `ℓ_h = P / (r · ε)` for a sign `ε = ±1`
(`lval_of_anchor`), and `v₂ ℓ_h = v₂ P − v₂ r` (`padicValRat_lh`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Complex

/-- `z² = a²` with `a ≠ 0` real forces `z = ±a`. -/
theorem eq_or_eq_neg_of_sq_eq {z a : ℂ} (h : z ^ 2 = a ^ 2) : z = a ∨ z = -a := by
  have h' : (z - a) * (z + a) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.mp h' with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

/-- **The value normalization** (PROVED). From the anchor, the `L`-function identity and the period
comparison, `L_S(f, χ, 1) = Ω_K · ι(√h) · ((L_*(h)/h) · (P / (r ε)))` for a sign `ε = ±1`. -/
theorem lval_of_anchor (LS ΩK ιs F1 : ℂ) (ΩL : ℝ) (Lst P r : ℚ) (h : ℤ) (hh : h ≠ 0) (hr : r ≠ 0)
    (hΩL : ΩL ≠ 0)
    (hanchor : ((Lst : ℚ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (ΩL : ℂ))
    (hLfun : LS = F1 * (P : ℂ))
    (hper : ΩK = (r : ℂ) * (ΩL : ℂ) * (if 0 < h then 1 else Complex.I))
    (hs2 : ιs ^ 2 = (h : ℂ)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ LS = ΩK * ιs * ((Lst / h * (P / (r * ε)) : ℚ) : ℂ) := by
  set a : ℝ := Real.sqrt |(h : ℝ)| with ha
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  have ha2 : a ^ 2 = |(h : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have ha0 : a ≠ 0 := by
    rw [ha]; exact (Real.sqrt_pos.mpr (abs_pos.mpr hhR)).ne'
  have hΩLc : (ΩL : ℂ) ≠ 0 := by exact_mod_cast hΩL
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hF1 : F1 = (Lst : ℂ) * (ΩL : ℂ) / (a : ℂ) := by
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
    rw [hanchor]; field_simp
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · -- `h < 0`: `ι(√h) = ±i a`
    have habs : |(h : ℝ)| = -(h : ℝ) := abs_of_neg (by exact_mod_cast hneg)
    have hsq : ιs ^ 2 = (Complex.I * (a : ℂ)) ^ 2 := by
      rw [hs2, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ha2, habs]
      push_cast; ring
    have hif : (if 0 < h then (1 : ℂ) else Complex.I) = Complex.I := ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))
    rw [hif] at hper
    rcases eq_or_eq_neg_of_sq_eq hsq with hι | hι
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hLfun, hper, hι, hF1]
      push_cast
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
      have ha2c : (a : ℂ) ^ 2 = -(h : ℂ) := by
        rw [← Complex.ofReal_pow, ha2, habs]; push_cast; ring
      field_simp
      linear_combination (-((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ) * Complex.I ^ 2) * ha2c +
        (((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ) * (h : ℂ)) * Complex.I_sq
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hLfun, hper, hι, hF1]
      push_cast
      have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
      have ha2c : (a : ℂ) ^ 2 = -(h : ℂ) := by
        rw [← Complex.ofReal_pow, ha2, habs]; push_cast; ring
      field_simp
      linear_combination (-((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ) * Complex.I ^ 2) * ha2c +
        (((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ) * (h : ℂ)) * Complex.I_sq
  · -- `h > 0`: `ι(√h) = ±a`
    have habs : |(h : ℝ)| = (h : ℝ) := abs_of_pos (by exact_mod_cast hpos)
    have hsq : ιs ^ 2 = (a : ℂ) ^ 2 := by
      rw [hs2, ← Complex.ofReal_pow, ha2, habs]; push_cast; ring
    have hif : (if 0 < h then (1 : ℂ) else Complex.I) = 1 := ite_eq_left_iff.mpr (fun h' => absurd hpos h')
    rw [hif, mul_one] at hper
    have ha2c : (a : ℂ) ^ 2 = (h : ℂ) := by
      rw [← Complex.ofReal_pow, ha2, habs]; push_cast; ring
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
    rcases eq_or_eq_neg_of_sq_eq hsq with hι | hι
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hLfun, hper, hι, hF1]
      push_cast
      field_simp
      linear_combination (-((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ)) * ha2c
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hLfun, hper, hι, hF1]
      push_cast
      field_simp
      linear_combination (-((Lst : ℚ) : ℂ) * ((P : ℚ) : ℂ)) * ha2c

/-- **`v₂ ℓ_h = v₂ P − v₂ r`** for `ℓ_h = P / (r ε)`, `ε = ±1` (PROVED). -/
theorem padicValRat_lh (P r ε : ℚ) (hP : P ≠ 0) (hr : r ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    padicValRat 2 (P / (r * ε)) = padicValRat 2 P - padicValRat 2 r := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hvε : padicValRat 2 ε = 0 := by
    rcases hε with rfl | rfl
    · simp
    · rw [padicValRat.neg]; simp
  rw [padicValRat.div hP (mul_ne_zero hr hε0), padicValRat.mul hr hε0, hvε, add_zero]

end ZInQ.Manuscript.RC.Even.ExpStar
