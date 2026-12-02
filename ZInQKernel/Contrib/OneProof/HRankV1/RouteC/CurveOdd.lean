import ZInQKernel.Contrib.OneProof.HRankV1.RouteC.Twists
import ZInQKernel.Contrib.OneProof.RC.Height.ModelInvariance

/-!
# Route C: the curves `E_c` are modular for every odd `c`

* `RouteC.isModular_of_LFunction_eq` (PROVED): `PoleS12.IsModular` depends only on the
  `L`-function.
* `RouteC.curve_Δ` (PROVED): `Δ(E_t) = 2304 t⁶`.
* `RouteC.curve_mul_sq_eq_smul`, `RouteC.LFunction_curve_mul_sq` (PROVED): `E_{c s²}` is the
  change of variables `(x, y) ↦ (x / s², y / s³)` of `E_c`, so the two curves have the same
  `L`-function (`RC.Height.LFunction_smul`).
* `isModular_curve_of_odd` (PROVED): from `ES24`, `E_c = curve c` is modular for every odd
  nonzero integer `c`: write `|c| = b² a` with `a` squarefree, so `E_c` has the `L`-function of
  `E_{±a} = E₁^{(±a)}`, which `isModular_qtwist_ecurve` makes modular.

Kind: PROVED.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1

namespace RouteC

/-- **`IsModular` depends only on the `L`-function.** PROVED. -/
theorem isModular_of_LFunction_eq {E E' : WeierstrassCurve ℚ} (h : E.LFunction = E'.LFunction)
    (hE : ZInQ.Manuscript.PoleS12.IsModular E) : ZInQ.Manuscript.PoleS12.IsModular E' := by
  obtain ⟨N, hN, f, hf⟩ := hE
  exact ⟨N, hN, f, fun n hn => by rw [hf n hn, h]⟩

/-- **The discriminant of `E_t`**: `Δ(E_t) = 2304 t⁶` for every `t : ℚ`. PROVED. -/
theorem curve_Δ (t : ℚ) : (curve t).Δ = 2304 * t ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ZInQ.Manuscript.curve]
  ring

/-- **`E_{c s²}` is a change of variables of `E_c`**: the change with `u = s` and `r = s = t = 0`
takes `E_{c s²}` to `E_c`. PROVED. -/
theorem curve_mul_sq_eq_smul (c s : ℚ) (hs : s ≠ 0) :
    (⟨Units.mk0 s hs, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ) • curve (c * s ^ 2) =
      curve c := by
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp only [ZInQ.Manuscript.curve, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    field_simp <;> ring

/-- **`E_{c s²}` and `E_c` have the same `L`-function** (`c, s ≠ 0`). PROVED, from
`RC.Height.LFunction_smul`. -/
theorem LFunction_curve_mul_sq (c s : ℚ) (hc : c ≠ 0) (hs : s ≠ 0) :
    (curve (c * s ^ 2)).LFunction = (curve c).LFunction := by
  have hΔ : (curve (c * s ^ 2)).Δ ≠ 0 := by
    rw [curve_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (mul_ne_zero hc (pow_ne_zero 2 hs)))
  rw [← ZInQ.Manuscript.RC.Height.LFunction_smul (curve (c * s ^ 2)) hΔ
    (⟨Units.mk0 s hs, 0, 0, 0⟩ : WeierstrassCurve.VariableChange ℚ), curve_mul_sq_eq_smul c s hs]

end RouteC

open RouteC

/-- **The curves `E_c` are modular for every odd `c`, from the newform of level `24`** (`ES24`).
For `c` odd and nonzero, write `|c| = b² a` with `a` squarefree and `c₀ = sign(c) a`: then
`E_c = E_{c₀ b²}` has the `L`-function of `E_{c₀} = E₁^{(c₀)}`, which is modular by
`isModular_qtwist_ecurve` at `(1, c₀)`. PROVED. -/
theorem isModular_curve_of_odd (hES : ES24) (c : ℤ) (hc : c ≠ 0) (hodd : Odd c) :
    ZInQ.Manuscript.PoleS12.IsModular (curve (c : ℚ)) := by
  obtain ⟨a, b, ha0, hb0, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hc)
  have hsign : c.sign * (c.natAbs : ℤ) = c := Int.sign_mul_natAbs c
  have hc₀abs : (c.sign * (a : ℤ)).natAbs = a := by
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hc, one_mul, Int.natAbs_natCast]
  have hc₀sq : Squarefree (c.sign * (a : ℤ)) := by
    rw [← Int.squarefree_natAbs, hc₀abs]
    exact hsq
  have hodd_abs : Odd c.natAbs := Int.natAbs_odd.mpr hodd
  have hodd_a : Odd a := by
    rw [← hab] at hodd_abs
    exact (Nat.odd_mul.mp hodd_abs).2
  have hc₀odd : Odd (c.sign * (a : ℤ)) := by
    rw [← Int.natAbs_odd, hc₀abs]
    exact hodd_a
  have hc₀ne : c.sign * (a : ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg Int.natAbs h
    rw [hc₀abs, Int.natAbs_zero] at h0
    omega
  have h1 := isModular_qtwist_ecurve hES 1 (c.sign * (a : ℤ))
    (by rw [Nat.cast_one, one_mul]; exact hc₀sq) (by rw [Nat.cast_one, one_mul]; exact hc₀odd)
  have hE : ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve 1)
      (((c.sign * (a : ℤ) : ℤ)) : ℚ) = curve ((c.sign * (a : ℤ) : ℤ) : ℚ) := by
    rw [curve_eq_qtwist]
    simp only [ZInQ.Contrib.CloudB3RC53.Ecurve, Nat.cast_one]
  rw [hE] at h1
  have hcq : (c : ℚ) = ((c.sign * (a : ℤ) : ℤ) : ℚ) * (b : ℚ) ^ 2 := by
    have h2 : (c : ℚ) = ((c.sign * (c.natAbs : ℤ) : ℤ) : ℚ) := by rw [hsign]
    rw [h2, ← hab]
    push_cast
    ring
  rw [hcq]
  refine isModular_of_LFunction_eq (LFunction_curve_mul_sq _ _ ?_ ?_).symm h1
  · exact_mod_cast hc₀ne
  · exact_mod_cast hb0.ne'

end ZInQ.Manuscript.PoleS12.HRankV1
