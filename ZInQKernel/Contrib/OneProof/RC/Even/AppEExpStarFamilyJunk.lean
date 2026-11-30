import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarLocalCompare

/-!
# App E, lane (d): the twist family extended at `h = 0`

`omegaFamily Eh hfin dexpΩ` (in `AppEExpStarLocalCompare`) needs `(Eh h).IsElliptic` and the
levelwise finiteness for every `h : ℤ`, but the twist by `h = 0` is singular. This file extends a
family that is elliptic at every `h ≠ 0` by a fixed elliptic curve `E₀` at `h = 0`
(`extendJunk Eh E₀`). For `h ≠ 0` the extension is `Eh h` (`extendJunk_of_ne`), and the junk value
at `0` never enters a constituent: constituents have `h ≠ 0`, and `e2Fam_bounded` concerns odd `h`.

PROVED: `extendJunk_of_ne`, `extendJunk_zero`, `extendJunk_isElliptic`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-- **The family `h ↦ E^h` extended by `E₀` at `h = 0`.** -/
def extendJunk (Eh : ℤ → WeierstrassCurve ℚ) (E₀ : WeierstrassCurve ℚ) (h : ℤ) :
    WeierstrassCurve ℚ :=
  if h = 0 then E₀ else Eh h

/-- For `h ≠ 0` the extended family is `Eh h` (PROVED). -/
theorem extendJunk_of_ne (Eh : ℤ → WeierstrassCurve ℚ) (E₀ : WeierstrassCurve ℚ) {h : ℤ}
    (hh : h ≠ 0) : extendJunk Eh E₀ h = Eh h := by
  simp [extendJunk, hh]

/-- At `h = 0` the extended family is `E₀` (PROVED). -/
theorem extendJunk_zero (Eh : ℤ → WeierstrassCurve ℚ) (E₀ : WeierstrassCurve ℚ) :
    extendJunk Eh E₀ 0 = E₀ := by
  simp [extendJunk]

/-- **The extended family is elliptic at every `h`** (PROVED). -/
theorem extendJunk_isElliptic (Eh : ℤ → WeierstrassCurve ℚ) (E₀ : WeierstrassCurve ℚ)
    [hE₀ : E₀.IsElliptic] (hE : ∀ h : ℤ, h ≠ 0 → (Eh h).IsElliptic) (h : ℤ) :
    (extendJunk Eh E₀ h).IsElliptic := by
  by_cases hh : h = 0
  · rw [hh, extendJunk_zero]
    exact hE₀
  · rw [extendJunk_of_ne Eh E₀ hh]
    exact hE h hh

end ZInQ.Manuscript.RC.Even.ExpStar
