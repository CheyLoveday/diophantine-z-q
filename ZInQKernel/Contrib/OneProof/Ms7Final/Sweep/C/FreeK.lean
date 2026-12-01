import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Reduction
import ZInQKernel.Contrib.OneProof.Ms6Final.Final

/-!
# Core-side sweep: the free-`k` quantifiers of the final edition are guarded by `k < 0`

The fields `milne65 : ∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)` and
`hLC : ∀ k : ℤ, k < 0 → LocalCompletionPrint k` of the final edition quantify over an integer `k`.
Neither demands anything at a square `k` (in particular `k = 1`, `ℚ(√k) = ℚ`) or at `k = 0`: the
reading carries the hypotheses `IsElliptic`, `k < 0`, `S` finite, the places above `2` in `S`, full
`2`-power torsion, and `hLC` is stated only at `k < 0`. A negative integer is not a square.

* `milne65_vacuous_of_nonneg` (PROVED): at `0 ≤ k` the reading holds vacuously;
* `not_isSquare_of_neg` (PROVED): `k < 0 → ¬ IsSquare k`.

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepC

/-- **The fixed-level reading of Milne I.6.5 asks nothing at `0 ≤ k`** (PROVED). -/
theorem milne65_vacuous_of_nonneg {k : ℤ} (hk : 0 ≤ k) (S) (E : WeierstrassCurve ℚ) :
    ZInQ.Manuscript.RC.CalibrationLeaf.MilneADT_I_6_5_FixedLevelReading k S E :=
  fun _ hneg => absurd hneg (not_lt.2 hk)

/-- **A negative integer is not a square** (PROVED). -/
theorem not_isSquare_of_neg {k : ℤ} (hk : k < 0) : ¬ IsSquare k := by
  rintro ⟨r, rfl⟩
  nlinarith [mul_self_nonneg r]

end ZInQ.Contrib.OneProof.Ms7Final.SweepC
