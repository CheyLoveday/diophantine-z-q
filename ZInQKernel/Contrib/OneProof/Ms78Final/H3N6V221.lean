import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_AssembledRestV221

/-!
# The leaf `h3` from App E v2.21

The leaf field `h3` of edition C's leaves `RCLeavesMS78N6` is (3.2) at `3ℓ` at every admissible `ℓ`,
over the restated central normalization. App E v2.21's copy supplies it from its remaining inputs
(`AppERestV221NC`), which no longer include `alThm3` (Atkin–Lehner, Theorem 3, now the theorem
`ZInQ.Contrib.ALThm3Proof.alThm3`).

* **`h3_of_v221NC`** (PROVED): the field `h3` from `AppERestV221NC`.
-/

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)

/-- **The leaf `h3` from App E v2.21** (PROVED): (3.2) at `3ℓ` at every admissible `ℓ`, the type of the
field `h3` of `RCLeavesMS78N6`, from the remaining App E inputs (`AppERestV221NC`). -/
theorem h3_of_v221NC {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.AppERestV221NC C₀ hD ddtThm31ae tateThm2) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ), ZInQ.Manuscript.RC.Even.EvenScalar32NC (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1) :=
  fun ℓ hadm => ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.evenScalar32_three_of_appERestV221NC R ℓ hadm

end ZInQ.Contrib.OneProof.Ms78Final
