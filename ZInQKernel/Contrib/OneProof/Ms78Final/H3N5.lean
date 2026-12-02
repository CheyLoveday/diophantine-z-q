import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledRestV220

/-!
# Edition B: the leaf `h3` from App E v2.20

The leaf field `h3` of edition B's leaves `RCLeavesMS78N5` is (3.2) at `3ℓ` at every admissible `ℓ`:
`∀ ℓ (hadm : Adm ℓ), EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)`. App E v2.20 supplies it from its
remaining inputs (`Ms7E1.AppERestV220`, the v2.20 analogue of the v2.18 bridge of the variant N2E),
whose BCDT row is `ES24` (`hES`). The headline's binders are unchanged; this is the fit.

* **`h3_of_v220`** (PROVED): the field `h3` from `AppERestV220`, by
  `Ms7E1.evenScalar32_three_of_appERestV220`.
-/

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even (CentralNormalization)

/-- **The leaf `h3` from App E v2.20** (PROVED): (3.2) at `3ℓ` at every admissible `ℓ`, the type of the
field `h3` of `RCLeavesMS78N5`, from the remaining App E inputs (`AppERestV220`). -/
theorem h3_of_v220 {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.AppERestV220 C₀ hD ddtThm31ae tateThm2) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ), ZInQ.Manuscript.RC.Even.EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1) :=
  fun ℓ hadm => ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.evenScalar32_three_of_appERestV220 R ℓ hadm

end ZInQ.Contrib.OneProof.Ms78Final
