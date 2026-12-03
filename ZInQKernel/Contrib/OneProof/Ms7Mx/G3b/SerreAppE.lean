import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreBridge
import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledRestV218

/-!
# The narrowed `serre` binder from Appendix E's assembled rows

`AppERestV218.hSerre` is the 2-adic open-image row at the admissible curves `E_ℓ`; through
`serreSL2At_of_openImage2` it gives `SerreSL2At`, so hRC's `serre` becomes a row shared with
Appendix E.

* `serreSL2At_of_appERest` (PROVED).

Kinds: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3b

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- **The narrowed binder from App E's assembled rows.** PROVED. -/
theorem serreSL2At_of_appERest
    {C₀ : (ℓ : ℕ) → 0 < ℓ → Even.CentralNormalization (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : Even.AssembledV2.Ms7E1.AppERestV218 C₀ hD ddtThm31ae tateThm2) : SerreSL2At :=
  serreSL2At_of_openImage2 fun ℓ hadm =>
    have : NeZero ℓ := ⟨hadm.1.ne'⟩
    R.hSerre ℓ hadm

end ZInQ.Contrib.OneProof.Ms7Mx.G3b
