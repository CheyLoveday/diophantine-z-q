import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreBridge
import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledRestV220

/-! # Serre's 2-adic row from App E v2.20

`SerreSL2At` from App E v2.20's remaining inputs: the field `hSerre` of `AppERestV220` (the 2-adic
open image of `E_ℓ` at every admissible `ℓ`, asked under `NeZero ℓ`) through
`serreSL2At_of_openImage2`. -/

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3b

/-- **`SerreSL2At` from App E v2.20** (PROVED): from the field `hSerre` of `AppERestV220`; its
`NeZero ℓ` comes from `0 < ℓ` in `Adm ℓ`. -/
theorem serreSL2At_of_appERestV220
    {C₀ : ∀ ℓ : ℕ, 0 < ℓ →
      ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.AppERestV220 C₀ hD ddtThm31ae tateThm2) :
    SerreSL2At :=
  serreSL2At_of_openImage2 (fun ℓ hadm => haveI : NeZero ℓ := ⟨hadm.1.ne'⟩; R.hSerre ℓ hadm)

end ZInQ.Contrib.OneProof.Ms7Mx.G3b
