import ZInQKernel.Contrib.OneProof.RC.Wiring.Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenSource

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.Even` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
/-- **`L_*` is RC11's normalization** (GLUE: Birch–Manin rationality of
`√|h| L(E^{(h)},1)/Ω^{sign h}`, with the periods fixed by `π` and the integral lattice, tex
1825–1830, 7175–7177; owner RC11). -/
def LstarNormalizedNC {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  ∃ N : Even.CentralNormalizationNC (Ecurve ℓ), N.Lstar = D.Lstar

end ZInQ.Manuscript.RC.Wiring
