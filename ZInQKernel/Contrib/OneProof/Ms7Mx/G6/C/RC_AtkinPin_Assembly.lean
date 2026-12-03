import ZInQKernel.Contrib.OneProof.RC.AtkinPin.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AtkinSign_Family
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenPhase

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.AtkinPin.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

set_option autoImplicit false
noncomputable section
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.AtkinPin

/-- The identical form, with Tau Ceti's newness, character and eigenform data. -/
structure ConsumerNewformNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W)
    [NeZero (newformLevel (Ecurve ℓ))] where
  form : HeckeRing.GL2.Newform (newformLevel (Ecurve ℓ)) 2
  trivial : form.χ = 1
  eq_form : form.toCuspFormGamma0 trivial = I.f

/-- The stage sign read from the consumer's newform at the full prime power. -/
def ConsumerNewformNC.signs {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W}
    [NeZero (newformLevel (Ecurve ℓ))] (F : ConsumerNewformNC I) : ℕ → ℤˣ :=
  wNew F.form F.trivial

open O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose SelectorTotal

end ZInQ.Manuscript.RC.AtkinPin
