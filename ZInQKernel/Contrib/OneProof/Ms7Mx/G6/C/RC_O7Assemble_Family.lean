import ZInQKernel.Contrib.OneProof.RC.O7Assemble.Family
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Assemble

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Assemble.Family` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Assemble

open O7Actual Visibility.ThetaStage
variable {ℓ : ℕ}
  {W : WData ℓ}
  {I : GenusOddInstanceNC W}
  {L : ℕ}
  (s : StageKummer.SetupNC I L)
  {O : Type}
  [CommRing O]
  {hN : 0 < StageKummer.level ℓ}
  (S : ∀ i, StageAt O (StageKummer.level ℓ) (W.Mθ i) hN (-W.hstar))
/-- The positive integer filter can be read through the natural index of the
local weight and normalizer constructions. -/
def datumAtIntNC (i : ℕ) (D : ℤ) (hD : 0 < D)
    (row : DatumAt (S i) (D.toNat : ℤ) (lamOf W.Mθ L I.selG s.ev i (D.toNat : ℤ))) :
    DatumAt (S i) D (lamOf W.Mθ L I.selG s.ev i D) := by
  have h := Int.toNat_of_nonneg hD.le
  generalize (D.toNat : ℤ) = d at h row
  subst d
  exact row

end ZInQ.Manuscript.RC.O7Assemble
