import ZInQKernel.Contrib.OneProof.MsOddModel.Phases
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AddressLeaf_Labels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Actual

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsOddModel.Phases` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin
/-- **The phases of a bound theta side are two-power roots of unity** at every admissible row
(PROVED). -/
theorem boundThetaSide_ζ_twoPowerNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N}
    (S : (i : ℕ) → StageAt O N (W.Mθ i) hN (-W.hstar))
    (A : (i : ℕ) → (D : ℤ) → W.admissible i D → DatumAt (S i) D (lamOf W.Mθ L I.selG s.ev i D))
    (contract : ∀ (i : ℕ) (n : ℤ), 2 ^ W.Mθ i ∣ (n : O) → 2 ^ W.Mθ i ∣ n)
    (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    ∃ k : ℕ, (boundThetaSideNC s S A contract).ζ i D ^ 2 ^ k = 1 := by
  rw [boundThetaSide_ζNC s S A contract i D hD]
  exact TorusWeights_phase_twoPower _ _

end ZInQ.Manuscript.RC.MsOddModel
