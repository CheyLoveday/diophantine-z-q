import ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Row
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_ModelGeneric5_StagePrimes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_ActualFamily
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenPhase

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.GoodRowWire.Row` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
set_option autoImplicit false
namespace ZInQ.Manuscript.RC.GoodRowWire

open PMGeometry (ResidueAt ReducedEquation)
open PreparedParam (projectiveOverQ)
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  (hN : 0 < StageKummer.level ℓ)
  (hB : (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B)
include hN hB in
/-- **`hcop` of `PMWire.oddStagedOfGoodRows` from `hB`**: every stage prime is prime to the
level, since it does not divide `N φ(N)` (`ModelGeneric5.stagePrime_not_dvd_tameNC`). -/
theorem stage_coprimeNC (i : ℕ) : (StageKummer.level ℓ).Coprime (s.q.stage i).p :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (s.q.stage i).prime).mpr
    fun h => ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i (dvd_mul_of_dvd_left h _))

variable [NeZero (StageKummer.level ℓ)]
/-- **The same-place input at stage `i`** (owner: the same-place lane in the hCM lane;
tex 8479–8492): `SamePlaceData` on the pinned model at `ell := (s.q.stage i).p`,
`N := StageKummer.level ℓ`, with the stage-prime hypotheses of generic5, over the residue field
`ResidueAt (StageKummer.placeNC s i)` of the chosen place and the coarse fibre `X`. -/
abbrev StageSamePlaceNC (X : PMAdelic.CoarseFibre) (i : ℕ) : Type :=
  SamePlaceData (ModelGeneric5.stagePrime_five_leNC s i) (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i)
    (ModelGeneric5.two_le_level hN) (ResidueAt (StageKummer.placeNC s i)) X

variable [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
/-- **The `GoodRow` at stage `i`** from the pinned integral model (levels and neron lanes), the
good cubic of `EcurveZ ℓ` (target lane, `hΔ := StageKummer.goodAtNC s i`), the integral
Atkin–Lehner extension (generic5 lane) and the same-place data `S` (same-place lane). Its type
is the type of `G i` in `PMWire.oddStagedOfGoodRows` (`RC/PMWire/Assembly.lean:122–124`) with
`R i := LocalIntegers (s.q.stage i).p`. -/
def stageRowNC {X : PMAdelic.CoarseFibre} (i : ℕ) (S : StageSamePlaceNC s hN hB X i) :
    PMWire.GoodRow (LocalIntegers (s.q.stage i).p) (s.q.stage i).p (StageKummer.level ℓ)
      (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) X
      (PMWire.fixedMap (C := EcurveZ ℓ) π hQ) :=
  haveI := Pinned.Y0Level_smooth (ModelGeneric5.stagePrime_five_leNC s i)
    (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN)
  haveI := ModelNeron.reducedM (ModelGeneric5.stagePrime_five_leNC s i)
    (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN)
  haveI := ModelNeron.separatedM (ModelGeneric5.stagePrime_five_leNC s i)
    (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN)
  haveI : IsDominant (PMWire.genericProjection (Pinned.Y0Level (ModelGeneric5.stagePrime_five_leNC s i)
      (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN))) :=
    ModelNeron.denseGeneric (ModelGeneric5.stagePrime_five_leNC s i)
      (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN)
  (ModelTarget.goodTarget (s.q.stage i).p (EcurveZ ℓ) (ResidueAt (StageKummer.placeNC s i))
      (ModelGeneric5.stagePrime_five_leNC s i) (StageKummer.goodAtNC s i)).toGoodRow
    (Pinned.Y0Level (ModelGeneric5.stagePrime_five_leNC s i)
      (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN))
    (ModelNeron.source (ModelGeneric5.stagePrime_five_leNC s i)
      (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN))
    S.point
    (ModelGeneric5.goodRow_extension (ModelGeneric5.stagePrime_five_leNC s i)
      (ModelGeneric5.stagePrime_not_dvd_tameNC s hN hB i) (ModelGeneric5.two_le_level hN))
    (S.point_W_choose _) S.point_frob S.frobenius_sq

end ZInQ.Manuscript.RC.GoodRowWire
