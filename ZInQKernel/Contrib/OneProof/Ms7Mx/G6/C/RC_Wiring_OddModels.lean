import ZInQKernel.Contrib.OneProof.RC.Wiring.OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_GenusOdd34

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.OddModels` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd Filter Topology
/-- **The odd side's genuine models** (tex 2403–2546, 8209–9445): GenusOdd's instance of (3.4)
together with lane RC23's visibility models at the same genus selection (see the module
docstring for the fields, with tex lines, kinds and owners). -/
structure OddModelsNC {ℓ : ℕ} (W : WData ℓ) : Type 1 extends GenusOddInstanceNC W where
  /-- the fixed multiplier -/
  L : ℕ
  /-- it kills the torsion of every native lattice -/
  hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) f Lat κ W.hstar L
  /-- the stage maps -/
  ev : Visibility.StageKummer (Ecurve ℓ) f Lat κ W.hstar W.Mθ
  /-- admissible parameters have odd sign -/
  hsign : Visibility.AdmissibleOddSign W.toRCData
  /-- `ω(N)` -/
  ω : ℕ
  /-- the coefficient ring of the theta side -/
  O : Type
  [ringO : CommRing O]
  /-- the theta side of (O.7) -/
  T : Visibility.ThetaSide W.toRCData O
  /-- the comparison argument at every admissible `(θ, D)` -/
  hcore : ∀ θ Dd, W.admissible θ Dd →
    Visibility.ComparisonCore (T.S θ) (W.Mθ θ) (-W.hstar) Dd ω
      (Visibility.lamOf W.Mθ L selG ev θ Dd) (T.ζ θ Dd)

attribute [local instance] OddModelsNC.ringO
/-- **The odd side's genuine objects** (tex 2403–2546, 8209–9445): the models `OddModelsNC` and (O.2)
at the fixed witness, read on `λ` (see the module docstring). -/
structure OddInstanceNC {ℓ : ℕ} (W : WData ℓ) : Type 1 extends OddModelsNC W where
  /-- the fixed witness -/
  Dw : ℤ
  /-- its valuation -/
  cw : ℕ
  /-- (O.2) at the witness, read on `λ` -/
  hO2 : Visibility.WitnessValuation W (Visibility.lamOf W.Mθ L selG ev) Dw cw

/-- **The fixed visible witness from the odd instance** (PROVED: lane RC23's
`witnessLeaf_of_models`, with the advancing stages). -/
theorem witnessLeaf_of_oddInstanceNC {ℓ : ℕ} {W : WData ℓ} (I : OddInstanceNC W)
    (hadv : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) : WitnessLeaf W :=
  Visibility.witnessLeaf_of_models W I.selG I.ev I.ω I.T I.hcore I.hO2 hadv

end ZInQ.Manuscript.RC.Wiring
