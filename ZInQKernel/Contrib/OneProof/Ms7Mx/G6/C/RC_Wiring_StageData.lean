import ZInQKernel.Contrib.OneProof.RC.Wiring.StageData
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_OddModels

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.StageData` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open scoped WeierstrassCurve
open TauCeti ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Manuscript.RC.Stages ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST
  ZInQ.Contrib.CloudB3RC53.GenusOdd Filter Topology

/-- **The odd side's genuine models with the stage data of the Appendix F construction** (tex
2460–2536, 8225–8405). Fields beyond `OddModelsNC` (kinds and owners):
* `eE`, `eA`: `E_ℓ` and `A = E^{(D_w)}` are elliptic (definitions, instance arguments; PROVED-able
  for `ℓ > 0`, `D_w ≠ 0`; owner RC0);
* `Dw`, `hDw`, `dat`, `hdat`: the fixed witness, in the prepared filter, and its selected
  conductor-one genus datum (definitions; tex 2460–2462, 8254–8258; the selection exists at a
  prepared simple zero by `GenusOddInstanceNC.hselG`);
* `w`: the exact witness, an embedding of the datum's ring class field, a root of `D_w` in it and a
  rational point `R` of `A` whose twist by that root is `L P_{D_w}` (`ExactWitnessOn`; ELLIOT, tex
  2462–2466, 8295–8306; a leaf field; its existence at the multiplier `L₀ · 4B` (a multiple of the
  uniform bound, tex 8295–8297) is PROVED by `exists_exactWitnessOn_Ecurve` (from `Prints`,
  `StageDataNonVacuity`; not used by the deduction); owner: the Appendix F stage construction);
* `Q`, `hQw`, `hQ`, `d`, `F₀`, `σ`, `hσ`, `a`, `b`, `hvalue`, `B`, `q`: the outputs of the detector
  construction at `R`: the point `Q = R` over `ℚ̄` (`hQw`), Galois fixed, a compatible division
  tower, the auxiliary field, the detecting element `σ = hτ` with `σ²` trivial on the Tate module
  of `E` (`hσ`), the fixed row `b` with `b c_Q(σ²) = 2^{a+1}` (`c_w = a + 1`), a finite exclusion
  and an actual detecting sequence at precisions `a + 2 + θ` (ELLIOT, Proposition
  `ex:app-detector`, tex 2468–2493, 8295–8405; leaf fields; their existence for a nontorsion
  rational point of `A`, given Serre's open image (`SerreThm3`, PRINT, not in `Prints`) and the
  absence of CM (with a definitional auxiliary field), is PROVED by `exists_detector_stages`
  (`StageDataNonVacuity`; not used by the deduction); `hσ` from its `tateRep E σ = tateRep E τ`,
  `sq_trivial_of_tateRep_eq_conj`; owner: the Appendix F stage construction);
* `hstages`: the stage fields of `W` are the construction at `q` (definitions, `StagesFrom`);
* `hev`: at the selected datum the stage maps are the actual stage map at the places of the
  selected Frobenius elements (`actualStageMapOn`: reduction into the square-fixed group, the
  finite Kummer map, the inverse torsion specialization through the split twist by the root of `w`,
  and the row `b`; definitions, tex 8378–8398, 8439–8456; owner RC0). It replaces the former open
  input `hred : WitnessSpecialization …`, now PROVED (`witnessSpecialization`). The other entries
  of `ev` are not constrained by it; they are read only by `hcore`. -/
structure OddStagedInstanceNC {ℓ : ℕ} (W : WData ℓ) : Type 1 extends OddModelsNC W where
  /-- `E_ℓ` is elliptic -/
  [eE : (Ecurve ℓ).IsElliptic]
  /-- the fixed witness `D_w` -/
  Dw : ℤ
  /-- it is prepared -/
  hDw : W.prepared Dw
  /-- its selected conductor-one genus datum -/
  dat : HeegnerDatum (Ecurve ℓ) f Lat κ (Dw * W.hstar) 1 W.hstar
  /-- it is the selected one -/
  hdat : selG Dw = some dat
  /-- the exact witness: a rational point of `A` whose twist is `L P_{D_w}` -/
  w : ExactWitnessOn (Ecurve ℓ) rfl rfl dat L
  /-- `A = E^{(D_w)}` is elliptic -/
  [eA : (qtwist (Ecurve ℓ) Dw).IsElliptic]
  /-- the witness point of `A`, over `ℚ̄` -/
  Q : GeomPoint (qtwist (Ecurve ℓ) Dw)
  /-- it is the rational point of the exact witness -/
  hQw : Q = WitnessSpec.rationalGeomPoint (qtwist (Ecurve ℓ) Dw) w.rational
  /-- it is Galois fixed -/
  hQ : ∀ g : GalQ,
    WeierstrassCurve.Affine.Point.map (W' := qtwist (Ecurve ℓ) Dw) g.toAlgHom Q = Q
  /-- a compatible tower of divisions of `Q` -/
  d : DivisionTower (qtwist (Ecurve ℓ) Dw) Q
  /-- the auxiliary field -/
  F₀ : IntermediateField ℚ Qbar
  /-- the detecting element -/
  σ : GalQ
  /-- its square acts trivially on the Tate module of `E_ℓ` -/
  hσ : tateRep (Ecurve ℓ) 2 (σ * σ) = 1
  /-- the exponent, `c_w = a + 1` -/
  a : ℕ
  /-- the fixed integral row -/
  b : TateMod (qtwist (Ecurve ℓ) Dw) 2 →ₗ[ℤ_[2]] ℤ_[2]
  /-- its value at the square of the detecting element -/
  hvalue : b (d.cocycle hQ (σ * σ)) = 2 ^ (a + 1)
  /-- the finite prime exclusion -/
  B : Finset ℕ
  /-- the actual detecting sequence -/
  q : StageSequence (ActualAt (qtwist (Ecurve ℓ) Dw) (Ecurve ℓ) Q F₀ σ Dw W.hstar) (a + 1) B
  /-- the stage fields of the data are the construction at `q` -/
  hstages : StagesFrom W q
  /-- at the selected datum the stage maps are the actual stage map -/
  hev : ∀ i, ev i Dw dat = actualStageMapOn (EcurveZ ℓ) (EcurveZ_baseChange ℓ) rfl rfl dat w hQw
    q hσ b hstages.Mθ_eq i Dw dat

namespace OddStagedInstanceNC

variable {ℓ : ℕ} {W : WData ℓ}
/-- **The specialization identity at the witness** (PROVED; formerly the open input `hred`; tex
8392–8398): the stage maps agree at the selected datum with the actual stage map (`hev`), which
satisfies it (`actualStageMapOn_spec`, from the witness specialization of `RC/WitnessSpec`). -/
theorem witnessSpecialization (I : OddStagedInstanceNC W) :
    letI := I.eE
    letI := I.eA
    WitnessSpecialization (L := I.L) I.dat I.ev I.d I.hQ
      (fun i => (selectedFrobenius I.q i).val) (finiteRow I.b) := by
  have := I.eE
  have := I.eA
  exact witnessSpecialization_of_agree I.hev
    (actualStageMapOn_spec (EcurveZ ℓ) (EcurveZ_baseChange ℓ) rfl rfl I.dat I.w I.hQw I.d I.hQ
      I.q I.hσ I.b I.hstages.Mθ_eq)

/-- **(O.2) at the fixed witness, read on `λ`** (PROVED: the construction's
`witnessValuation_withStages` with `witnessSpecialization`, transported along
`StagesFrom.withStages_eq`; tex 2490–2493, 2534–2536, 8392–8398): on every stage `D_w` is admissible and `v₂ λ_θ(D_w) = a + 1`. -/
theorem witnessValuation (I : OddStagedInstanceNC W) :
    Visibility.WitnessValuation W (Visibility.lamOf W.Mθ I.L I.selG I.ev) I.Dw (I.a + 1) := by
  have := I.eE
  have := I.eA
  have key : ∀ (V : WData ℓ), withStages W I.q W.prepared = V →
      ∀ ev : Visibility.StageKummer (Ecurve ℓ) I.f I.Lat I.κ W.hstar V.Mθ,
      WitnessSpecialization (L := I.L) I.dat ev I.d I.hQ
        (fun i => (selectedFrobenius I.q i).val) (finiteRow I.b) →
      Visibility.WitnessValuation V (Visibility.lamOf V.Mθ I.L I.selG ev) I.Dw (I.a + 1) := by
    intro V hV
    subst hV
    intro ev hred
    exact witnessValuation_withStages W I.d I.hQ I.q I.hDw I.selG I.dat I.hdat ev I.b I.hvalue hred
  exact key W I.hstages.withStages_eq I.ev I.witnessSpecialization

/-- **The odd instance** (PROVED): the models, the witness `D_w`, `c_w = a + 1` and (O.2) from
`witnessValuation`. -/
def toOddInstance (I : OddStagedInstanceNC W) : OddInstanceNC W where
  toOddModelsNC := I.toOddModelsNC
  Dw := I.Dw
  cw := I.a + 1
  hO2 := I.witnessValuation

/-- **The data specification and the advancing precision** (PROVED from the support and the stage
link, `preDataSpec_of_stagesFrom`). -/
theorem preDataSpec (I : OddStagedInstanceNC W) (hS : StageSupport W) :
    PreDataSpec W ∧ Tendsto W.Mθ (W.stages : Filter ℕ) atTop :=
  preDataSpec_of_stagesFrom hS I.hstages

end OddStagedInstanceNC

end ZInQ.Manuscript.RC.Wiring
