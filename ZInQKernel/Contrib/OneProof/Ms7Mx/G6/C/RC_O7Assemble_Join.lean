import ZInQKernel.Contrib.OneProof.RC.O7Assemble.Join
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Stage
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Assemble

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Assemble.Join` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Assemble

open O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
section Row

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  (i : ℕ) [Fact (s.q.stage i).p.Prime]
  [(ReducedEquation (EcurveZ ℓ) (s.q.stage i).p).IsElliptic]
variable {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p) (w : ℕ → ℤˣ)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : PMAdelic.CoarseFibre}
  (J : PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X)
  (O : PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN hcop X J)
  (G : PMAdelic.SpecialFibre (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p) ap X)
variable {n : ℕ}
  (A : AdmissibleD (actualStageNC s i hN hcop H w hm J O G) (n : ℤ))
  (t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar)
/-- Read both factors in the actual stage's chosen frame. -/
theorem stageReadAtNC :
    TorusWeights.StageRead (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
      (normFactors (StageKummer.stage_mod_fourNC s i) hN H)
      (schwartzFactors (StageKummer.stage_mod_fourNC s i) hN H w _
        (normFactors_unit (StageKummer.stage_mod_fourNC s i) hN H)) :=
  ⟨stageNormRead (StageKummer.stage_mod_fourNC s i) hN H hcop w,
    fun z x => stageSchwartzRead (StageKummer.stage_mod_fourNC s i) hN H w _
      hcop (normFactors_unit (StageKummer.stage_mod_fourNC s i) hN H) z x.val x.prop.2.2⟩

include A in
/-- The admissible selector field and the two local inputs specify the
actual orbit parameter, which is reused for the weights and the moves. -/
def orbitsAtNC
    (ι : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf; (StageKummer.chosenDatumNC t).K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ)))
    (T : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ p, Nonempty (LocalTorusChart (O7Orbits.ActualOrder (actualStageNC s i hN hcop H w hm J O G)) ι
        (referenceUnit _ A (selectedBasisNC s i hN hcop H w hm J O G A t) ι)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) p))
    (R : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ b, HasLocalRealizations (actualStageNC s i hN hcop H w hm J O G)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) b) :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    OrbitFibers (actualStageNC s i hN hcop H w hm J O G).visibility
      (index (actualStageNC s i hN hcop H w hm J O G) (n : ℤ))
      (StageKummer.level ℓ).primeFactors.card (ClassGroup (𝓞 (StageKummer.chosenDatumNC t).K)) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  orbitFibers_of_local _ A (supportBridgeAtNC s i hN hcop H w hm J O G A)
    (partnerSymbolNC s i H) (selectedBasisNC s i hN hcop H w hm J O G A t) ι T R

variable
    (ι : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf; (StageKummer.chosenDatumNC t).K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ)))
    (T : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ p, Nonempty (LocalTorusChart (O7Orbits.ActualOrder (actualStageNC s i hN hcop H w hm J O G)) ι
        (referenceUnit _ A (selectedBasisNC s i hN hcop H w hm J O G A t) ι)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) p))
    (R : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ b, HasLocalRealizations (actualStageNC s i hN hcop H w hm J O G)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) b)
variable
    (P : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      TorusWeights.TorusParametrization (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
        (selectedBasisNC s i hN hcop H w hm J O G A t) (orbitsAtNC s i hN hcop H w hm J O G A t ι T R))
    (J' : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      TorusWeights.TorusIdealRead P)
/-- Form the weight record over the actual Picard fibres. -/
def weightsAtNC : TorusWeights (actualStageNC s i hN hcop H w hm J O G).visibility
    (orbitsAtNC s i hN hcop H w hm J O G A t ι T R) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  TorusWeights.actualWeights P J' (normFactors (StageKummer.stage_mod_fourNC s i) hN H)
    (schwartzFactors (StageKummer.stage_mod_fourNC s i) hN H w _
      (normFactors_unit (StageKummer.stage_mod_fourNC s i) hN H))
    (stageReadAtNC s i hN hcop H w hm J O G) (descentAtNC s i hN hcop H w hm J O G A t)

variable
    (hSign : ∀ j : Fin (StageKummer.level ℓ).primeFactors.card,
      (w (levelPrime (StageKummer.level ℓ) j).val : ℤ) =
        G.atkinSign (levelPrime (StageKummer.level ℓ) j).val)
    (hCusp : ∀ j : Fin (StageKummer.level ℓ).primeFactors.card,
      L • (PMAdelic.geometry J O G).cusp (levelPrime (StageKummer.level ℓ) j).val = 0)
/-- The normalizers operate on the same orbit and chosen lift as the weights. -/
def movesAtNC :
    Normalizers (actualStageNC s i hN hcop H w hm J O G).G (StageKummer.detectorNC s i) L
      (actualStageNC s i hN hcop H w hm J O G).weights
      (actualStageNC s i hN hcop H w hm J O G).u (actualStageNC s i hN hcop H w hm J O G).hu
      (orbitsAtNC s i hN hcop H w hm J O G A t ι T R) :=
  O7Normalizers.normalizers (StageKummer.stage_mod_fourNC s i) hN hcop H w J O G
    (StageKummer.detectorNC s i) L (actualStageNC s i hN hcop H w hm J O G).hu
    (requestedIndices A) (levelFilter A) (orbitsAtNC s i hN hcop H w hm J O G A t ι T R)
    rfl hSign hCusp

/-- The class label for reduction is the Artin image of the very same
Picard label used in the norm character. -/
def artinAtNC :
    (supportAtNC s i hN hcop H w hm J O G A t).classGroup ≃
      DatumGalois (StageKummer.chosenDatumNC t) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf; letI := (StageKummer.chosenDatumNC t).nz
  J'.pic.toEquiv.trans (ringClassArtinEquiv (CST.conductorOrder (StageKummer.chosenDatumNC t).K 1)).toEquiv

variable
    (ref : Orientations (StageKummer.level ℓ).primeFactors.card)
    (r : (supportAtNC s i hN hcop H w hm J O G A t).classGroup → X.Point)
    (hs : stageTest s.q i (n : ℤ))
    (ht : I.selG (n : ℤ) = some t)
    (hχF : StageKummer.ArtinMatch (StageKummer.chosenDatumNC t)
      (artinAtNC s i hN hcop H w hm J O G A t ι T R P J')
      (weightsAtNC s i hN hcop H w hm J O G A t ι T R P J').character)
    (hCM : ∀ c, r c =
      (J.idealClasses (ThetaStage.zc (orbitsAtNC s i hN hcop H w hm J O G A t ι T R).param
        (ref, c))).val)
    (hπ : ∀ c, (PMAdelic.geometricInput J O G).specialize (r c) =
      StageKummer.reduceDatumNC s i t hs (conjugate (StageKummer.chosenDatumNC t)
        (artinAtNC s i hN hcop H w hm J O G A t ι T R P J' c)))
set_option maxHeartbeats 2400000 in
/-- Assemble the actual reference congruence and the other four inputs at
one admissible discriminant. No comparison of total coefficients is used. -/
def datumAtOfIdealReadNC : DatumAt (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
    (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  StageKummer.datumAtNC s i t hs (PMAdelic.geometricInput J O G)
    (actualStageNC s i hN hcop H w hm J O G).weights hm
    (supportAtNC s i hN hcop H w hm J O G A t)
    (orbitsAtNC s i hN hcop H w hm J O G A t ι T R)
    (weightsAtNC s i hN hcop H w hm J O G A t ι T R P J')
    (movesAtNC s i hN hcop H w hm J O G A t ι T R hSign hCusp)
    ref (artinAtNC s i hN hcop H w hm J O G A t ι T R P J')
    r hCM hπ ht hχF

end Row

end ZInQ.Manuscript.RC.O7Assemble
