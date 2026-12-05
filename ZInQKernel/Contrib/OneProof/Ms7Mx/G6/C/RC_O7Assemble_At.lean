import ZInQKernel.Contrib.OneProof.RC.O7Assemble.At
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_Join

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Assemble.At` (generated): its declarations over the central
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
variable
    (ι : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf; (StageKummer.chosenDatumNC t).K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ)))
    (T : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ p, Nonempty (LocalTorusChart (O7Orbits.ActualOrder (actualStageNC s i hN hcop H w hm J O G)) ι
        (referenceUnit _ A (selectedBasisNC s i hN hcop H w hm J O G A t) ι)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) p))
    (R : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
      ∀ b, HasLocalRealizations (actualStageNC s i hN hcop H w hm J O G)
        (referenceAffine _ (selectedBasisNC s i hN hcop H w hm J O G A t) ι) b)
variable (hr : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  OrbitRead (actualStageNC s i hN hcop H w hm J O G) A (supportBridgeAtNC s i hN hcop H w hm J O G A)
    (partnerSymbolNC s i H) (selectedBasisNC s i hN hcop H w hm J O G A t) ι T R
    (normalizedIdele m (partner_ne_zero H)))
abbrev parametrizationAtNC :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    TorusWeights.TorusParametrization _ (n : ℤ) (selectedBasisNC s i hN hcop H w hm J O G A t)
      (orbitsAtNC s i hN hcop H w hm J O G A t ι T R) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  torusParametrization _ A (supportBridgeAtNC s i hN hcop H w hm J O G A)
    (partnerSymbolNC s i H) (selectedBasisNC s i hN hcop H w hm J O G A t) ι T R
    (normalizedIdele m (partner_ne_zero H)) (normalized_class m (partner_ne_zero H)) hr

variable (hnorm : letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  ∀ (c : ClassGroup (𝓞 (StageKummer.chosenDatumNC t).K)) (p : Adelic.Prime),
    let P := parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr
    Padic.valuation (TorusWeights.localNrd p ((P.embedIdeles (P.idele c)).val p) : ℚ_[p.val]) =
      ((Ideal.absNorm (coprimeIdeal m (partner_ne_zero H) c).val).factorization p.val : ℤ))
/-- Read the ideal and norm on the chosen representatives; the only local
input beyond the chart is the reduced norm valuation on these representatives. -/
def idealReadAtNC :
    letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
    TorusWeights.TorusIdealRead (parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr) :=
  letI := (StageKummer.chosenDatumNC t).field; letI := (StageKummer.chosenDatumNC t).nf
  normalizedIdealRead m (partner_ne_zero H) _ rfl (fun _ => rfl)
    (torusParametrization_block_one _ A (supportBridgeAtNC s i hN hcop H w hm J O G A)
      (partnerSymbolNC s i H) (selectedBasisNC s i hN hcop H w hm J O G A t) ι T R _ _ hr) hnorm

variable
    (hSign : ∀ j : Fin (StageKummer.level ℓ).primeFactors.card,
      (w (levelPrime (StageKummer.level ℓ) j).val : ℤ) =
        G.atkinSign (levelPrime (StageKummer.level ℓ) j).val)
    (hCusp : ∀ j : Fin (StageKummer.level ℓ).primeFactors.card,
      L • (PMAdelic.geometry J O G).cusp (levelPrime (StageKummer.level ℓ) j).val = 0)
variable
    (ref : Orientations (StageKummer.level ℓ).primeFactors.card)
    (r : (supportAtNC s i hN hcop H w hm J O G A t).classGroup → X.Point)
    (ht : I.selG (n : ℤ) = some t)
    (hχF : StageKummer.ArtinMatch (StageKummer.chosenDatumNC t)
      (artinAtNC s i hN hcop H w hm J O G A t ι T R
        (parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr)
        (idealReadAtNC s i hN hcop H w hm J O G A t ι T R hr hnorm))
      (weightsAtNC s i hN hcop H w hm J O G A t ι T R
        (parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr)
        (idealReadAtNC s i hN hcop H w hm J O G A t ι T R hr hnorm)).character)
    (hCM : ∀ c, r c =
      (J.idealClasses (ThetaStage.zc (orbitsAtNC s i hN hcop H w hm J O G A t ι T R).param
        (ref, c))).val)
    (hπ : ∀ c, (PMAdelic.geometricInput J O G).specialize (r c) =
      StageKummer.reduceDatumNC s i t (show stageTest s.q i (n : ℤ) from A.detecting) (conjugate (StageKummer.chosenDatumNC t)
        (artinAtNC s i hN hcop H w hm J O G A t ι T R
          (parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr)
          (idealReadAtNC s i hN hcop H w hm J O G A t ι T R hr hnorm) c)))
set_option maxHeartbeats 1800000 in
/-- Assemble one actual admissible row. The reduced norm valuation is
stated only on the normalized representatives used for this row. -/
def datumAtNC : DatumAt (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
    (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  datumAtOfIdealReadNC s i hN hcop H w hm J O G A t ι T R
    (parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr)
    (idealReadAtNC s i hN hcop H w hm J O G A t ι T R hr hnorm)
    hSign hCusp ref r A.detecting ht hχF hCM hπ

end Row

end ZInQ.Manuscript.RC.O7Assemble
