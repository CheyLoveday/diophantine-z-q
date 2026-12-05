import ZInQKernel.Contrib.OneProof.RC.O7Residual.At
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Residual_Artin
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_O7Assemble_At

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.O7Residual.At` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.O7Residual

open O7Assemble O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
section Row

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv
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
/-- The torus chart at the selected field uses the reference root and
affine generator of the orbit assembly definitionally. -/
abbrev chartAtNC :=
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  LocalTorus.localTorusChart _ A (selectedBasisNC s i hN hcop H w hm J O G A t) ι

/-- All orientation tuples have local realizations at the same generator. -/
abbrev realizationsAtNC :=
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  LocalTorus.hasLocalRealizations _ A (partnerSymbolNC s i H)
    (selectedBasisNC s i hN hcop H w hm J O G A t) ι

set_option maxHeartbeats 1400000 in
/-- The actual Picard parameters use the normalized class ideles. -/
theorem orbitReadAtNC :
    letI := (StageKummer.chosenDatumNC t).field
    letI := (StageKummer.chosenDatumNC t).nf
    OrbitRead _ A (supportBridgeAtNC s i hN hcop H w hm J O G A) (partnerSymbolNC s i H)
      (selectedBasisNC s i hN hcop H w hm J O G A t) ι
      (chartAtNC s i hN hcop H w hm J O G A t ι) (realizationsAtNC s i hN hcop H w hm J O G A t ι)
      (normalizedIdele m (partner_ne_zero H)) :=
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  orbitRead _ A (supportBridgeAtNC s i hN hcop H w hm J O G A) (partnerSymbolNC s i H)
    (selectedBasisNC s i hN hcop H w hm J O G A t) ι _ _ _
    (normalized_class m (partner_ne_zero H))

/-- The Artin label for the ordinary ideal class, independent of local
bases, norm valuations and the coefficient ring. -/
abbrev artinLabelAtNC :
    (supportAtNC s i hN hcop H w hm J O G A t).classGroup ≃
      DatumGalois (StageKummer.chosenDatumNC t) :=
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  letI := (StageKummer.chosenDatumNC t).nz
  (picOne (F := (StageKummer.chosenDatumNC t).K)).toEquiv.trans (ringClassArtinEquiv
    (CST.conductorOrder (StageKummer.chosenDatumNC t).K 1)).toEquiv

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
    (hCM : ∀ c, r c =
      (J.idealClasses (Visibility.ThetaStage.zc
        (orbitsAtNC s i hN hcop H w hm J O G A t ι
          (chartAtNC s i hN hcop H w hm J O G A t ι)
          (realizationsAtNC s i hN hcop H w hm J O G A t ι)).param (ref, c))).val)
    (hπ : ∀ c, (PMAdelic.geometricInput J O G).specialize (r c) =
      StageKummer.reduceDatumNC s i t (show stageTest s.q i (n : ℤ) from A.detecting)
        (conjugate (StageKummer.chosenDatumNC t) (artinLabelAtNC s i hN hcop H w hm J O G A t c)))
set_option maxHeartbeats 850000 in
set_option maxRecDepth 1600 in
/-- All five fields of one actual admissible row. The only additional
row hypotheses beyond the fixed signs and cusp identities are the
selector and the pointwise CM identifications. -/
def datumAtActualNC : DatumAt (actualStageNC s i hN hcop H w hm J O G) (n : ℤ)
    (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) := by
  letI := (StageKummer.chosenDatumNC t).field
  letI := (StageKummer.chosenDatumNC t).nf
  let S := actualStageNC s i hN hcop H w hm J O G
  let Q := selectedBasisNC s i hN hcop H w hm J O G A t
  let T := chartAtNC s i hN hcop H w hm J O G A t ι
  let R := realizationsAtNC s i hN hcop H w hm J O G A t ι
  let hr := orbitReadAtNC s i hN hcop H w hm J O G A t ι
  let z := tupleBase S A (supportBridgeAtNC s i hN hcop H w hm J O G A) Q ι R (fun _ => false)
  let P := parametrizationAtNC s i hN hcop H w hm J O G A t ι T R hr
  have hn (c : ClassGroup (𝓞 (StageKummer.chosenDatumNC t).K)) (p : Adelic.Prime) :
      Padic.valuation (TorusWeights.localNrd p ((P.embedIdeles (P.idele c)).val p) :
        ℚ_[p.val]) = ((Ideal.absNorm (coprimeIdeal m (partner_ne_zero H) c).val).factorization
        p.val : ℤ) :=
    normalized_norm_valuation S.mod_four hN Q ι (referenceUnit_sphere S A Q ι).1
      T z.val z.prop m (partner_ne_zero H) c p
  let J' := idealReadAtNC s i hN hcop H w hm J O G A t ι T R hr hn
  have hlabel :
      artinAtNC s i hN hcop H w hm J O G A t ι T R P J' = artinLabelAtNC s i hN hcop H w hm J O G A t := by
    rfl
  have hπ' (c : (supportAtNC s i hN hcop H w hm J O G A t).classGroup) :
      (PMAdelic.geometricInput J O G).specialize (r c) =
        StageKummer.reduceDatumNC s i t (show stageTest s.q i (n : ℤ) from A.detecting)
          (conjugate (StageKummer.chosenDatumNC t) (artinAtNC s i hN hcop H w hm J O G A t ι T R P J' c)) := by
    rw [hlabel]
    exact hπ c
  have hχ := artinMatchAtNC s i hN hcop H w hm J O G A t ι T R P J'
  exact O7Assemble.datumAtNC s i hN hcop H w hm J O G A t ι T R hr hn
    hSign hCusp ref r ht hχ hCM hπ'

end Row

end ZInQ.Manuscript.RC.O7Residual
