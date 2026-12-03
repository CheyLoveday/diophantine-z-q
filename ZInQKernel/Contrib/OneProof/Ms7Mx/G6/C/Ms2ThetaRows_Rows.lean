import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_GoodRowWire_Row
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsThetaCM_RowCore

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Rows` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical Manifold
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
namespace ZInQ.Manuscript.RC.Ms2ThetaRows

open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM
open ZInQ.Manuscript.RC.GoodReduction (generic)
/-- **The analytic Hecke relation for `E_ℓ`** (PROVED): at a prime `q` such that `E_ℓ` has good
reduction at the place of `q`, the analytic parametrization of the newform of `E_ℓ` at the scale of
`I` satisfies the Hecke relation with eigenvalue `a_q(E_ℓ)`. -/
theorem analyticHecke_ENC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W)
    [NeZero (newformLevel (Ecurve ℓ))] [((EcurveZ ℓ)⁄ℚ).IsElliptic] {q : ℕ} (hq : q.Prime)
    (hgood : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      Rat.HeightOneSpectrum.natGenerator v = q →
      HasGoodReduction (v.adicCompletionIntegers ℚ) ((Ecurve ℓ).baseChange (v.adicCompletion ℚ))) :
    AnalyticHecke q (phiAn ((EcurveZ ℓ)⁄ℚ)
      (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ) (aqE ℓ q) := by
  have hLat : IsLatticeOf ((EcurveZ ℓ)⁄ℚ) I.Lat := (EcurveZ_baseChange ℓ).symm ▸ I.hLat
  have hcoe := coe_formOnModel (EcurveZ_baseChange ℓ) I.f
  have hcoeff : ∀ n, 0 < n → PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ))) =
        ((Ecurve ℓ).LFunction n : ℂ) := by
    intro n hn
    rw [hcoe, I.hf n hn]
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq q
  refine analyticHecke_phiAn hLat I.κ ?_ ?_ ?_ hq (aqE ℓ q) ?_
  · exact SlashInvariantFormClass.periodic_comp_ofComplex _
      (TauCeti.one_mem_strictPeriods_Gamma0_map _)
  · exact CuspFormClass.holo _
  · have : Fact (IsCusp OnePoint.infty (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (CongruenceSubgroup.Gamma0 (newformLevel ((EcurveZ ℓ)⁄ℚ))))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map _)⟩
    exact ModularFormClass.bdd_at_infty _
  · intro m hm
    have hrel := @LFunction_hecke_of_hasGoodReduction (Ecurve ℓ) v
      (by convert hgood v hv using 3; exact Subsingleton.elim _ _) q hv m hm
    have hqm : 0 < q * m := Nat.mul_pos hq.pos hm
    rw [hcoeff _ hqm, hcoeff _ hm]
    unfold aqE
    by_cases hd : q ∣ m
    · have hmq : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
      simp only [hd, ↓reduceIte] at hrel ⊢
      rw [hcoeff _ hmq]
      exact_mod_cast hrel
    · simp only [hd, ↓reduceIte] at hrel ⊢
      exact_mod_cast hrel

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
/-- **The tame exclusion** (statement): the exclusion set of the stages contains the primes of
`N φ(N)`. The repository's integral model `Pinned.Y0Level` of `Y₀(N)` is built only at detectors
`ℓ ∤ N φ(N)`; the manuscript uses only `ℓ₀ ∤ N` ("the specialization is legitimate because
`ℓ₀ ∤ N`", p. 112). This is the one hypothesis of the construction beyond the manuscript's. The
stage primes are chosen by Chebotarev outside a finite exclusion set, so it holds whenever that set
is enlarged by the finitely many primes of `φ(N)`. -/
def TameExclusionNC [NeZero (StageKummer.level ℓ)] : Prop :=
  (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B

variable [NeZero (StageKummer.level ℓ)] (hB : TameExclusionNC s)
/-- **The printed leaves at stage `i`** (definition): `StageRowLeaves` at the detector
`(s.q.stage i).p`, the level `N` of `E_ℓ`, the residue field of the chosen place. -/
abbrev StageLeavesAtNC (i : ℕ) : Type 1 :=
  StageRowLeaves (ModelGeneric5.stagePrime_five_leNC s i)
    (ModelGeneric5.stagePrime_not_dvd_tameNC s (levelPos (ℓ := ℓ)) hB i)
    (ModelGeneric5.two_le_level (levelPos (ℓ := ℓ)))
    (ResidueAt (StageKummer.placeNC s i)) (StageKummer.stage_mod_fourNC s i) (levelPos (ℓ := ℓ))
    (GoodRowWire.stage_coprimeNC s (levelPos (ℓ := ℓ)) hB i)

variable [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  {i : ℕ} (Λ : StageLeavesAtNC s hB i)
/-- **The good integral row at stage `i`** (definition): `GoodRowWire.stageRowNC` on the coarse
special fibre of the pinned model, with the identity as same-place map. -/
def rowAtNC : GoodRow (LocalIntegers (s.q.stage i).p) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (modelFibre Λ.hecke) (fixedMap (C := EcurveZ ℓ) π hQ) :=
  GoodRowWire.stageRowNC s (levelPos (ℓ := ℓ)) hB π hQ i (modelSamePlace Λ.hecke)

/-- **The Hecke packet of the row at a supersingular point** (definition), from the extended Hecke
correspondence of the printed leaves; its generic chart is the Hecke correspondence. -/
def packetAtNC (q : ℕ) (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p)
    (x : (modelFibre Λ.hecke).Point) (hx : x ∈ (modelFibre Λ.hecke).ss) :
    ActualHeckePacket (rowAtNC s hB π hQ Λ) q x where
  B := (Λ.hecke.packet q hq hg x hx).B
  smoothB := (Λ.hecke.packet q hq hg x hx).smoothB
  source := (Λ.hecke.packet q hq hg x hx).source
  target := (Λ.hecke.packet q hq hg x hx).target
  lift := (Λ.hecke.packet q hq hg x hx).lift
  source_eq := (Λ.hecke.packet q hq hg x hx).source_eq
  neighbour := (Λ.hecke.packet q hq hg x hx).neighbour
  divisor_eq := modelFibre_T Λ.hecke q hq hg x hx
  target_eq := (Λ.hecke.packet q hq hg x hx).target_eq
  chart := (Λ.hecke.packet q hq hg x hx).chart

end Stage

end ZInQ.Manuscript.RC.Ms2ThetaRows
