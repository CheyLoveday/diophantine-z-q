import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Prints
import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Analytic

/-!
# The good integral rows and their Hecke packets at the stages

Manuscript, Proposition F.2 (proof, p. 112). At a stage setup `s` whose exclusion set contains the
primes of `N φ(N)` (`TameExclusion`), at every stage `i` with detector `p = (s.q.stage i).p`:

* `rowAt`: the good integral row is `GoodRowWire.stageRow` on the coarse special fibre of the pinned
  model, with the identity as same-place map (definition). Every field is the actual object of
  its construction: the pinned model `Pinned.Y0Level` (smooth, `printedGoodReduction_holds`), its generic source,
  the integral Atkin–Lehner operators, and the good cubic of `E_ℓ` over `ℤ_(p)` with its Néron
  property (`printedNeronExtension_holds`).
* `rowAt_read` (PROVED, `rfl`): the reading of the row is `ModelTarget.read`, the reading of the
  Weierstrass reduction; `rowAt_read_coord` (PROVED): at a special point given in a chart of the
  good cubic by projective coordinates `v`, the reading is the point of the reduced equation with
  those coordinates.
* `packetAt`: the Hecke packet of the row at a supersingular point, from the extended Hecke
  correspondence; its generic chart is the Hecke correspondence (definition).
* `relationsAt`: the Hecke packets of the row with eigenvalue `a_q(E_ℓ)` (definition); the Hecke
  identity of every packet is proved from the chart (`heckeIdentity_of_chart`), the analytic Hecke
  relation (`analyticHecke_E`, PROVED at the primes of good reduction) and detection by complex
  points on the generic chart.
-/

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

/-! ## The analytic Hecke relation of the parametrization of `E_ℓ` -/

/-- **The analytic Hecke relation for `E_ℓ`** (PROVED): at a prime `q` such that `E_ℓ` has good
reduction at the place of `q`, the analytic parametrization of the newform of `E_ℓ` at the scale of
`I` satisfies the Hecke relation with eigenvalue `a_q(E_ℓ)`. -/
theorem analyticHecke_E {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W)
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

/-! ## The stage parameters -/

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)

/-- **The tame exclusion** (statement): the exclusion set of the stages contains the primes of
`N φ(N)`. The repository's integral model `Pinned.Y0Level` of `Y₀(N)` is built only at detectors
`ℓ ∤ N φ(N)`; the manuscript uses only `ℓ₀ ∤ N` ("the specialization is legitimate because
`ℓ₀ ∤ N`", p. 112). This is the one hypothesis of the construction beyond the manuscript's. The
stage primes are chosen by Chebotarev outside a finite exclusion set, so it holds whenever that set
is enlarged by the finitely many primes of `φ(N)`. -/
def TameExclusion [NeZero (StageKummer.level ℓ)] : Prop :=
  (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.B

variable [NeZero (StageKummer.level ℓ)] (hB : TameExclusion s)

/-- **The printed leaves at stage `i`** (definition): `StageRowLeaves` at the detector
`(s.q.stage i).p`, the level `N` of `E_ℓ`, the residue field of the chosen place. -/
abbrev StageLeavesAt (i : ℕ) : Type 1 :=
  StageRowLeaves (ModelGeneric5.stagePrime_five_le s i)
    (ModelGeneric5.stagePrime_not_dvd_tame s (levelPos (ℓ := ℓ)) hB i)
    (ModelGeneric5.two_le_level (levelPos (ℓ := ℓ)))
    (ResidueAt (StageKummer.place s i)) (StageKummer.stage_mod_four s i) (levelPos (ℓ := ℓ))
    (GoodRowWire.stage_coprime s (levelPos (ℓ := ℓ)) hB i)

variable [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  {i : ℕ} (Λ : StageLeavesAt s hB i)

/-- **The good integral row at stage `i`** (definition): `GoodRowWire.stageRow` on the coarse
special fibre of the pinned model, with the identity as same-place map. -/
def rowAt : GoodRow (LocalIntegers (s.q.stage i).p) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (modelFibre Λ.hecke) (fixedMap (C := EcurveZ ℓ) π hQ) :=
  GoodRowWire.stageRow s (levelPos (ℓ := ℓ)) hB π hQ i (modelSamePlace Λ.hecke)

/-- **The reading of the row is the Weierstrass reduction** (PROVED, `rfl`): it is
`ModelTarget.read` of the good cubic of `E_ℓ` over `ℤ_(p)`. -/
theorem rowAt_read : (rowAt s hB π hQ Λ).read =
    ModelTarget.read (s.q.stage i).p (EcurveZ ℓ) (ResidueAt (StageKummer.place s i))
      (ModelGeneric5.stagePrime_five_le s i) (StageKummer.goodAt s i) :=
  rfl

/-- **The reading in Weierstrass coordinates** (PROVED): if a special point of the good cubic is
given in the `i₀`-th chart by projective coordinates `v` over the residue field, the reading of the
row is the point of the reduced equation `E_ℓ mod p` with coordinates `v`. -/
theorem rowAt_read_coord
    (y : PMQuotient.residueSource (s.q.stage i).p (ResidueAt (StageKummer.place s i)) ⟶
      (ModelTarget.special (s.q.stage i).p).obj (ModelTarget.detE (s.q.stage i).p (EcurveZ ℓ)))
    (v : Fin 3 → ResidueAt (StageKummer.place s i))
    (hv : ((ModelTarget.detW (s.q.stage i).p (EcurveZ ℓ)).toProjective.map
      (ModelTarget.resRing (s.q.stage i).p (ResidueAt (StageKummer.place s i)))).Equation v)
    (i₀ : Fin 3) (hi : IsUnit (v i₀))
    (h : y.left ≫ Limits.pullback.fst (ModelTarget.detE (s.q.stage i).p (EcurveZ ℓ)).hom
        (Spec.map (CommRingCat.ofHom (ModelNeron.closed (s.q.stage i).p))) =
      ModelTarget.chartMorphism (ModelTarget.detW (s.q.stage i).p (EcurveZ ℓ))
        (ModelTarget.resRing (s.q.stage i).p (ResidueAt (StageKummer.place s i))) v hv i₀ hi) :
    ((rowAt s hB π hQ Λ).read y).toAdd =
      Projective.Point.toAffine
        ((ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)⁄(ResidueAt (StageKummer.place s i))).toProjective
        v := by
  rw [rowAt_read]
  exact (ModelTarget.read_apply _ _ _ _ _ y).trans (ModelTarget.readFun_eq y v hv i₀ hi h)

/-- **The Hecke packet of the row at a supersingular point** (definition), from the extended Hecke
correspondence of the printed leaves; its generic chart is the Hecke correspondence. -/
def packetAt (q : ℕ) (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p)
    (x : (modelFibre Λ.hecke).Point) (hx : x ∈ (modelFibre Λ.hecke).ss) :
    ActualHeckePacket (rowAt s hB π hQ Λ) q x where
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

/-- **The Hecke packets of the row with the eigenvalue `a_q(E_ℓ)`** (definition). The Hecke
identity of each packet is proved from its chart (`heckeIdentity_of_chart`), from the analytic Hecke
relation at `q` and from detection by complex points on its generic chart. -/
def relationsAt {Φ : UpperHalfPlane → (((EcurveZ ℓ)⁄ℚ).baseChange ℂ).toAffine.Point}
    (hΦ : ∀ τ, projectiveValue (((X0Branch.model (StageKummer.level ℓ)).complexPoint τ).val ≫
      (fixedMap (C := EcurveZ ℓ) π hQ).left) = Φ τ)
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading, projectiveValue o = 0)
    (hAn : ∀ q, q.Prime → ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p →
      AnalyticHecke q Φ (aqE ℓ q))
    (hdet : ∀ q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
      (hx : x ∈ (modelFibre Λ.hecke).ss),
      ComplexPointsDetect ((generic _ ℚ).obj (Λ.hecke.packet q hq hg x hx).B)
        (rowAt s hB π hQ Λ).genericE) :
    (rowAt s hB π hQ Λ).Relations (aqE ℓ) where
  hecke q hq hg x hx := (packetAt s hB π hQ Λ q hq hg x hx).toHeckePacket
  eigen q hq hg x hx := heckeIdentity_of_chart (rowAt s hB π hQ Λ)
    (packetAt s hB π hQ Λ q hq hg x hx) hΦ (hAn q hq hg) (hdet q hq hg x hx) ho

end Stage

end ZInQ.Manuscript.RC.Ms2ThetaRows
