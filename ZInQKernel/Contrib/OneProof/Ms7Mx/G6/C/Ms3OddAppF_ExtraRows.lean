import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2OddSide_Sieve

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRows` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin
attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv GoodRow.specialFibre
section Glue

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) {L : ℕ} (s : StageKummer.SetupNC I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewformNC I) (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)
  {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) ℚ]
  {m : ℕ} (hN : 0 < StageKummer.level ℓ)
  (hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p)
  (H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p)
  (hm : (m : ℤ) = -W.hstar) {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_fourNC s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.placeNC s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L)
  {Sunit : Finset ℕ}
  (hSunit : ∀ p : ℕ, p.Prime → p ∣ 2 * m * StageKummer.level ℓ → p ∈ Sunit)
include hSunit in
/-- **The support record at an index of the intrinsic odd filter** (PROVED): the record
`AdmissibleD` of the actual stage, exactly as `O7Assemble.admissibleAtNC` builds it, from the
intrinsic filter instead of admissibility. -/
theorem admOddNC (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ))
    (ht : stageTest s.q i (n : ℤ)) :
    AdmissibleD (actualStageNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i)) (n : ℤ) := by
  have hprep := prepared_of_filter hm hSunit hp
  have hg := I.hgp
  have hN_eq : CST.newformLevel (Ecurve ℓ) = StageKummer.level ℓ := by
    rw [StageKummer.level, EcurveZ_baseChange]
  have hm' : -((actualStageNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
      (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i)).weights.m : ℤ) = W.hstar := by
    change -(m : ℤ) = W.hstar
    rw [hm, neg_neg]
  exact admissible_of_prepared hN_eq (hm'.symm ▸ hprep) (hm'.symm ▸ hg) ht

variable (selOdd : ∀ i (n : ℕ), positivePrepared Sunit (n : ℤ) → stageTest s.q i (n : ℤ) →
  (I.selG (n : ℤ)).isSome)
/-- **The selected datum at an index of the intrinsic odd filter** (definition), from the
selection condition `selOdd` (the genus selection has a value at every index of the intrinsic odd
filter; same kind as `sel`). -/
def selectedRowOddNC (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ))
    (ht : stageTest s.q i (n : ℤ)) :
    {t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((n : ℤ) * W.hstar) 1 W.hstar //
      I.selG (n : ℤ) = some t} :=
  ⟨(I.selG (n : ℤ)).get (selOdd i n hp ht), (Option.some_get _).symm⟩

section RowReferenceNC

variable (i : ℕ) (n : ℕ) (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ))
/-- **The selected-row inputs at an index of the intrinsic odd filter**: the same fields as
`ThetaBound.RowReferenceNC` (the embedding of the selected field into the quaternion algebra of the
stage, Voight, *Quaternion Algebras*, Prop. 14.6.7, UNREAD; the reference orientation; the coarse
CM reductions and their identification with the reference orbit, Cornut–Jetchev Cor. 4.1 and
§3.6, UNREAD; the integral CM diagram, Cornut–Jetchev §4.10, UNREAD, and the manuscript's CM
reduction data), at the selected datum `selectedRowOddNC` and the support record
`admOddNC`, indexed by membership in the intrinsic odd filter. -/
structure RowReferenceOddNC where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatumNC (I := I) (D := (n : ℤ))
      (selectedRowOddNC I s selOdd i n hp ht).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRowOddNC I s selOdd i n hp ht).val
    let A := admOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    (supportAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRowOddNC I s selOdd i n hp ht).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
          A t embedding
        (chartAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i)) S
            A t embedding)
        (realizationsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
            (O i)) S A t
          embedding)).param (ref, c))).val
  /-- Comparison with the actual geometric source and elliptic lifts. -/
  diagram : let t := (selectedRowOddNC I s selOdd i n hp ht).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    CMDiagram (C := EcurveZ ℓ) (StageKummer.chosenDatumNC (I := I) (D := (n : ℤ)) t)
      (StageKummer.placeNC s i)
      (StageKummer.chosenDatumPlaceNC s i t
        (show stageTest s.q i (n : ℤ) from A.detecting))
      (StageKummer.goodAtNC s i) π hQ (G i) r
      (artinLabelAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O
          i)) S A t)

/-- The pointwise specialization premise, from the integral CM diagram (PROVED; the proof of
`ThetaBound.hpiRowNC`). -/
theorem hpiOddNC
    (P : RowReferenceOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht) :
    let t := (selectedRowOddNC I s selOdd i n hp ht).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht
    ∀ c, (PMAdelic.geometricInput (adaptComparison (J i)) (adaptOperators (O i)) S).specialize
        (.inl (P.r c)) =
      StageKummer.reduceDatumNC s i t (show stageTest s.q i (n : ℤ) from A.detecting)
        (conjugate (StageKummer.chosenDatumNC (I := I) (D := (n : ℤ)) t)
          (artinLabelAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators
              (O i)) S A t c)) :=
  fun c => by
    rw [(G i).specialize_eq_value (J i) (O i) (normalized'NC I F hr π hQ han)
      (formAtNC I F).2.property.2 (relations i)]
    exact hpi_of_cmDiagram (C := EcurveZ ℓ) _ _ _ _ π hQ (G i) P.r _ P.diagram han c

/-- **The actual row at an index of the intrinsic odd filter** (definition):
`O7Residual.datumAtActualNC` at the support record `admOddNC`, the selected datum `selectedRowOddNC`
and the point inputs of `RowReferenceOddNC`; the signs are those of the signed special fibre and the
cusp translation is killed (`hCuspRowNC`). -/
def datumOddNC
    (P : RowReferenceOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht) :
    DatumAt (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations i) (n : ℤ)
      (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  datumAtActualNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
    (fibreRowNC I s F hr π hQ han G relations i)
    (admOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit i n hp ht)
    (selectedRowOddNC I s selOdd i n hp ht).val P.embedding (fun _ => rfl)
    (hCuspRowNC I s F hr π hQ han hN hcop J O G relations cusps i) P.ref (fun c => .inl (P.r c))
    (selectedRowOddNC I s selOdd i n hp ht).property (fun c => congrArg Sum.inl (P.hCM c))
    (hpiOddNC I s F hr π hQ han hN hcop H hm J O G relations hSunit selOdd i n hp ht P)

end RowReferenceNC

end Glue

section Faithful

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithfulNC I s) {Sunit : Finset ℕ}
  (hSunit : ∀ p : ℕ, p.Prime → p ∣ 2 * Φ.m * StageKummer.level ℓ → p ∈ Sunit)
  (selOdd : ∀ i (n : ℕ), positivePrepared Sunit (n : ℤ) → stageTest s.q i (n : ℤ) →
    (I.selG (n : ℤ)).isSome)
/-- **The extended row references of a faithful input** (interface): `RowReferenceOddNC` at every
extra index of the intrinsic odd filter (in the filter, not an admissible row), at the inputs of
`Φ`. -/
abbrev RefsOddNC : Type :=
  ∀ i (n : ℕ) (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ)),
    ¬ W.admissible i (n : ℤ) →
    RowReferenceOddNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop
      Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations hSunit selOdd i n hp ht

/-- **The actual row of `Φ` at an extra index** (definition). -/
def rowOddAtNC (refsOdd : RefsOddNC Φ hSunit selOdd) (i : ℕ) (n : ℕ)
    (hp : positivePrepared Sunit (n : ℤ)) (ht : stageTest s.q i (n : ℤ))
    (hw : ¬ W.admissible i (n : ℤ)) :
    DatumAt (Φ.stage i) (n : ℤ) (lamOf W.Mθ L I.selG s.ev i (n : ℤ)) :=
  datumOddNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr) (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm
    Φ.J Φ.O Φ.G Φ.relations ⟨Φ.elkik, Φ.kills⟩ hSunit selOdd i n hp ht (refsOdd i n hp ht hw)

/-- **(O.7) at the extra indices, transported to any datum with the same stage** (PROVED): for a
datum `W'` with the precision, `h_*` and bound coefficient of `Φ` at `θ`, whose admissible rows
contain those of `W`, a theta side `T` with the coefficients of `Φ.theta` at `θ`, and a label data
whose odd filter at `θ` is `positivePrepared Sunit ∧ stageTest`, the field `ext` holds. The root
of unity is the reference phase of the actual row at the index. -/
theorem oddFilterCoeff_of_rows'NC (refsOdd : RefsOddNC Φ hSunit selOdd) {W' : WData ℓ}
    (D : AddressGenuine.LabelData W') (T : Visibility.ThetaSide W'.toRCData Φ.Coeff) (θ : ℕ)
    (hT : ∀ x, Visibility.thetaCoeff (T.S θ) x = Visibility.thetaCoeff (Φ.theta.S θ) x)
    (hM : W'.Mθ θ = W.Mθ θ) (hh : W'.hstar = W.hstar)
    (haθ : ∀ d : ℤ, W'.aθ θ d = (boundDataNC s (StageKummer.level ℓ)).aθ θ d)
    (hadm : ∀ d : ℤ, W.admissible θ d → W'.admissible θ d)
    (hD : ∀ d : ℤ, D.oddAdmissible θ d ↔ positivePrepared Sunit d ∧ stageTest s.q θ d) :
    MsOddModel.OddFilterCoeff D T θ := by
  intro n _ ho hw
  obtain ⟨hp, ht⟩ := (hD n).mp ho
  let Y := rowOddAtNC Φ hSunit selOdd refsOdd θ n hp ht (fun h => hw (hadm _ h))
  refine ⟨Y.weights.phase Y.reference, MsOddModel.TorusWeights_phase_twoPower _ _, ?_⟩
  have hY := Y.representative
  rw [hT, hM, hh, haθ]
  have hm' : ((Φ.stage θ).weights.m : ℤ) = -W.hstar := Φ.hm
  have e : ((((Φ.stage θ).weights.m : ℤ) * (n : ℤ) : ℤ) : ℚ) = ((-W.hstar * (n : ℤ) : ℤ) : ℚ) := by
    rw [hm']
  rw [← e]
  exact hY

end Faithful

end ZInQ.Contrib.OneProof.Ms3OddAppF
