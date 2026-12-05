import ZInQKernel.Contrib.OneProof.ThetaSide.Actual
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Rebind
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AtkinPin_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.ThetaSide.Actual` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin
section Scale

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
/-- The rational parametrization at the scale of `I` exists on the model of the stages, with its
complex chart (PROVED, from `AtkinRational.algebraicParametrizationAtScale_atInfinity`). -/
theorem exists_scaleParamNC (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    ∃ (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶
        Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
      (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ),
      ∀ τ : UpperHalfPlane, projectiveValue
        (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
          phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ))
            I.Lat I.κ τ := by
  let := I.hE
  obtain ⟨u, hu, _, hchart, hzero⟩ :=
    AtkinRational.algebraicParametrizationAtScale_atInfinity I.f I.hf I.hLat I.hκ hr
  obtain ⟨v, hv, hvchart, -⟩ := transportNormalization' (EcurveZ_baseChange ℓ)
    (f := I.f) ⟨u, hu, hchart, hzero⟩
  exact ⟨v, hv, hvchart⟩

/-- The chosen rational parametrization at the scale of `I`. -/
def scaleπNC (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading :=
  (exists_scaleParamNC I hr).choose

theorem scaleQNC (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    scaleπNC I hr ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) =
      (X0Model3.model (StageKummer.level ℓ)).overQ :=
  (exists_scaleParamNC I hr).choose_spec.choose

theorem scale_anNC (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (τ : UpperHalfPlane) :
    projectiveValue
      (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp (scaleπNC I hr)
        (scaleQNC I hr)).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ))
        I.Lat I.κ τ :=
  (exists_scaleParamNC I hr).choose_spec.choose_spec τ

variable (F : ConsumerNewformNC I)
/-- The consumer's newform on the integral equation of the stages. -/
abbrev formAtNC := transportNewform (EcurveZ_baseChange ℓ) F.form F.trivial

variable (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)
include hr han in
/-- A map with the chart of the rational scale is based (PROVED; rigidity against the based
parametrization of `AtkinRational`). -/
theorem stageZero'NC :
    projectiveValue ((AtkinPin.infinityPoint (StageKummer.level ℓ)).val ≫ π) = 0 := by
  let := I.hE
  have h := AtkinRational.algebraicParametrizationAtScale_atInfinity I.f I.hf I.hLat I.hκ hr
  obtain ⟨u, hu, _, hchart, hzero⟩ := h
  obtain ⟨v, hv, hvchart, hvzero⟩ := transportNormalization' (EcurveZ_baseChange ℓ)
    (f := I.f) ⟨u, hu, hchart, hzero⟩
  obtain ⟨τ, ht⟩ := AtkinRational.exists_dominant_chart (StageKummer.level ℓ)
  have : IsDominant ((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).val := ht
  have : IsReduced (X0Model3.model (StageKummer.level ℓ)).X := by
    let := (X0Model3.model (StageKummer.level ℓ)).integral
    infer_instance
  have : IsProper (projectiveOverQ ((EcurveZ ℓ)⁄ℚ)) := by
    unfold projectiveOverQ
    have := ZInQ.Contrib.RC53Assist.IsogenyScheme.isProper_proj ((EcurveZ ℓ)⁄ℚ)
    infer_instance
  have hpt := AtkinRational.projectiveValue_injective_of_origin ((EcurveZ ℓ)⁄ℚ)
    _ hvzero ((han τ).trans (hvchart τ).symm)
  have he : π = v := ext_of_isDominant_of_isSeparated
    (projectiveOverQ ((EcurveZ ℓ)⁄ℚ)) (hQ.trans hv.symm)
    ((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).val hpt
  exact he.symm ▸ hvzero

include hr han in
/-- The map is the fixed-scale parametrization of the consumer's newform (PROVED). -/
theorem normalized'NC :
    FixedAtScale (fixedMap (C := EcurveZ ℓ) π hQ)
      (formAtNC I F).1 (formAtNC I F).2.val I.Lat I.κ where
  lattice := (EcurveZ_baseChange ℓ).symm ▸ I.hLat
  chart τ := by
    rw [(formAtNC I F).2.property.1, F.eq_form]
    exact han τ
  zero := stageZero'NC I hr π hQ han

end Scale

section Selection

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
/-- The selected datum at the natural index of an admissible row, from row-total selection. -/
def selectedRowNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    {t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((D.toNat : ℤ) * W.hstar) 1 W.hstar //
      I.selG (D.toNat : ℤ) = some t} :=
  have hglue := StageSelector.preparedGlue_of_withStages s.hstages.withStages_eq
  have hpos : 0 < D := (I.hprep D (hglue i D hD)).1
  have hprep : W.prepared (D.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hpos.le]
    exact hglue i D hD
  ⟨(I.selG (D.toNat : ℤ)).get (sel _ hprep), (Option.some_get _).symm⟩

end Selection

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
/-- The signed special fibre of each good row at the consumer's Atkin–Lehner signs. -/
abbrev signedRowNC (i : ℕ) :=
  (G i).specialFibre (normalized'NC I F hr π hQ han) (formAtNC I F).2.property.2 (relations i)

/-- The special fibre with the signs forgotten. -/
abbrev fibreRowNC (i : ℕ) := (signedRowNC I s F hr π hQ han G relations i).toSpecialFibre

include cusps in
/-- The cusp translation is killed in the geometry of the actual family (PROVED). -/
theorem hCuspRowNC (i : ℕ) (j : Fin (StageKummer.level ℓ).primeFactors.card) :
    L • (PMAdelic.geometry (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i)).cusp (levelPrime _ j).val = 0 := by
  rw [(G i).cusp_eq_translation (J i) (O i) (normalized'NC I F hr π hQ han)
    (formAtNC I F).2.property.2 (relations i)]
  exact (G i).translation_killed (cusps.2 i) ((G i).based (stageZero'NC I hr π hQ han))
    (movingCusps _) cusps.1 _
    (levelPrime _ j).prop (levelPrime_exp hN j)

variable (sel : ∀ D, W.prepared D → (I.selG D).isSome)
section RowReferenceNC

variable (i : ℕ) (D : ℤ) (hD : W.admissible i D)
/-- **The selected-row inputs** at an admissible row: the embedding of the selected field into
the quaternion algebra of the stage, the reference orientation, the coarse CM reductions, their
identification with the reference orbit, and the integral CM diagram. -/
structure RowReferenceNC where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatumNC (I := I) (D := (D.toNat : ℤ))
      (selectedRowNC s sel i D hD).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRowNC s sel i D hD).val
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    (supportAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRowNC s sel i D hD).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i)) S A t embedding
        (chartAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
          (adaptOperators (O i)) S A t embedding)
        (realizationsAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
          (adaptOperators (O i)) S A t embedding)).param (ref, c))).val
  /-- Comparison with the actual geometric source and elliptic lifts. -/
  diagram : let t := (selectedRowNC s sel i D hD).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    CMDiagram (C := EcurveZ ℓ) (StageKummer.chosenDatumNC (I := I) (D := (D.toNat : ℤ)) t)
      (StageKummer.placeNC s i)
      (StageKummer.chosenDatumPlaceNC s i t
        (show stageTest s.q i (D.toNat : ℤ) from A.detecting))
      (StageKummer.goodAtNC s i) π hQ (G i) r
      (artinLabelAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i)) S A t)

/-- The pointwise specialization premise, from the integral CM diagram (PROVED). -/
theorem hpiRowNC (P : RowReferenceNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    let t := (selectedRowNC s sel i D hD).val
    let S := fibreRowNC I s F hr π hQ han G relations i
    let A := admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations) i D hD
    ∀ c, (PMAdelic.geometricInput (adaptComparison (J i)) (adaptOperators (O i)) S).specialize
        (.inl (P.r c)) =
      StageKummer.reduceDatumNC s i t (show stageTest s.q i (D.toNat : ℤ) from A.detecting)
        (conjugate (StageKummer.chosenDatumNC (I := I) (D := (D.toNat : ℤ)) t)
          (artinLabelAtNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
            (adaptOperators (O i)) S A t c)) :=
  fun c => by
    rw [(G i).specialize_eq_value (J i) (O i) (normalized'NC I F hr π hQ han)
      (formAtNC I F).2.property.2 (relations i)]
    exact hpi_of_cmDiagram (C := EcurveZ ℓ) _ _ _ _ π hQ (G i) P.r _ P.diagram han c

/-- The point inputs of the actual row at the selected datum (definition). -/
def pointsRowNC (P : RowReferenceNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    PointInputsNC s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRowNC I s F hr π hQ han G relations i)
      (admissibleNatAtNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
        (fibreRowNC I s F hr π hQ han G relations) i D hD) where
  t := (selectedRowNC s sel i D hD).val
  embedding := P.embedding
  ref := P.ref
  r := fun c => .inl (P.r c)
  ht := (selectedRowNC s sel i D hD).property
  hCM := fun c => congrArg Sum.inl (P.hCM c)
  hπ := hpiRowNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD P

end RowReferenceNC

variable (refs : ∀ i D (hD : W.admissible i D),
  RowReferenceNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)
/-- **The actual theta stages** (definition): `O7Assemble.actualFamilyNC` at the special fibres of
the good rows, with coefficients in `Coefficients hN (H 0) F.signs`. -/
abbrev actualStagesNC (i : ℕ) :
    StageAt (Coefficients hN (H 0) F.signs) (StageKummer.level ℓ) (W.Mθ i) hN (-W.hstar) :=
  actualFamilyNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
    (fibreRowNC I s F hr π hQ han G relations) i

/-- **The actual rows** (definition): `AtkinSign.actualRowFamilyNC` at the reference data, read
at the wiring index. -/
abbrev actualRowsAtNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations i) D
      (lamOf W.Mθ L I.selG s.ev i D) :=
  actualRowsNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
    (fibreRowNC I s F hr π hQ han G relations)
    (AtkinSign.actualRowFamilyNC s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (signedRowNC I s F hr π hQ han G relations)
      (hCuspRowNC I s F hr π hQ han hN hcop J O G relations cusps)
      (fun i D hD => pointsRowNC I s F hr π hQ han hN hcop H hm J O G relations sel i D hD
        (refs i D hD))) i D hD

omit [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- The coefficient ring detects divisibility by powers of two over `ℤ` (PROVED). -/
theorem contractAtNC (i : ℕ) (n : ℤ) :
    (2 : Coefficients hN (H 0) F.signs) ^ W.Mθ i ∣ (n : Coefficients hN (H 0) F.signs) →
      (2 : ℤ) ^ W.Mθ i ∣ n :=
  ring_two (coefficientPlace hN (H 0) F.signs) (coefficientPlace_over_two hN (H 0) F.signs)
    (W.Mθ i) n

/-- **The theta side of the actual stages** (definition), on the data with `aθ` bound after
staging at `ω = ω(N)`. -/
def rowThetaNC : ThetaSide (boundDataNC s (StageKummer.level ℓ)).toRCData
    (Coefficients hN (H 0) F.signs) :=
  boundThetaSideNC s (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations)
    (actualRowsAtNC I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (contractAtNC I s F hN H)

/-- **The odd staged instance at the actual stages** (definition). -/
def rowOddNC (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) :
    OddStagedInstanceNC (boundDataNC s (StageKummer.level ℓ)) :=
  boundOddNC s (actualStagesNC I s F hr π hQ han hN hcop H hm J O G relations)
    (actualRowsAtNC I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (contractAtNC I s F hN H) hL hsign

end Glue

end ZInQ.Manuscript.RC.ThetaBound
