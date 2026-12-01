import ZInQKernel.Contrib.OneProof.ThetaSide.Rebind
import ZInQKernel.Contrib.OneProof.RC.PMWire.Assembly

/-!
# The actual theta stages and rows for any staged setup

The (O.7) chain of the repository (the actual stage `O7Assemble.actualFamily`, the actual rows
`AtkinSign.actualRowFamily` / `O7Residual.actualRowFamily`, and the integral-model glue of
`PMWire`) is stated for a general setup `s : StageKummer.Setup I L` except at its last step,
`PMWire.oddStagedOfGoodRows`, which is fixed to one genus instance and one data record. This
file states the `PMWire` glue for an arbitrary genus instance `I` and setup `s`, so that it
applies to the setup of the built staged setup of the odd leaf. The added hypotheses are:

* `hr`: the scale `κ` of `I` is rational (needed for the based rational parametrization);
* `sel`: the genus selection has a value at every prepared parameter (row-total selection);
* `O`: the operator comparison `PMAdelic.OperatorComparison` at each stage, over the class-set
  comparison `J` (ELLIOT: the Hecke, Atkin–Lehner and Frobenius comparisons of tex 8480–8492
  and 9331–9358, asserted in the manuscript). It is the operator half of the former single
  comparison input, which the repository now states separately from `J`; it is not derived here.

Then `actualStages` is `O7Assemble.actualFamily` at the signed special fibres of the good rows,
`actualRows` are the rows of `AtkinSign.actualRowFamily` at the reference data, and `rowTheta`
is `boundThetaSide` at them. Its stage is `(actualFamily …).visibility` by definition
(`rowTheta_S`), its coefficient congruence comes from the rows, and `aθ` is bound after staging
with `ω = ω(N)` for the level `N` of `E_ℓ`.

The scale parametrization is chosen from its existence (`scaleπ`): it is the based map at the
rational scale of `I`, not free data.
-/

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

/-! ## The based parametrization at a rational scale -/

/-- Transport of the normalized map along the equality of rational curves. -/
theorem transportNormalization' {E : WeierstrassCurve ℚ} {C : WeierstrassCurve ℤ}
    (e : C⁄ℚ = E) [E.IsElliptic] [(C⁄ℚ).IsElliptic]
    [NeZero (newformLevel E)] [NeZero (newformLevel (C⁄ℚ))]
    {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel E) :
      Subgroup (GL (Fin 2) ℝ)) 2} {Lat : PeriodPair} {κ : ℂ}
    (h : ∃ (u : (X0Branch.model (newformLevel E)).X ⟶ Proj E.toProjective.grading)
      (hu : u ≫ projectiveOverQ E = (X0Branch.model (newformLevel E)).overQ),
      (∀ τ : UpperHalfPlane, projectiveValue
        (((X0Branch.model (newformLevel E)).complexPoint τ).comp u hu).val =
          phiAn E f Lat κ τ) ∧
      projectiveValue ((AtkinPin.infinityPoint (newformLevel E)).val ≫ u) = 0) :
    ∃ (u : (X0Model3.model (newformLevel (C⁄ℚ))).X ⟶ Proj (C⁄ℚ).toProjective.grading)
      (hu : u ≫ projectiveOverQ (C⁄ℚ) = (X0Model3.model (newformLevel (C⁄ℚ))).overQ),
      (∀ τ : UpperHalfPlane, projectiveValue
        (((X0Model3.model (newformLevel (C⁄ℚ))).complexPoint τ).comp u hu).val =
          phiAn (C⁄ℚ) (StageKummer.formOnModel (f := f) e) Lat κ τ) ∧
      projectiveValue ((AtkinPin.infinityPoint (newformLevel (C⁄ℚ))).val ≫ u) = 0 := by
  subst E
  exact h

section Scale

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]

/-- The rational parametrization at the scale of `I` exists on the model of the stages, with its
complex chart (PROVED, from `AtkinRational.algebraicParametrizationAtScale_atInfinity`). -/
theorem exists_scaleParam (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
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
def scaleπ (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading :=
  (exists_scaleParam I hr).choose

theorem scaleQ (hr : ∃ c : ℚ, (c : ℂ) = I.κ) :
    scaleπ I hr ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) =
      (X0Model3.model (StageKummer.level ℓ)).overQ :=
  (exists_scaleParam I hr).choose_spec.choose

theorem scale_an (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (τ : UpperHalfPlane) :
    projectiveValue
      (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp (scaleπ I hr)
        (scaleQ I hr)).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ))
        I.Lat I.κ τ :=
  (exists_scaleParam I hr).choose_spec.choose_spec τ

variable (F : ConsumerNewform I)

/-- The consumer's newform on the integral equation of the stages. -/
abbrev formAt := transportNewform (EcurveZ_baseChange ℓ) F.form F.trivial

variable (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  (han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ)

include hr han in
/-- A map with the chart of the rational scale is based (PROVED; rigidity against the based
parametrization of `AtkinRational`). -/
theorem stageZero' :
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
theorem normalized' :
    FixedAtScale (fixedMap (C := EcurveZ ℓ) π hQ)
      (formAt I F).1 (formAt I F).2.val I.Lat I.κ where
  lattice := (EcurveZ_baseChange ℓ).symm ▸ I.hLat
  chart τ := by
    rw [(formAt I F).2.property.1, F.eq_form]
    exact han τ
  zero := stageZero' I hr π hQ han

end Scale

/-! ## Row-total selection -/

section Selection

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)

/-- The selected datum at the natural index of an admissible row, from row-total selection. -/
def selectedRow (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    {t : HeegnerDatum (Ecurve ℓ) I.f I.Lat I.κ ((D.toNat : ℤ) * W.hstar) 1 W.hstar //
      I.selG (D.toNat : ℤ) = some t} :=
  have hglue := StageSelector.preparedGlue_of_withStages s.hstages.withStages_eq
  have hpos : 0 < D := (I.hprep D (hglue i D hD)).1
  have hprep : W.prepared (D.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hpos.le]
    exact hglue i D hD
  ⟨(I.selG (D.toNat : ℤ)).get (sel _ hprep), (Option.some_get _).symm⟩

end Selection

/-! ## The integral-model glue for a general setup -/

attribute [local irreducible] StageKummer.datumOnModel ringClassArtinEquiv GoodRow.specialFibre

section Glue

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (F : ConsumerNewform I) (hr : ∃ c : ℚ, (c : ℂ) = I.κ)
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
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations ap)
  (cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L)

/-- The signed special fibre of each good row at the consumer's Atkin–Lehner signs. -/
abbrev signedRow (i : ℕ) :=
  (G i).specialFibre (normalized' I F hr π hQ han) (formAt I F).2.property.2 (relations i)

/-- The special fibre with the signs forgotten. -/
abbrev fibreRow (i : ℕ) := (signedRow I s F hr π hQ han G relations i).toSpecialFibre

include cusps in
/-- The cusp translation is killed in the geometry of the actual family (PROVED). -/
theorem hCuspRow (i : ℕ) (j : Fin (StageKummer.level ℓ).primeFactors.card) :
    L • (PMAdelic.geometry (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i)).cusp (levelPrime _ j).val = 0 := by
  rw [(G i).cusp_eq_translation (J i) (O i) (normalized' I F hr π hQ han)
    (formAt I F).2.property.2 (relations i)]
  exact (G i).translation_killed (cusps.2 i) ((G i).based (stageZero' I hr π hQ han))
    (movingCusps _) cusps.1 _
    (levelPrime _ j).prop (levelPrime_exp hN j)

variable (sel : ∀ D, W.prepared D → (I.selG D).isSome)

section RowReference

variable (i : ℕ) (D : ℤ) (hD : W.admissible i D)

/-- **The selected-row inputs** at an admissible row: the embedding of the selected field into
the quaternion algebra of the stage, the reference orientation, the coarse CM reductions, their
identification with the reference orbit, and the integral CM diagram. -/
structure RowReference where
  /-- The selected field inside the quaternion algebra at this stage. -/
  embedding :
    let t := StageKummer.chosenDatum (I := I) (D := (D.toNat : ℤ))
      (selectedRow s sel i D hD).val
    let := t.field
    let := t.nf
    t.K →ₐ[ℚ] B (-1) (-((s.q.stage i).p : ℚ))
  /-- The orientation of the reference reduction. -/
  ref : Orientations (StageKummer.level ℓ).primeFactors.card
  /-- The coarse CM reductions. -/
  r : let t := (selectedRow s sel i D hD).val
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    (supportAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i) A t).classGroup → (X i).Point
  /-- Geometric conductor-one reduction compared with the reference orbit. -/
  hCM : let t := (selectedRow s sel i D hD).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    ∀ c, r c = ((J i).idealClasses (Visibility.ThetaStage.zc
      (orbitsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i)) S A t embedding
        (chartAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
          (adaptOperators (O i)) S A t embedding)
        (realizationsAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
          (adaptOperators (O i)) S A t embedding)).param (ref, c))).val
  /-- Comparison with the actual geometric source and elliptic lifts. -/
  diagram : let t := (selectedRow s sel i D hD).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    CMDiagram (C := EcurveZ ℓ) (StageKummer.chosenDatum (I := I) (D := (D.toNat : ℤ)) t)
      (StageKummer.place s i)
      (StageKummer.chosenDatumPlace s i t
        (show stageTest s.q i (D.toNat : ℤ) from A.detecting))
      (StageKummer.goodAt s i) π hQ (G i) r
      (artinLabelAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
        (adaptOperators (O i)) S A t)

/-- The pointwise specialization premise, from the integral CM diagram (PROVED). -/
theorem hpiRow (P : RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    let t := (selectedRow s sel i D hD).val
    let S := fibreRow I s F hr π hQ han G relations i
    let A := admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations) i D hD
    ∀ c, (PMAdelic.geometricInput (adaptComparison (J i)) (adaptOperators (O i)) S).specialize
        (.inl (P.r c)) =
      StageKummer.reduceDatum s i t (show stageTest s.q i (D.toNat : ℤ) from A.detecting)
        (conjugate (StageKummer.chosenDatum (I := I) (D := (D.toNat : ℤ)) t)
          (artinLabelAt s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i))
            (adaptOperators (O i)) S A t c)) :=
  fun c => by
    rw [(G i).specialize_eq_value (J i) (O i) (normalized' I F hr π hQ han)
      (formAt I F).2.property.2 (relations i)]
    exact hpi_of_cmDiagram (C := EcurveZ ℓ) _ _ _ _ π hQ (G i) P.r _ P.diagram han c

/-- The point inputs of the actual row at the selected datum (definition). -/
def pointsRow (P : RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD) :
    PointInputs s i hN (hcop i) (H i) F.signs hm (adaptComparison (J i)) (adaptOperators (O i))
      (fibreRow I s F hr π hQ han G relations i)
      (admissibleNatAt s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
        (fibreRow I s F hr π hQ han G relations) i D hD) where
  t := (selectedRow s sel i D hD).val
  embedding := P.embedding
  ref := P.ref
  r := fun c => .inl (P.r c)
  ht := (selectedRow s sel i D hD).property
  hCM := fun c => congrArg Sum.inl (P.hCM c)
  hπ := hpiRow I s F hr π hQ han hN hcop H hm J O G relations sel i D hD P

end RowReference

variable (refs : ∀ i D (hD : W.admissible i D),
  RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)

/-- **The actual theta stages** (definition): `O7Assemble.actualFamily` at the special fibres of
the good rows, with coefficients in `Coefficients hN (H 0) F.signs`. -/
abbrev actualStages (i : ℕ) :
    StageAt (Coefficients hN (H 0) F.signs) (StageKummer.level ℓ) (W.Mθ i) hN (-W.hstar) :=
  actualFamily s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
    (fibreRow I s F hr π hQ han G relations) i

/-- **The actual rows** (definition): `AtkinSign.actualRowFamily` at the reference data, read
at the wiring index. -/
abbrev actualRowsAt (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    DatumAt (actualStages I s F hr π hQ han hN hcop H hm J O G relations i) D
      (lamOf W.Mθ L I.selG s.ev i D) :=
  actualRows s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
    (fibreRow I s F hr π hQ han G relations)
    (AtkinSign.actualRowFamily s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
      (signedRow I s F hr π hQ han G relations)
      (hCuspRow I s F hr π hQ han hN hcop J O G relations cusps)
      (fun i D hD => pointsRow I s F hr π hQ han hN hcop H hm J O G relations sel i D hD
        (refs i D hD))) i D hD

omit [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- The coefficient ring detects divisibility by powers of two over `ℤ` (PROVED). -/
theorem contractAt (i : ℕ) (n : ℤ) :
    (2 : Coefficients hN (H 0) F.signs) ^ W.Mθ i ∣ (n : Coefficients hN (H 0) F.signs) →
      (2 : ℤ) ^ W.Mθ i ∣ n :=
  ring_two (coefficientPlace hN (H 0) F.signs) (coefficientPlace_over_two hN (H 0) F.signs)
    (W.Mθ i) n

/-- **The theta side of the actual stages** (definition), on the data with `aθ` bound after
staging at `ω = ω(N)`. -/
def rowTheta : ThetaSide (boundData s (StageKummer.level ℓ)).toRCData
    (Coefficients hN (H 0) F.signs) :=
  boundThetaSide s (actualStages I s F hr π hQ han hN hcop H hm J O G relations)
    (actualRowsAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (contractAt I s F hN H)

/-- **Faithfulness guard**: the stage of the theta side is the repository's actual stage, by
definition (PROVED, `rfl`). -/
theorem rowTheta_S (i : ℕ) :
    (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs).S i =
      (actualFamily s hN hcop H F.signs hm (fun i => adaptComparison (J i))
      (fun i => adaptOperators (O i))
        (fibreRow I s F hr π hQ han G relations) i).visibility :=
  rfl

omit [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] in
/-- The bound coefficient is `c₀ · 2^{ω(N)} · λ` for the level `N` of the stages (PROVED,
`rfl`). -/
theorem rowTheta_aθ (i : ℕ) (D : ℤ) :
    (boundData s (StageKummer.level ℓ)).aθ i D =
      (Odd.c0 : ℤ) * 2 ^ (StageKummer.level ℓ).primeFactors.card *
        lamOf W.Mθ L I.selG s.ev i D :=
  rfl

/-- **The comparison core at the actual stage** (definition). -/
def rowCore (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) (θ : ℕ) (D : ℤ) (hD : W.admissible θ D) :
    ComparisonCore
      ((rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs).S θ)
      (W.Mθ θ) (-W.hstar) D (StageKummer.level ℓ).primeFactors.card
      (lamOf W.Mθ L I.selG s.ev θ D)
      ((rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs).ζ θ D) :=
  boundCore s (actualStages I s F hr π hQ han hN hcop H hm J O G relations)
    (actualRowsAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (contractAt I s F hN H) hL hsign θ D hD

/-- **The odd staged instance at the actual stages** (definition). -/
def rowOdd (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) :
    OddStagedInstance (boundData s (StageKummer.level ℓ)) :=
  boundOdd s (actualStages I s F hr π hQ han hN hcop H hm J O G relations)
    (actualRowsAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (contractAt I s F hN H) hL hsign

/-- The instance carries the theta side of the actual stages (PROVED, `rfl`). -/
theorem rowOdd_T (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) :
    (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).T =
      rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs :=
  rfl

end Glue

end ZInQ.Manuscript.RC.ThetaBound
