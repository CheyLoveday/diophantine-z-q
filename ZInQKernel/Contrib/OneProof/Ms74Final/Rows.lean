import ZInQKernel.Contrib.OneProof.Ms74Final.Inputs

/-!
# Theorem 5.3, edition MS7.4: the theta rows, detection narrowed to the Hecke pair

Manuscript, Proposition F.2 (proof, p. 112).

The rows of edition MS7.2 (`Ms3Interface.Ms3ThetaRowLeaves.detect`) ask detection by complex points
on the generic chart of every Hecke packet for **every** pair of morphisms into the generic elliptic
model (`Ms2ThetaRows.ComplexPointsDetect`). Its only consumer,
`Ms2ThetaRows.heckeIdentity_of_chart`,
applies it to one pair: the two sides of the Hecke identity of the packet, `∏ⱼ π(Tⱼ)` and
`π(source)^a`. Here:

* `HeckePairDetect T a` (definition): if the two sides of the Hecke identity of `T` at `a` agree at
  every complex point of the generic chart, the identity holds; `heckePairDetect_of_detect`
  (PROVED): detection for every pair gives it; `heckePairDetect_of_identity` (PROVED): so does the
  identity itself;
* `heckeIdentity_of_chart74` (PROVED): the argument of `Ms2ThetaRows.heckeIdentity_of_chart` with
  `HeckePairDetect` in place of `ComplexPointsDetect`;
* `relationsAt74`, `relations74` (definitions): the Hecke packets of the rows with eigenvalue
  `a_q(E_ℓ)`, as `Ms2ThetaRows.relationsAt`, `relations`;
* `ThetaRowLeaves74` (data): the fields of `Ms3Interface.Ms3ThetaRowLeaves`, with `detect` at the
  Hecke pair; `ThetaRowLeaves74.toThetaLeavesEC` (definition);
* `OddRowLeaves74` (data): the fields of `Ms3Interface.Ms3OddRowLeaves`, with the rows
  `ThetaRowLeaves74`; `OddRowLeaves74.toOdd2Leaves` (definition);
* `Ms3OddRowLeaves.toMS74` (definition): the rows of edition MS7.2 give the new rows.

Kinds: definitions and PROVED.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits WeierstrassCurve CartesianMonoidalCategory
open WeierstrassCurve.ModelTorsion WeierstrassCurve.ModelLevels
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript.RC.Ms2ThetaRows
open PMWire PMGeometry PreparedParam ThetaBound MsThetaCM O7Actual O7Assemble O7Orbits O7Residual
  ThetaClose AtkinPin PicardFibers Eichler Adelic ThetaJoin
open ZInQ.Manuscript.RC.GoodReduction (generic)
open ZInQ.Contrib.OneProof.Ms2Final

namespace ZInQ.Contrib.OneProof.Ms74Final

/-! ## Detection at the Hecke pair -/

section Pair

variable {R : Type} [CommRing R] [Algebra R ℚ] {N : ℕ} [NeZero N]
  {ell : ℕ} [Fact ell.Prime] {K : Type} [Field K] [Algebra (ZMod ell) K] [DecidableEq K]
  {Ebar : WeierstrassCurve (ZMod ell)} {X : PMAdelic.CoarseFibre}
  {E₀ : WeierstrassCurve ℚ} [E₀.IsElliptic] {π : rationalSource N ⟶ ellipticTarget E₀}
  (G : GoodRow R ell N K Ebar X π)

/-- **Detection by complex points at the Hecke pair** (statement): if the two sides of the Hecke
identity of the packet `T` at `a`, `∏ⱼ π(Tⱼ)` and `π(source)^a` on the generic chart, agree at every
complex point of the chart, then they are equal. -/
def HeckePairDetect {q : ℕ} {x : X.Point} (T : G.HeckePacket q x) (a : ℤ) : Prop :=
  (∀ b : complexBase ⟶ (generic R ℚ).obj T.B,
    b ≫ (List.ofFn fun j => (generic R ℚ).map (T.target j ≫ G.πInt)).prod =
      b ≫ ((generic R ℚ).map (T.source ≫ G.πInt) ^ a)) →
    G.HeckeIdentity T a

/-- **Detection for every pair gives detection at the Hecke pair** (PROVED). -/
theorem heckePairDetect_of_detect {q : ℕ} {x : X.Point} {T : G.HeckePacket q x} {a : ℤ}
    (hdet : ComplexPointsDetect ((generic R ℚ).obj T.B) G.genericE) : HeckePairDetect G T a :=
  fun h => hdet _ _ h

/-- **The Hecke identity gives detection at the Hecke pair** (PROVED): the statement is no stronger
than the identity it is used to prove. -/
theorem heckePairDetect_of_identity {q : ℕ} {x : X.Point} {T : G.HeckePacket q x} {a : ℤ}
    (h : G.HeckeIdentity T a) : HeckePairDetect G T a :=
  fun _ => h

private theorem toAdd_ofFn_prod74 {A : Type} [AddCommGroup A] {n : ℕ}
    (f : Fin n → Multiplicative A) : (List.ofFn f).prod.toAdd = ∑ i, (f i).toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    change (f 0).toAdd + (List.ofFn fun j => f j.succ).prod.toAdd = _
    rw [ih]

/-- **The Hecke identity of an actual packet, from detection at the Hecke pair** (PROVED): the
argument of `Ms2ThetaRows.heckeIdentity_of_chart`, which applies its detection hypothesis only to
the two sides of the identity. -/
theorem heckeIdentity_of_chart74 {q : ℕ} {x : X.Point} (T : ActualHeckePacket G q x)
    {Φ : UpperHalfPlane → (E₀.baseChange ℂ).toAffine.Point}
    (hΦ : ∀ τ, projectiveValue (((X0Branch.model N).complexPoint τ).val ≫ π.left) = Φ τ)
    {a : ℤ} (hH : AnalyticHecke q Φ a)
    (hdet : HeckePairDetect G T.toHeckePacket a)
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj E₀.toProjective.grading, projectiveValue o = 0) :
    G.HeckeIdentity T.toHeckePacket a := by
  apply hdet
  intro b
  obtain ⟨τ, σ, hs, ht⟩ := T.chart b
  apply_fun (fun c => (G.readComplex c).toAdd)
  · change (G.readComplex (atPoint G b _)).toAdd = (G.readComplex (atPoint G b _)).toAdd
    rw [map_list_prod, map_zpow, List.map_ofFn, map_list_prod, List.map_ofFn, map_zpow,
      toAdd_zpow, toAdd_ofFn_prod74]
    change ∑ j, (G.readComplex (b ≫ (generic R ℚ).map (T.target j ≫ G.πInt))).toAdd =
      a • (G.readComplex (b ≫ (generic R ℚ).map (T.source ≫ G.πInt))).toAdd
    simp only [readComplex_comp]
    rw [hs, hΦ, ← hH τ, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht j, hΦ]
  · intro c d hcd
    exact readComplex_injective G ho hcd

end Pair

/-! ## The rows with detection at the Hecke pair -/

section Stage

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  [NeZero (StageKummer.level ℓ)] (hB : TameExclusion s) [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  (π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading)
  (hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ)
  {i : ℕ} (Λ : StageLeavesAt s hB i)

/-- **The Hecke packets of the row with the eigenvalue `a_q(E_ℓ)`, from detection at the Hecke
pair** (definition): as `Ms2ThetaRows.relationsAt`, the Hecke identity of each packet by
`heckeIdentity_of_chart74`. -/
def relationsAt74 {Φ : UpperHalfPlane → (((EcurveZ ℓ)⁄ℚ).baseChange ℂ).toAffine.Point}
    (hΦ : ∀ τ, projectiveValue (((X0Branch.model (StageKummer.level ℓ)).complexPoint τ).val ≫
      (fixedMap (C := EcurveZ ℓ) π hQ).left) = Φ τ)
    (ho : ∃ o : Spec (.of ℚ) ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading, projectiveValue o = 0)
    (hAn : ∀ q, q.Prime → ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p →
      AnalyticHecke q Φ (aqE ℓ q))
    (hdet : ∀ q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
      (hx : x ∈ (modelFibre Λ.hecke).ss),
      HeckePairDetect (rowAt s hB π hQ Λ) (packetAt s hB π hQ Λ q hq hg x hx).toHeckePacket
        (aqE ℓ q)) :
    (rowAt s hB π hQ Λ).Relations (aqE ℓ) where
  hecke q hq hg x hx := (packetAt s hB π hQ Λ q hq hg x hx).toHeckePacket
  eigen q hq hg x hx := heckeIdentity_of_chart74 (rowAt s hB π hQ Λ)
    (packetAt s hB π hQ Λ q hq hg x hx) hΦ (hAn q hq hg) (hdet q hq hg x hx) ho

end Stage

section Leaves

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (hr : ∃ c : ℚ, (c : ℂ) = I.κ)

/-- **Detection at the Hecke pair of every packet of the rows** (statement). -/
abbrev HeckeRowsDetect (hB : TameExclusion s) (Λ : ∀ i, StageLeavesAt s hB i) : Prop :=
  ∀ i q (hq : q.Prime) (hg : ¬ q ∣ StageKummer.level ℓ * (s.q.stage i).p) x
    (hx : x ∈ (modelFibre (Λ i).hecke).ss),
    HeckePairDetect (rows s hr hB Λ i)
      (packetAt s hB (scaleπ I hr) (scaleQ I hr) (Λ i) q hq hg x hx).toHeckePacket (aqE ℓ q)

/-- The Hecke packets of the rows from the stage leaves, from detection at the Hecke pair
(definition; as `Ms2ThetaRows.relations`). -/
abbrev relations74 (hB : TameExclusion s) (Λ : ∀ i, StageLeavesAt s hB i)
    (hgood : GoodReductionOffLevel ℓ) (detect : HeckeRowsDetect s hr hB Λ) (i : ℕ) :
    (rows s hr hB Λ i).Relations (aqE ℓ) :=
  relationsAt74 s hB (scaleπ I hr) (scaleQ I hr) (Λ i) (scale_an I hr) (scaleOrigin hr)
    (analyticHecke_stage hgood i) (detect i)

end Leaves

/-- **The theta-side leaves at a given tame exclusion, detection at the Hecke pair** (data): the
fields of `Ms3Interface.Ms3ThetaRowLeaves`, with `detect` asked only at the two sides of the Hecke
identity of each packet. -/
structure ThetaRowLeaves74 (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ}
    (hadm : Adm ℓ) {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome)
    (tame : TameExclusion s) : Type 1 where
  /-- the printed leaves at each stage -/
  stage : ∀ i, StageLeavesAt s tame i
  /-- detection by complex points at the Hecke pair of each packet -/
  detect : HeckeRowsDetect s hr tame stage
  /-- the multiplier kills the cusp translation at every row -/
  kills : ∀ i, (rows s hr tame stage i).KillsTranslation L
  /-- the selected-row inputs, with the diagram core, at every admissible row -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReferenceCore I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hadm.1) (discAt s) (hmAt I)
      (fun i => (stage i).jetchevKane) (fun i => (stage i).operatorComparison)
      (rows s hr tame stage)
      (relations74 s hr tame stage (w5g_goodOff hM hadm) detect) sel i D hD

/-- **The leaves `ThetaLeavesEC` from the narrowed rows** (definition; as
`Ms2ThetaRows.ThetaRowLeaves.toThetaLeavesEC`, the relations `relations74`). -/
def ThetaRowLeaves74.toThetaLeavesEC {P : Prints} {hM : PrintsAnalytic.ModularNewform}
    {ℓ : ℕ} {hadm : Adm ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    {s : StageKummer.Setup I L} [NeZero (CST.newformLevel (Ecurve ℓ))]
    [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
    {sel : ∀ D, W.prepared D → (I.selG D).isSome} {tame : TameExclusion s}
    (R : ThetaRowLeaves74 P hM hadm I s hr sel tame)
    (elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))) :
    ThetaLeavesEC P hM hadm.1 I s hr sel where
  X i := modelFibre (R.stage i).hecke
  J i := (R.stage i).jetchevKane
  O i := (R.stage i).operatorComparison
  R i := LocalIntegers (s.q.stage i).p
  G := rows s hr tame R.stage
  relations := relations74 s hr tame R.stage (w5g_goodOff hM hadm) R.detect
  elkik := elkik
  kills := R.kills
  refs := R.refs

/-- **The theta-side leaves of edition MS7.2 give the narrowed ones** (definition): detection for
every pair gives detection at the Hecke pair (`heckePairDetect_of_detect`); the selected-row inputs
are the same, as the relations differ only in the proof of the Hecke identity. -/
def Ms3ThetaRowLeaves.toMS74 {P : Prints} {hM : PrintsAnalytic.ModularNewform}
    {ℓ : ℕ} {hadm : Adm ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    {s : StageKummer.Setup I L} [NeZero (CST.newformLevel (Ecurve ℓ))]
    [NeZero (StageKummer.level ℓ)] [((EcurveZ ℓ)⁄ℚ).IsElliptic] {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
    {sel : ∀ D, W.prepared D → (I.selG D).isSome} {tame : TameExclusion s}
    (R : Ms3Interface.Ms3ThetaRowLeaves P hM hadm I s hr sel tame) :
    ThetaRowLeaves74 P hM hadm I s hr sel tame where
  stage := R.stage
  detect i q hq hg x hx := heckePairDetect_of_detect _ (R.detect i q hq hg x hx)
  kills := R.kills
  refs := R.refs

open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)

variable (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) {W : WData ℓ}

/-- **The odd-side leaves with the scale, the selection and the tame exclusion supplied,
detection at the Hecke pair** (data): the fields of `Ms3Interface.Ms3OddRowLeaves`, with the rows
`ThetaRowLeaves74`. -/
structure OddRowLeaves74 (Θ : ThetaSetup W) (hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ)
    (sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome)
    (tame : @TameExclusion ℓ W Θ.I Θ.L Θ.s (neZero_level P hadm.1)) : Type 1 where
  /-- the theta-side leaves with constructed rows and Hecke packets -/
  R : @ThetaRowLeaves74 P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1)
    (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel tame
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

variable {P hM hadm}

/-- **`Odd2Leaves` from the narrowed rows** (definition): `ThetaLeavesE` by
`ThetaRowLeaves74.toThetaLeavesEC` and `ThetaLeavesEC.toThetaLeavesE`, Elkik's theorem at the level
supplied. -/
def OddRowLeaves74.toOdd2Leaves {Θ : ThetaSetup W} {hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ}
    {sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome}
    {tame : @TameExclusion ℓ W Θ.I Θ.L Θ.s (neZero_level P hadm.1)}
    (X : OddRowLeaves74 P hM hadm Θ hr sel tame)
    (elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N
      (J0Cusps.algebraicCuspClass N)) :
    Odd2Leaves P hM hadm.1 Θ where
  hr := hr
  sel := sel
  Λ := @MsThetaCM.ThetaLeavesEC.toThetaLeavesE P hM ℓ hadm.1 W Θ.I Θ.L Θ.s
    (neZero_newformLevel P hadm.1) (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel
    (@ThetaRowLeaves74.toThetaLeavesEC P hM ℓ hadm W Θ.I Θ.L Θ.s
      (neZero_newformLevel P hadm.1) (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr
      sel tame X.R (@elkik (StageKummer.level ℓ) (neZero_level P hadm.1)))
  hL := X.hL

/-- **The rows of edition MS7.2 give the narrowed rows** (definition): detection for every pair
gives detection at the Hecke pair (`heckePairDetect_of_detect`); the selected-row inputs are the
same, as the relations differ only in the proof of the Hecke identity. -/
def Ms3OddRowLeaves.toMS74 {Θ : ThetaSetup W} {hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ}
    {sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome}
    {tame : @TameExclusion ℓ W Θ.I Θ.L Θ.s (neZero_level P hadm.1)}
    (X : Ms3Interface.Ms3OddRowLeaves P hM hadm Θ hr sel tame) :
    OddRowLeaves74 P hM hadm Θ hr sel tame where
  R := @Ms3ThetaRowLeaves.toMS74 P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1)
    (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) hr sel tame X.R
  hL := X.hL

end ZInQ.Contrib.OneProof.Ms74Final
