import ZInQKernel.Contrib.OneProof.OddStagedLeaf.OddSign
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Detector
import ZInQKernel.Contrib.OneProof.RC.StageKummer.Wiring
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Bridges
import ZInQKernel.Contrib.OneProof.RC.GlueSweep.TateOdd

/-!
# The witness, detector and stage setup of the odd leaf

`StageKummer.Setup I L` collects the witness and detector data of Appendix F (tex 2460–2493,
8246–8405) before the theta comparison. This file builds it from printed inputs, for genus data
`I : GenusOddInstance V` whose fields do not involve the stage fields of `V`:

1. `D_w` from BFH clause (i) (`BFHTheorem`, through the curve form and the simple-zero form),
   with every prime of the support `V.S` split in `ℚ(√D_w)`, so `D_w` is prepared;
2. its selected genus datum `dat` (`hselG`);
3. the exact witness `w` at the multiplier `L₀ · 4B` (`exists_exactWitnessOn_Ecurve`);
4. its point is nontorsion (`genusPoint_index_ne_top`, with the Artin factorization from
   modularity in newform form);
5. the detector at that point over `F₀ = ℚ(√D_w, √h_*)` (`detector_at_exactWitness_sqrt`, with
   Serre's Théorème 3 and the absence of CM from `CMjInteger`), keeping the row's invariance;
6. an actual detecting sequence `q` with the support `V.S` excluded;
7. the data `withStages V q V.prepared`, whose stage fields are the construction at `q`, and the
   genus data transported to it (`restageInstance`; the genus data read no stage field).

The normalization of `L_*` is obtained from the Birch–Manin rationality statement with one fixed
pair of periods (`BirchManinRational`, `centralNormalizationOfBirchManin`), in the form of
`CentralNormalization.anchor`.

The theta side of (O.7) (the theta form and the comparison argument) is not constructed here; it
remains an explicit input of `nonempty_oddStagedInstance`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddStagedLeaf

open scoped WeierstrassCurve
open WeierstrassCurve TauCeti IntermediateField
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Manuscript.SelmerTwoPower

/-! ## The normalization of `L_*` from Birch–Manin -/

/-- **Birch–Manin rationality with one fixed pair of periods** (printed form): there are positive
reals `Ω^±` such that for every `h ≠ 0`, `√|h| · L(E^{(h)}, 1) / Ω^{sgn h}` is rational, for the
value at `1` of any continuation of `L(E^{(h)}, s)`. -/
def BirchManinRational (E : WeierstrassCurve ℚ) : Prop :=
  ∃ Ωp Ωm : ℝ, 0 < Ωp ∧ 0 < Ωm ∧ ∀ h : ℤ, h ≠ 0 → ∃ r : ℚ, ∀ F : ℂ → ℂ,
    IsLContinuation (qtwist E h) F →
      ((r : ℝ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F 1 / ((if 0 < h then Ωp else Ωm : ℝ) : ℂ)

open Classical in
/-- The central normalization given by Birch–Manin rationality: the chosen periods and the chosen
rational values (`0` at `h = 0`). -/
def centralNormalizationOfBirchManin {E : WeierstrassCurve ℚ} (hBM : BirchManinRational E) :
    Even.CentralNormalization E where
  Ωp := hBM.choose
  Ωm := hBM.choose_spec.choose
  Ωp_pos := hBM.choose_spec.choose_spec.1
  Ωm_pos := hBM.choose_spec.choose_spec.2.1
  Lstar h := if h0 : h = 0 then 0 else (hBM.choose_spec.choose_spec.2.2 h h0).choose
  anchor h h0 F hF := by
    simp only [h0, ↓reduceDIte]
    exact (hBM.choose_spec.choose_spec.2.2 h h0).choose_spec F hF

/-- Every central normalization arises from Birch–Manin rationality in this form. -/
theorem birchManinRational_of_centralNormalization {E : WeierstrassCurve ℚ}
    (N : Even.CentralNormalization E) : BirchManinRational E :=
  ⟨N.Ωp, N.Ωm, N.Ωp_pos, N.Ωm_pos, fun h h0 => ⟨N.Lstar h, fun F hF => N.anchor h h0 F hF⟩⟩

/-! ## Transport of the genus data to the constructed stages -/

/-- **The genus data do not read the stage fields** (definition): an instance for `V` is an
instance for `withStages V q V.prepared`, with the same newform, lattice, scale and selections. -/
def restageInstance {ℓ : ℕ} {V : WData ℓ} (I : GenusOddInstance V) {At : ℕ → ℕ → Prop}
    {cw : ℕ} {B : Finset ℕ} (q : StageSequence At cw B) :
    GenusOddInstance (withStages V q V.prepared) where
  hE := I.hE
  f := I.f
  hf := I.hf
  Lat := I.Lat
  hLat := I.hLat
  hNC := I.hNC
  κ := I.κ
  hκ := I.hκ
  N := I.N
  hN := I.hN
  hElkikMD := I.hElkikMD
  hgp := I.hgp
  selG := I.selG
  selR := I.selR
  hselG := I.hselG
  hselR := I.hselR
  hprep := I.hprep
  hjg := I.hjg
  hjr := I.hjr
  hcomp := I.hcomp
  hk0 := I.hk0
  hksq := I.hksq
  hk4 := I.hk4
  hk2N := I.hk2N
  hkcop := I.hkcop

/-- The constructed data have the stage fields of `q` (PROVED, `rfl`). -/
theorem stagesFrom_withStages {ℓ : ℕ} (V : WData ℓ) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) :
    StagesFrom (withStages V q V.prepared) q :=
  ⟨rfl, rfl, rfl⟩

/-! ## The staged setup -/

/-- **A stage sequence together with a setup for the data built at it.** -/
structure StagedSetup {ℓ : ℕ} {V : WData ℓ} (I : GenusOddInstance V) (L : ℕ) : Type 1 where
  /-- the predicate of the sequence -/
  At : ℕ → ℕ → Prop
  /-- the offset -/
  cw : ℕ
  /-- the exclusion -/
  B : Finset ℕ
  /-- the stage sequence -/
  q : StageSequence At cw B
  /-- the witness and detector data for the data built at `q` -/
  setup : StageKummer.Setup (restageInstance I q) L

/-- A prepared filter with unit tests at `Sunit ⊇ S₀(ℓ)` contains every positive integer split
at every prime of the enlarged support. -/
theorem preparedSeparated_of_splitsIn {Sunit S : Finset ℕ} (hSp : ∀ p ∈ S, p.Prime)
    (hunit : Sunit ⊆ S) (h2 : 2 ∈ Sunit) {D : ℤ} (hpos : 0 < D)
    (hfund : IsFundamentalDiscriminant D) (hsplit : ∀ p ∈ S, SplitsIn D p) :
    preparedSeparated Sunit S D := by
  have hd8 : D % 8 = 1 := (hsplit 2 (hunit h2)).two
  have hsf := (hfund.squarefree_of_odd (Int.odd_iff.mpr (by omega))).1
  exact ⟨⟨hpos, hsf, fun p hp => ⟨SplitsIn.not_dvd (hSp p (hunit hp)) (hsplit p (hunit hp)),
    isSquareAt_of_splitsIn (hSp p (hunit hp)) (hsplit p (hunit hp))⟩⟩,
    fun p hp => SplitsIn.not_dvd (hSp p hp) (hsplit p hp)⟩

/-- BFH clause (i) in the simple-zero form, from the print, BCDT and the three print fields. -/
theorem bfhSimpleZero_of_fields (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    BFHSimpleZero :=
  FromRC8.bfhSimpleZero_of_curve
    (TwistDictionary.bfhCurve_of_print hBFH (modularNewform_of_fields P shim car fal)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (modularNewform_of_fields P shim car fal))

/-- **The staged setup exists** (PROVED from the displayed printed inputs). For an admissible `ℓ`
with Selmer corank one, genus data `I : GenusOddInstance V` whose prepared filter is
`preparedSeparated Sunit V.S` with `S₀(ℓ) ⊆ Sunit ⊆ V.S` and `V.S` consisting of primes, two
distinct primes `p`, `q` of good reduction for the integral model and `L₀ > 0`: there is an actual
stage sequence and a setup for the data built at it, at the multiplier `L₀ · 4B`. The inputs used
are `Prints`, the three print fields of modularity in newform form, BFH (`BFHTheorem`), Serre's
Théorème 3 and `CMjInteger`. -/
theorem nonempty_stagedSetup (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hSerre : SerreThm3) (hCM : CMjInteger)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀) :
    Nonempty (StagedSetup I (L₀ * (4 * (reductionBound (finiteCount (EcurveZ ℓ) p) *
      reductionBound (finiteCount (EcurveZ ℓ) q))))) := by
  have hℓ : 0 < ℓ := hadm.1
  have eE : (Ecurve ℓ).IsElliptic := curve_nat_isElliptic hℓ
  have hw := rootNumberNode_proof P ℓ hadm hSel
  have h2 : 2 ∈ Sunit := hbase (by simp [S0])
  have h3 : 3 ∈ Sunit := hbase (by simp [S0])
  -- 1. the witness discriminant from BFH clause (i)
  have hbad : ∀ r : ℕ, r.Prime → ¬ GoodAt (Ecurve ℓ) r → r ∈ V.S := by
    intro r hr hn
    apply hunit
    exact bad_curve_mem (m := (ℓ : ℤ)) h2 h3
      (fun v hv hd => hbase (by
        simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
        exact Or.inr (Or.inr ⟨hv, by exact_mod_cast hd, hℓ.ne'⟩)))
      r hr (by simpa [Ecurve] using hn)
  obtain ⟨Dw, hfund, hneg, hsplit, hAR⟩ :=
    bfhSimpleZero_of_fields P hBFH shim car fal (Ecurve ℓ) eE (P.bcdt _ eE) (-1) hw V.S hSp hbad
  have hDwpos : 0 < Dw := by linarith
  have hDw : V.prepared Dw := by
    rw [hprepV]
    exact preparedSeparated_of_splitsIn hSp hunit h2 hDwpos hfund hsplit
  have hPrep : Prepared (Ecurve ℓ) V.hstar Dw := I.hprep Dw hDw
  -- 2. the selected datum
  have hsome := I.hselG Dw hPrep hAR
  set dat := (I.selG Dw).get hsome with hdat_def
  have hdat : I.selG Dw = some dat := (Option.some_get hsome).symm
  -- 3. the exact witness
  have hDw8 : Dw % 8 = 1 := (hsplit 2 (hunit h2)).two
  have hh4 : V.hstar % 4 = 1 := I.hgp.2.1
  have hodd : Odd (Dw * V.hstar) :=
    (Int.odd_iff.mpr (by omega)).mul (Int.odd_iff.mpr (by omega))
  obtain ⟨w, hwnt⟩ := exists_exactWitnessOn_Ecurve P hDwpos hodd I.hgp dat hpq hp hq L₀
  -- 4. nontorsion of the witness point
  have hArtin : ArtinFactorization :=
    ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional
      (modularNewform_of_fields P shim car fal)
  have hgnt := (genusPoint_index_ne_top P hArtin I.hf I.hLat I.hNC I.hκ I.hgp hPrep hAR dat).1
  have hnt : ¬ IsOfFinAddOrder w.rational := hwnt hL₀.ne' hgnt
  -- 5. the detector over `ℚ(√D_w, √h_*)`
  have hD0 : ((Dw : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hDwpos.ne'
  have eA : (qtwist (Ecurve ℓ) Dw).IsElliptic := qtwist_isElliptic eE hD0
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((Dw : ℤ) : Qbar) (by norm_num : 0 < 2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((V.hstar : ℤ) : Qbar) (by norm_num : 0 < 2)
  obtain ⟨a, σ, b, hσ, hb, hvalue, hseq⟩ :=
    detector_at_exactWitness_sqrt hℓ hDwpos I.hgp.1 w hnt hSerre
      (GlueSweep.Tate.qtwist_ecurve_hasNoCM hCM hℓ hD0) hx hy
  -- 6. an actual detecting sequence excluding the support
  obtain ⟨qs⟩ := hseq V.S
  -- 7. the setup for the data built at it
  exact ⟨⟨_, _, _, qs,
    { eE := eE
      Dw := Dw
      hDw := hDw
      dat := dat
      hdat := hdat
      w := w
      eA := eA
      Q := WitnessSpec.rationalGeomPoint (qtwist (Ecurve ℓ) Dw) w.rational
      hQw := rfl
      hQ := WitnessSpec.rationalGeomPoint_fixed _ w.rational
      d := divisionTower _
      F₀ := adjoin ℚ ({x, y} : Set Qbar)
      σ := σ
      hσ := hσ
      a := a
      b := b
      hb := hb
      hvalue := hvalue
      B := stageExclusions ℓ Dw V.hstar V.S
      q := qs
      hstages := stagesFrom_withStages V qs }⟩⟩

/-- **The odd staged instance from a staged setup and the theta side** (PROVED): the multiplier
clause, the odd sign and the theta side of (O.7) with its comparison argument at the actual stage
map are the remaining inputs of `StageKummer.Setup.toOddStagedInstance`. -/
theorem nonempty_oddStagedInstance {ℓ : ℕ} {V : WData ℓ} {I : GenusOddInstance V} {L : ℕ}
    (S : StagedSetup I L)
    (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ V.hstar L)
    (hsign : AdmissibleOddSign (withStages V S.q V.prepared).toRCData) (ω : ℕ) {O : Type}
    [CommRing O] (T : ThetaSide (withStages V S.q V.prepared).toRCData O)
    (hcore : ∀ θ D, (withStages V S.q V.prepared).admissible θ D →
      ComparisonCore (T.S θ) ((withStages V S.q V.prepared).Mθ θ) (-V.hstar) D ω
        (lamOf (withStages V S.q V.prepared).Mθ L I.selG S.setup.ev θ D) (T.ζ θ D)) :
    Nonempty (OddStagedInstance (withStages V S.q V.prepared)) :=
  ⟨S.setup.toOddStagedInstance hL hsign ω T hcore⟩

/-- **The odd sign for the data built at any stage sequence** (PROVED from the twist sign): the
admissible parameters are prepared at the unit support `Sunit ⊇ S₀(ℓ)`. -/
theorem admissibleOddSign_withStages (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {V : WData ℓ} {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hbase : S0 ℓ ⊆ Sunit)
    {At : ℕ → ℕ → Prop} {cw : ℕ} {B : Finset ℕ} (q : StageSequence At cw B) :
    AdmissibleOddSign (withStages V q V.prepared).toRCData :=
  admissibleOddSign_of_positivePrepared hTS hBCDT hℓ hw hbase fun _ Dd hD => by
    have hp : V.prepared Dd := hD.1
    rw [hprepV] at hp
    exact hp.1

end ZInQ.Manuscript.RC.OddStagedLeaf
