import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Inputs
import ZInQKernel.Contrib.OneProof.MsOddModel.Assembly

/-!
# Lane N4-ODD: the corrected odd package at the actual theta stage

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) read at the actual theta stage of App G.

`MsOddModel.ConstituentPackage` (and `OddDensity.StageModel`) carry, besides the formwise Hecke
formula `hhecke`, a family of good operators `ops` with determinant Fourier data `DF`, `hDF`
whose Hecke formula is required at every good prime outside one finite set `avoid` on the whole
integral module. For the genuine Fourier expansion of the manuscript's constituent model this
fails at `U = {q}` for a good `q ∉ avoid` (see `Inputs.lean` and `Obstruction.lean`;
tex 9754–9873). They also carry the global openness `hmfrak` of `𝔪Λ`, which the
manuscript proves one tested set at a time (tex 9663–9668: finiteness of the module of `U`).

This file states the statement-level correction:

* `OddStageModel W D T Wc θ`: `StageModel` without `avoid`, `ops`, `DF`, `hDF`, `hcont`,
  `hmfrak`, and with the openness of `N_U` within the budget (`nOpen`);
* `OddStageModel.densityModel` (definition) and `oddDensityModels_of_oddStageModels` (PROVED),
  through `inputs_at_precision_of_hecke`;
* `OddPackage W D Wc θ st` : `MsOddModel.ConstituentPackage` without `avoid`, `ops`, `DF`, `hDF`,
  `hcont`, `hmfrak`, with `nOpen`;
* `oddStageModel_of` (definition) from `MsOddModel.StageSideInputs` and an `OddPackage`;
* `oddDensityModels_actual_of_oddPackages` (PROVED): the same `OddDensityModels` as
  `MsOddModel.oddDensityModels_actual_of_packages`, from the same `StageSideInputs`.
* `Obstruction.lean`: the obstruction to the old fields
  (`not_globalHeckeFormulaAt_of_ramifiedLine`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12 ZInQ.Manuscript.RC.O12Theta
open ZInQ.Manuscript.RC.O12StageVal ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.OddDensity
open ZInQ.Manuscript.RC.MsOddModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary Filter
open scoped MatrixGroups

/-- `GalNOpen` within the budget from the openness of `N_U` within the budget (PROVED; as
`galNOpen_of_consN_open`, which asks for every good `U`). -/
theorem galNOpen_of_consN_open_budget {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
    {chiType : GalQ →* Multiplicative L} {T : TypeData L ε} {R : Finset ℕ → ZMod 2}
    {ap : ℕ → ℤ} {B : ℕ} (X : GaloisConstituentModel T R ap B chiType)
    (h : ∀ U : Finset ℕ, (∀ s ∈ U, T.Good s) → U.card + 1 ≤ B → IsOpen (X.N U : Set GalQ)) :
    letI := X.modMst
    GalNOpen T chiType X.tK X.FK B := by
  let := X.modMst
  change GalNOpen T chiType X.tK X.FK B
  intro U hU hUB
  rw [X.galN_eq_N U hU hUB]
  exact (subgroup_isOpen_iff _).1 (h U hU hUB)

/-- **The inputs of App F at one valid odd stage, corrected** (tex 9638–9976, 9697–9700): the
fields of `OddDensity.StageModel` except `avoid`, `ops`, `DF`, `hDF`, `hcont`, `hmfrak`, with
the openness of `N_U` for the tested sets within the budget (`nOpen`, tex 9663–9668). -/
structure OddStageModel {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
    (T : Visibility.ThetaSide W.toRCData O) (Wc θ : ℕ) : Type 1 where
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  ι : O →+* X.O
  S : AppF.ThetaStage (ZInQ.Manuscript.RC.Odd.StageRing X.O (W.Mθ θ))
  E : Lift S
  hm : (S.m : ℤ) = -W.hstar
  hH : ∀ x : ℕ, E.H x = ι (Visibility.thetaCoeff (T.S θ) (x : ℚ))
  hgood : ∀ p, (D.T₁ θ).Good p → S.Good p
  hap : S.ap = apo ℓ
  hbad : ∀ p, S.Good p → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ)
  zero : E.aθ 0 = 0
  sieve : ∀ p, p.Prime → ¬ S.Good p → ∀ n, p ∣ n → E.aθ n = 0
  off : ∀ n : ℕ, Squarefree n → ¬ D.oddAdmissible θ n → S.aθ n = 0
  hζ : ∀ n : ℕ, Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1
  extend : ∀ n : ℕ, Squarefree n → D.oddAdmissible θ n → ¬ W.admissible θ n →
    ∃ ζ : X.O, (∃ k : ℕ, ζ ^ (2 ^ k : ℕ) = 1) ∧
      S.aθ n = stageReduction X.O (W.Mθ θ) (ζ * (W.aθ θ n : X.O))
  hphase : ∀ p, (D.T₁ θ).Good p → ∃ k : ℕ, E.η p ^ (2 ^ k) = 1
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions E W.δo Wc 2 (fun n => D.oddAdmissible θ n)) (U : Finset ℕ)
    (hu : Admissible S Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) → U.card + 1 ≤ Wc + 1 →
      ∀ n, A.coeff n (X.F U) = E.FourierF Dv hu n
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  nOpen : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    IsOpen (X.N U : Set GalQ)

namespace OddStageModel

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W} {O : Type} [CommRing O]
  {T : Visibility.ThetaSide W.toRCData O} {Wc θ : ℕ} (P : OddStageModel W D T Wc θ)

attribute [instance] OddStageModel.czO OddStageModel.domO OddStageModel.czK

/-- The lift's coefficient at `n` is the image of the actual coefficient at `-h_* n` (PROVED). -/
theorem aθ_eq (n : ℕ) :
    P.E.aθ n = P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) := by
  unfold Lift.aθ
  rw [P.hH]
  have h' : ((P.S.m * n : ℕ) : ℤ) = -W.hstar * (n : ℤ) := by
    rw [Nat.cast_mul, P.hm]
  rw [← h']
  norm_cast

/-- (O.7) on the intrinsic odd filter at the actual stage (PROVED, as
`StageModel.comparison`). -/
theorem comparison :
    O7Comparison P.S (fun n => D.oddAdmissible θ n) (W.aθ θ) := by
  refine ⟨fun n hn ha => ?_⟩
  by_cases hw : W.admissible θ n
  · refine ⟨P.ι (T.ζ θ n), ?_, ?_⟩
    · obtain ⟨k, hk⟩ := P.hζ n hn hw
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    · have hc := T.coeff θ n hw
      have hc' := map_dvd P.ι hc
      rw [map_sub, map_mul, map_pow, map_ofNat, map_intCast] at hc'
      rw [← P.E.aθ_reduce, P.aθ_eq]
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      have e : P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ)) -
          P.ι (T.ζ θ n) * (W.aθ θ n : P.X.O) = -(P.ι (T.ζ θ n) * (W.aθ θ n : P.X.O) -
            P.ι (Visibility.thetaCoeff (T.S θ) ((-W.hstar * (n : ℤ) : ℤ) : ℚ))) := by ring
      rw [e]
      exact (dvd_neg).mpr hc'
  · exact P.extend n hn ha hw

/-- `a_p ≡ p + 1 (mod 4)` at the good primes of the stage (PROVED). -/
theorem hap4 : ∀ p, P.S.Good p → P.S.ap p ≡ p + 1 [ZMOD 4] := by
  intro p hp
  rw [P.hap]
  exact GlueSweep.Odd.ap_mod_four_curve (ℓ : ℤ) (P.S.good_prime p hp) (P.hbad p hp)

/-- The divisions at the stage (PROVED). -/
theorem divisions'
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    Divisions P.E W.δo Wc 2 (fun n => D.oddAdmissible θ n) :=
  divisions P.E P.comparison depth le_rfl P.hap4 P.zero P.sieve P.off

/-- **The two inputs of the constituent model** (PROVED, `inputs_at_precision_of_hecke`). -/
theorem inputs
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    P.X.Inputs := by
  have Dv := P.divisions' depth
  exact inputs_at_precision_of_hecke P.A P.E Dv P.hgood le_rfl P.hap P.hmax (isTypeChar_T₁ D θ)
    P.hphase (P.hexp Dv) P.hhecke
    (stageValuation P.E Dv P.comparison depth le_rfl
      (fun V hV _ => rodd_eq_intrinsic D (fun p hp => (hV p hp).1)))
    P.localData

/-- Hypothesis (b) of the density form (PROVED). -/
theorem unramified :
    letI := P.X.modMst
    GalNUnramified (D.T₁ θ) (stageChar D.m₁ (D.ℓ₀ θ)) P.X.tK P.X.FK (Wc + 1) := by
  let := P.X.modMst
  refine galNUnramified_of_trace (D.T₁ θ) (isTypeChar_T₁ D θ) fun U hU hUB => ?_
  obtain ⟨Sx, hSx⟩ := P.unr U hU hUB
  refine ⟨Sx, fun q hq hqU hqS Q hQ hqQ σ hσ g U' hU' => ?_⟩
  rw [GaloisConstituentModel.FK, GaloisConstituentModel.tK_mk, GaloisConstituentModel.tK_mk]
  congr 1
  exact Subtype.ext (hSx q hq hqU hqS Q hQ hqQ σ hσ g U' hU')

/-- Hypothesis (a) of the density form (PROVED, from `nOpen`). -/
theorem isOpen :
    letI := P.X.modMst
    GalNOpen (D.T₁ θ) (stageChar D.m₁ (D.ℓ₀ θ)) P.X.tK P.X.FK (Wc + 1) :=
  galNOpen_of_consN_open_budget P.X P.nOpen

/-- **The density model at the stage** (definition). -/
def densityModel
    (depth : IntegerDepth (W.Mθ θ) Wc 2 W.δo (fun n => D.oddAdmissible θ n) (W.aθ θ)) :
    GaloisDensityModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ)) :=
  P.X.toGaloisDensityModel (P.inputs depth) P.isOpen P.unramified

end OddStageModel

/-- **The odd density models from corrected stage models** (PROVED; as
`oddDensityModels_of_stageModels`). -/
theorem oddDensityModels_of_oddStageModels {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    {O : Type} [CommRing O] (T : Visibility.ThetaSide W.toRCData O)
    (hM : Tendsto W.Mθ (W.stages : Filter ℕ) atTop) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min (W.Mθ j : ℚ) (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ (W.aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet W.stages W.Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ (W.aθ j n)) D.oddAdmissible) W.δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (W.stages : Filter ℕ), Nonempty (OddStageModel W D T Wc θ)) :
    OddDensityModels W D := by
  intro Wc
  filter_upwards [integerDepth_of_data (W := Wc) W.toRCData D.oddAdmissible hM C hF5 hmin
    le_rfl, hdata Wc] with θ hdepth ⟨P⟩
  exact ⟨P.densityModel hdepth⟩

section Generic

variable {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
  (T : Visibility.ThetaSide W.toRCData O) {N : ℕ} {hN : 0 < N} (Wc θ : ℕ)
  (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))

/-- **The corrected constituent package at one stage and budget** (tex 9638–9976): the fields
of `MsOddModel.ConstituentPackage` except `avoid`, `ops`, `DF`, `hDF`, `hcont`, `hmfrak`, with
the openness of `N_U` for the tested sets within the budget (`nOpen`, tex 9663–9668). -/
structure OddPackage : Type 1 where
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  ι : O →+* X.O
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions (actualE ι st) W.δo Wc 2 (fun n => D.oddAdmissible θ n))
    (U : Finset ℕ) (hu : Admissible (actualS ι st) Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) →
      U.card + 1 ≤ Wc + 1 → ∀ n, A.coeff n (X.F U) = (actualE ι st).FourierF Dv hu n
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  nOpen : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    IsOpen (X.N U : Set GalQ)

attribute [instance] OddPackage.czO OddPackage.domO OddPackage.czK

variable {W D T Wc θ st}

/-- **The corrected stage model from the stage-side inputs and the corrected package**
(definition; as `MsOddModel.stageModel_of`). -/
def oddStageModel_of (hS : ∀ x : ℚ, Visibility.thetaCoeff (T.S θ) x =
      Visibility.thetaCoeff st.visibility x)
    (hζ : ∀ n : ℕ, Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (I : StageSideInputs W D T θ st) (P : OddPackage W D Wc θ st) :
    OddStageModel W D T Wc θ where
  X := P.X
  ι := P.ι
  S := actualS P.ι st
  E := actualE P.ι st
  hm := actualS_m P.ι st
  hH := fun x => by rw [actualE_H, hS]
  hgood := fun p hp => I.hgood p hp
  hap := I.hap
  hbad := fun p hp => I.hbad p hp.1 hp.2
  zero := actualE_zero P.ι st
  sieve := sieve_of_supportVanish P.ι st I.supp
  off := off_of_offFilterVanish D P.ι T st hS I.off
  hζ := hζ
  extend := extend_of_oddFilterCoeff D P.ι T st hS I.ext
  hphase := fun p hp => actualE_phase P.ι st p (I.hgood p hp)
  hmax := P.hmax
  A := P.A
  hexp := P.hexp
  hhecke := P.hhecke
  localData := P.localData
  unr := P.unr
  nOpen := P.nOpen

end Generic

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound ZInQ.Manuscript.RC.AddressLeaf
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {F : ConsumerNewform I} {hr : ∃ c : ℚ, (c : ℂ) = I.κ}
  {π : (X0Model3.model (StageKummer.level ℓ)).X ⟶ Proj ((EcurveZ ℓ)⁄ℚ).toProjective.grading}
  {hQ : π ≫ projectiveOverQ ((EcurveZ ℓ)⁄ℚ) = (X0Model3.model (StageKummer.level ℓ)).overQ}
  {han : ∀ τ : UpperHalfPlane, projectiveValue
    (((X0Model3.model (StageKummer.level ℓ)).complexPoint τ).comp π hQ).val =
      phiAn ((EcurveZ ℓ)⁄ℚ) (StageKummer.formOnModel (f := I.f) (EcurveZ_baseChange ℓ)) I.Lat I.κ τ}
  {R : ℕ → Type} [∀ i, CommRing (R i)] [∀ i, Algebra (R i) ℚ]
  {m : ℕ} {hN : 0 < StageKummer.level ℓ}
  {hcop : ∀ i, (StageKummer.level ℓ).Coprime (s.q.stage i).p}
  {H : ∀ i, DiscriminantData m (StageKummer.level ℓ) (s.q.stage i).p}
  {hm : (m : ℤ) = -W.hstar} {ap : ℕ → ℤ} {X : ℕ → PMAdelic.CoarseFibre}
  {J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i)}
  {O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i)}
  {G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ)}
  {relations : ∀ i, (G i).Relations ap}
  {cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L}
  {sel : ∀ D, W.prepared D → (I.selG D).isSome}
  {refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD}

/-- **The odd density models at the actual theta stages from the corrected packages**
(PROVED): the conclusion of `MsOddModel.oddDensityModels_actual_of_packages`, from the same
stage-side inputs and an `OddPackage` (in place of a `ConstituentPackage`) eventually on the
ultrafilter for every cutoff. -/
theorem oddDensityModels_actual_of_oddPackages
    (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) (hℓ : 0 < ℓ)
    (hS : StageSupport (boundData s (StageKummer.level ℓ)))
    (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
    (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
    (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
      (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B) (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      (boundData s (StageKummer.level ℓ)).stages (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData.oddAdmissible) (boundData s (StageKummer.level ℓ)).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in ((boundData s (StageKummer.level ℓ)).stages : Filter ℕ),
      StageSideInputs (boundData s (StageKummer.level ℓ))
        (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) ∧
      Nonempty (OddPackage (boundData s (StageKummer.level ℓ))
        (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData Wc θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ))) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData :=
  oddDensityModels_of_oddStageModels _
    (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs)
    (preDataSpec_of_stagesFrom hS
      (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).hstages).2
    C hF5 hmin fun Wc => (hdata Wc).mono fun θ ⟨Si, ⟨P⟩⟩ =>
      ⟨oddStageModel_of
        (rowTheta_thetaCoeff I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs θ)
        (rowTheta_hζ I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs θ) Si P⟩

end Actual

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
