import ZInQKernel.Contrib.OneProof.MsOddModel.ActualStage
import ZInQKernel.Contrib.OneProof.MsOddModel.Minimum

/-!
# The odd stage model at the actual theta stage from the constituent package

Tex 9446–9976 (App F) read at the actual theta stage of App G. The stage model `StageModel` of
`OddDensity` has two kinds of fields.

* **Stage-side fields** (`S`, `E`, `ι`-image theta series, index, zero, phases, sieve, off-filter
  vanishing, extension, good primes, elliptic coefficients). Here `S` and `E` are CONSTRUCTED from
  the actual stage (`actualS`, `actualE`), and `hm`, `hH`, `zero`, `hζ`, `hphase` are PROVED.
  `sieve`, `off`, `extend` are reduced to the statements `SupportVanish`, `OffFilterVanish`,
  `OddFilterCoeff` about the actual stage and theta side alone; `hgood`, `hap`, `hbad` are
  statements relating the support of the actual local data to the label modulus and the curve.
  They are collected in `StageSideInputs` (no constituent model enters).
* **Constituent fields**: the constituent model of `θ H_U` at one stage (the trace module, its
  Fourier data, the operators at good primes, the local inputs, unramifiedness, continuity). They
  are collected in `ConstituentPackage`; its `hexp` is stated for the constructed stage and lift.

* `stageModel_of` (definition): a `StageModel` from the stage-side inputs and the constituent
  package at a stage `st` whose theta coefficients are those of the theta side.
* `rowTheta_stageModel` (definition): at the actual theta side `rowTheta …` and its actual stage
  `actualStages … θ` (the theta-coefficient identity is `rfl`).
* `oddInputs_rowTheta` (PROVED): the odd inputs at the actual theta side from (F.5), the attained
  minimum, and eventually on the ultrafilter the stage-side inputs and the constituent package.
* `oddDensityModels_actual_of_packages` (PROVED): `OddDensityModels` at the actual stages.
-/

noncomputable section

open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.MsOddModel

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.TraceLimits ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.O12Theta ZInQ.Manuscript.RC.OddDensity Filter
open ZInQ.Manuscript.RC.Symbols ZInQ.Manuscript.RC.O12StageVal ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped MatrixGroups

section Generic

variable {ℓ : ℕ} (W : WData ℓ) (D : LabelData W) {O : Type} [CommRing O]
  (T : ThetaSide W.toRCData O) {N : ℕ} {hN : 0 < N} (Wc θ : ℕ)
  (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar))

/-- **The stage-side inputs at the actual stage `st`** (statements about `st` and the theta side
only):
* `hgood`: the good primes of the stage types avoid the support of the local data;
* `hap`: the stage's elliptic coefficients are `a_p(E_ℓ)` (tex 9471–9478);
* `hbad`: primes outside the support avoid `6ℓ` (tex 9471–9478);
* `supp`: integral support at the support primes (tex 9474–9481);
* `off`: vanishing off the intrinsic odd filter (tex 2530–2532, 9092, 9702–9704);
* `ext`: (O.7) at the extra indices of the intrinsic odd filter (tex 2027–2029, 9481–9483,
  10594–10596). -/
structure StageSideInputs : Prop where
  hgood : ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ st.weights.support
  hap : st.ap = apo ℓ
  hbad : ∀ p, p.Prime → p ∉ st.weights.support → ¬ (p : ℤ) ∣ 6 * (ℓ : ℤ)
  supp : SupportVanish st
  off : OffFilterVanish D T θ
  ext : OddFilterCoeff D T θ

/-- **The constituent package at one stage and budget** (tex 9638–9976): the constituent model of
the forms `F_U = θ H_U` with its coefficient inclusion `ι`, its Fourier data matching the Fourier
coefficients of the constructed lift, the operators at good primes, the determinant Fourier data,
the formwise Hecke identities, the local inputs, unramifiedness, continuity and openness. -/
structure ConstituentPackage : Type 1 where
  X : GaloisConstituentModel (D.T₁ θ) (Rodd W D θ) (apo ℓ) (Wc + 1) (stageChar D.m₁ (D.ℓ₀ θ))
  [czO : CharZero X.O]
  [domO : IsDomain X.O]
  [czK : CharZero X.K]
  [topK : TopologicalSpace X.K]
  [trK : IsTopologicalRing X.K]
  ι : O →+* X.O
  hmax : X.m.IsMaximal
  A : FourierData X
  hexp : ∀ (Dv : Divisions (actualE ι st) W.δo Wc 2 (fun n => D.oddAdmissible θ n))
    (U : Finset ℕ) (hu : Admissible (actualS ι st) Wc U), (∀ p ∈ U, (D.T₁ θ).Good p) →
      U.card + 1 ≤ Wc + 1 → ∀ n, A.coeff n (X.F U) = (actualE ι st).FourierF Dv hu n
  avoid : Finset ℕ
  ops : GoodOperators (D.T₁ θ) avoid X.frob X.ρ X.Λ
  DF : ∀ U, DeterminantFourierData ops X.m (X.F U)
  hDF : ∀ U, (DF U).coeff = A.coeff
  hhecke : A.FormwiseHecke
  localData : LocalInput A
  unr : ∀ U : Finset ℕ, (∀ s ∈ U, (D.T₁ θ).Good s) → U.card + 1 ≤ Wc + 1 →
    ∃ Sx : Finset ℕ, ∀ q : ℕ, (D.T₁ θ).Good q → q ∉ U → q ∉ Sx →
      ∀ Q : Ideal Zbar, Q.IsMaximal → ((q : ℤ) : Zbar) ∈ Q →
        ∀ σ ∈ Q.inertia GalQ, ∀ g : GalQ, ∀ U' ⊆ U,
          tV X.ρ (g * σ) (X.F U' : X.I → X.K) = tV X.ρ g (X.F U')
  hcont : ContinuousOperators X.ρ X.Λ
  hmfrak : IsOpen ((X.m • (⊤ : Submodule X.O X.Λ) : Submodule X.O X.Λ) : Set X.Λ)

attribute [instance] ConstituentPackage.czO ConstituentPackage.domO ConstituentPackage.czK
  ConstituentPackage.topK ConstituentPackage.trK

variable {W D T Wc θ st}

/-- **The stage model from the stage-side inputs and the constituent package** (definition).
The finite stage and its lift are the actual ones (`actualS`, `actualE`); `hm`, `hH`, `zero`,
`hphase` are proved at the stage, `hζ` is supplied as a proved statement about the theta side,
and `sieve`, `off`, `extend` are derived from `StageSideInputs`. -/
def stageModel_of (hS : ∀ x : ℚ, thetaCoeff (T.S θ) x = thetaCoeff st.visibility x)
    (hζ : ∀ n : ℕ, Squarefree n → W.admissible θ n → ∃ k : ℕ, T.ζ θ n ^ (2 ^ k : ℕ) = 1)
    (I : StageSideInputs W D T θ st) (P : ConstituentPackage W D Wc θ st) :
    StageModel W D T Wc θ where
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
  avoid := P.avoid
  ops := P.ops
  DF := P.DF
  hDF := P.hDF
  hhecke := P.hhecke
  localData := P.localData
  unr := P.unr
  hcont := P.hcont
  hmfrak := P.hmfrak

end Generic

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
open ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin PicardFibers Eichler Adelic ThetaJoin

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
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)

/-- The theta coefficients of the actual theta side are those of the actual stage (PROVED,
`rfl`). -/
theorem rowTheta_thetaCoeff (θ : ℕ) (x : ℚ) :
    thetaCoeff ((rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs).S θ) x =
      thetaCoeff (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).visibility x :=
  rfl

/-- **The stage model at the actual theta side** (definition): the actual stage
`actualStages … θ`, the proved phases `rowTheta_hζ`, the stage-side inputs and the constituent
package. -/
def rowTheta_stageModel {D : LabelData (boundData s (StageKummer.level ℓ))} {Wc θ : ℕ}
    (Si : StageSideInputs (boundData s (StageKummer.level ℓ)) D
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
      (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ))
    (P : ConstituentPackage (boundData s (StageKummer.level ℓ)) D Wc θ
      (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ)) :
    StageModel (boundData s (StageKummer.level ℓ)) D
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) Wc θ :=
  stageModel_of (rowTheta_thetaCoeff I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs
      θ)
    (rowTheta_hζ I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs θ) Si P

/-- **The odd inputs at the actual theta side** (PROVED) from (F.5), the attained minimum on the
intrinsic odd filter, and, for every cutoff, eventually on the ultrafilter, the stage-side inputs
and a constituent package at the actual stage. -/
theorem oddInputs_rowTheta {D : LabelData (boundData s (StageKummer.level ℓ))} (C : ℚ)
    (hF5 : ∀ j (n : ℤ), D.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hmin : IsLeast (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.DepthSet
      (boundData s (StageKummer.level ℓ)).stages (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      D.oddAdmissible) (boundData s (StageKummer.level ℓ)).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in ((boundData s (StageKummer.level ℓ)).stages : Filter ℕ),
      StageSideInputs (boundData s (StageKummer.level ℓ)) D
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) ∧
      Nonempty (ConstituentPackage (boundData s (StageKummer.level ℓ)) D Wc θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ))) :
    OddInputs (boundData s (StageKummer.level ℓ)) D
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) :=
  ⟨C, hF5, hmin, fun Wc => (hdata Wc).mono fun _ ⟨Si, ⟨P⟩⟩ =>
    ⟨rowTheta_stageModel I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs Si P⟩⟩

variable {I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs}

/-- **The odd density models at the actual theta stages from the constituent packages**
(PROVED), for the coordinated label data of the odd staged instance of the actual stages. -/
theorem oddDensityModels_actual_of_packages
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
      Nonempty (ConstituentPackage (boundData s (StageKummer.level ℓ))
        (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
          (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
          hJB).labelData Wc θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ))) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (AddressLeaf.CoordInputs.ofStaged hℓ hS hcomp hU
        (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign)
        hJB).labelData :=
  oddDensityModels_actual hℓ hS hcomp hU hJB
    (oddInputs_rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs C hF5 hmin
      hdata)

end Actual

end ZInQ.Manuscript.RC.MsOddModel
