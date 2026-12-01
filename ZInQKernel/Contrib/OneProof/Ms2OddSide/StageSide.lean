import ZInQKernel.Contrib.OneProof.Ms2OddSide.Level
import ZInQKernel.Contrib.OneProof.Ms2OddSide.Minimum
import ZInQKernel.Contrib.OneProof.MsThetaCM.ApTie

/-!
# The stage-side inputs of the odd density models with the eigenvalue of `E_ℓ`

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) at the actual theta stage, Proposition F.2
(the Hecke behaviour of `P_M`), the support of the odd source (tex 9471–9481) and the odd minimum
(tex 10151–10200).

`MsOddModel.StageSideInputs` lists, at the actual stage, `hgood`, `hap`, `hbad`, `supp`, `off`,
`ext`. With the Hecke packets of the rows stated at the eigenvalue of `E_ℓ` (as in the refined
leaves `MsThetaCM.ThetaLeavesE`, whose packets are at `aqE ℓ`, which is `apo ℓ` by definition):

* `hap` holds by definition (`actualStages_hap`, `rfl`);
* `hbad` is PROVED from `ModularNewform` and `Adm ℓ` (`Ms2OddSide.actualStages_hbad`);
* `supp` is PROVED (`MsOddModel.actualStages_supportVanish`);
* `hgood` is PROVED from the input `MsOddModel.NewformLevelBad` (Carayol's Théorème A with the
  definition of the conductor; UNREAD) and the level condition above.

Results (PROVED):
* `aqE_eq_apo`: `aqE ℓ = apo ℓ` (`rfl`);
* `coord_stageSideInputs_E`: `StageSideInputs` from `NewformLevelBad`, `ModularNewform`, `Adm ℓ`,
  `OffFilterVanish` and `OddFilterCoeff`;
* `coord_admissible_sub_odd`: the admissible rows lie in the intrinsic odd filter of the
  coordinated label data;
* `oddDensityModels_actual_E`: `OddDensityModels` at the actual stages from (F.5) on the odd
  filter, the consumer's minimum `OddMinimumTarget` together with `ExtraDepthAbove`, and
  eventually `OffFilterVanish`, `OddFilterCoeff` and a constituent package.
-/

noncomputable section

open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.OddDensity ZInQ.Manuscript.RC.MsOddModel Filter
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)

/-- **`a_q(E_ℓ)` is the eigenvalue `apo ℓ` of the odd density models** (PROVED, `rfl`). -/
theorem aqE_eq_apo (ℓ : ℕ) : MsThetaCM.aqE ℓ = apo ℓ := rfl

section Actual

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Stages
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
  (hm : (m : ℤ) = -W.hstar) {X : ℕ → PMAdelic.CoarseFibre}
  (J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i))
  (O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) hN (hcop i) (X i) (J i))
  (G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) π hQ))
  (relations : ∀ i, (G i).Relations (MsThetaCM.aqE ℓ))
  (cusps : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
      (J0Cusps.algebraicCuspClass (StageKummer.level ℓ)) ∧ ∀ i, (G i).KillsTranslation L)
  (sel : ∀ D, W.prepared D → (I.selG D).isSome)
  (refs : ∀ i D (hD : W.admissible i D),
    RowReference I s F hr π hQ han hN hcop H hm J O G relations sel i D hD)

/-- **The field `hap` at the actual stage** (PROVED, `rfl`): the stage's eigenvalue is the
eigenvalue of its Hecke packets, `a_q(E_ℓ) = apo ℓ`. -/
theorem actualStages_hap (θ : ℕ) :
    (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ).ap = apo ℓ :=
  rfl

variable (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData) (hℓ : 0 < ℓ)
  (hS : StageSupport (boundData s (StageKummer.level ℓ)))
  (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
  (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
  (hJB : (boundData s (StageKummer.level ℓ)).S ⊆
    (rowOdd I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign).B)

/-- **The stage-side inputs at the coordinated actual stage** (PROVED): `hgood` from
`NewformLevelBad`, `hap` by definition, `hbad` from `ModularNewform` and `Adm ℓ`, `supp` proved;
the remaining fields are `off` and `ext`. -/
theorem coord_stageSideInputs_E (hB : NewformLevelBad) (hMN : ModularNewform) (hadm : Adm ℓ)
    (θ : ℕ)
    (hoff : OffFilterVanish (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs
      hL hsign hℓ hS hcomp hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ)
    (hext : OddFilterCoeff (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs
      hL hsign hℓ hS hcomp hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ) :
    StageSideInputs (boundData s (StageKummer.level ℓ))
      (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
        hU hJB).labelData
      (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ
      (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ) :=
  coord_stageSideInputs I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ
    hS hcomp hU hJB hB (three_ell_dvd_level hMN hadm) θ rfl hoff hext

/-- **The admissible rows lie in the intrinsic odd filter of the coordinated label data**
(PROVED). -/
theorem coord_admissible_sub_odd :
    ∀ θ d, (boundData s (StageKummer.level ℓ)).admissible θ d →
      (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
        hU hJB).labelData.oddAdmissible θ d := by
  intro θ d hd
  refine admissible_sub_odd _ (fun θ' d' hd' p hp _ => ?_) θ d hd
  change W.admissible θ' d' at hd'
  rw [s.hstages.admissible_eq] at hd'
  have hprep := (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ
    hS hcomp hU hJB).prepared_eq
  have h1 : (boundData s (StageKummer.level ℓ)).prepared d' := hd'.1
  rw [hprep] at h1
  exact h1.2 p hp

/-- **The odd density models at the actual stages with the eigenvalue of `E_ℓ`** (PROVED): from
(F.5) on the intrinsic odd filter, the consumer's minimum `OddMinimumTarget` and
`ExtraDepthAbove` (together equivalent to the field `hmin`, `hmin_iff_extra`),
`NewformLevelBad`, `ModularNewform`, `Adm ℓ`, and, for every cutoff, eventually on the
ultrafilter, `OffFilterVanish`, `OddFilterCoeff` and a constituent package at the actual
stage. -/
theorem oddDensityModels_actual_E (hB : NewformLevelBad) (hMN : ModularNewform) (hadm : Adm ℓ)
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL
        hsign hℓ hS hcomp hU hJB).labelData.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hminA : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hx : ExtraDepthAbove (boundData s (StageKummer.level ℓ)).stages
      (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      (boundData s (StageKummer.level ℓ)).admissible
      (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
        hU hJB).labelData.oddAdmissible (boundData s (StageKummer.level ℓ)).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in ((boundData s (StageKummer.level ℓ)).stages : Filter ℕ),
      OffFilterVanish (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL
          hsign hℓ hS hcomp hU hJB).labelData
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ ∧
      OddFilterCoeff (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL
          hsign hℓ hS hcomp hU hJB).labelData
        (rowTheta I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs) θ ∧
      Nonempty (ConstituentPackage (boundData s (StageKummer.level ℓ))
        (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
          hU hJB).labelData Wc θ
        (actualStages I s F hr π hQ han hN hcop H hm J O G relations θ))) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (coordAt I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL hsign hℓ hS hcomp
        hU hJB).labelData :=
  oddDensityModels_actual_of_packages hL hsign hℓ hS hcomp hU hJB C hF5
    ((hmin_iff_extra _ (coord_admissible_sub_odd I s F hr π hQ han hN hcop H hm J O G relations
      cusps sel refs hL hsign hℓ hS hcomp hU hJB) hminA).mpr hx)
    (fun Wc => (hdata Wc).mono fun θ ⟨hoff, hext, hP⟩ =>
      ⟨coord_stageSideInputs_E I s F hr π hQ han hN hcop H hm J O G relations cusps sel refs hL
        hsign hℓ hS hcomp hU hJB hB hMN hadm θ hoff hext, hP⟩)

end Actual

end ZInQ.Manuscript.RC.Ms2OddSide
