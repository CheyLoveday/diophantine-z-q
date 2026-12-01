import ZInQKernel.Contrib.OneProof.Ms2OddSide.StageSide
import ZInQKernel.Contrib.OneProof.Ms2OddSide.OddFilter

/-!
# The odd side's consumers from the fixed data

Manuscript `diophantine_zq.tex`, App F (tex 8462–9976) and the odd minimum (tex 10151–10200).

The three consumers of the odd side, proved from the fixed data of this directory:

* **`Wiring.oddStageSource_of_leaves`** (the valid odd stages): `oddStageSource_canonical`
  (PROVED) at the canonical final datum of the bound data, for the sieved actual stage of a
  faithful theta side with the eigenvalue of `E_ℓ`, with the stage-indexed character, `ApBridge`
  PROVED and the attained minimum `OddMinimumTarget` PROVED from the post leaves' `δ`. The
  remaining premises are those of the consumer outside the odd side: (F.3), (3.4), (3.5), (O.8),
  the prepared-filter glue and the advancing precision.
* **`StageRecurrence`**: the stage-indexed form `Ms2OddSide.StageRecurrenceη` (PROVED for the
  sieved actual stage, `stageRecurrenceη_sieved`; its `core` and `oddStageSource` PROVED), and
  `StageRecurrenceη.toStageRecurrence` for the single-character interface when the character is
  constant (the manuscript's character is not, see `MsO6.Assembly`).
* **`MsOddModel.oddDensityModels_actual_of_packages`** (the odd density models):
  `oddDensityModels_thetaLeavesE` (PROVED) at the theta side of the refined leaves, from (F.5)
  on the odd filter, the consumer's minimum with `ExtraDepthAbove`, `NewformLevelBad`, `Adm ℓ`,
  and eventually the unit-squareclass factor `UnitSieveAt`, (O.7) at the extra indices `ExtraO7`
  and a constituent package. The fields `hgood`, `hap`, `hbad`, `supp` are PROVED, and `off`
  is PROVED from `UnitSieveAt`, `ext` is `ExtraO7`.
-/

noncomputable section

open Filter
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Visibility

namespace ZInQ.Manuscript.RC.Ms2OddSide

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.OddDensity ZInQ.Manuscript.RC.MsOddModel
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.ThetaBound
open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose AtkinPin
open ZInQ.Contrib.OneProof.MsFinalGlue

/-! ## The valid odd stages at the canonical final datum -/

section Canonical

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ))
  (T : ℕ → ℤ → Finset ℕ) (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h))

/-- **The valid odd stages at the canonical final datum** (PROVED): for a faithful theta side
on the transported setup with the eigenvalue of `E_ℓ` (`ℓ` admissible, `ModularNewform`), the
sieved actual stage with the stage-indexed character is a valid odd stage on a set of the
ultrafilter, for every budget; `OddMinimumTarget` is the post leaves' `δ`. -/
theorem oddStageSource_canonical (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) (h δ : ℤ)
    (hδ : IsLeast (dataMθ D₀ C₀ T Θ ℓ h).depthSet δ)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Φ : ThetaSideFaithful _ (setupWithChoices (W := dataMθ D₀ C₀ T Θ ℓ h) δ
      (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep)))
    (hap : Φ.ap = MsThetaCM.aqE ℓ) {Sunit : Finset ℕ}
    (hprepV : ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).prepared =
      preparedSeparated Sunit ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).S)
    (hunit : Sunit ⊆ ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).S)
    (hSp : ∀ p ∈ ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).S, p.Prime) {A : ℕ}
    {CE CR Cper Cdet : ℤ}
    (h33 : F3At ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ) A CE)
    (h34 : Gz34CompAt ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ) Cper)
    (h35 : Eq35At ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ) A CR)
    (hvis : VisAt ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ) Cdet)
    (hPrep : PreparedGlue ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ))
    (hM : Tendsto ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).Mθ
      (((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).stages : Filter ℕ) atTop) (WU R : ℕ)
    (hR : 2 ≤ R) :
    ∀ᶠ θ in (((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).stages : Filter ℕ),
      Odd.OddStageSource Φ.Coeff WU R (((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).Mθ θ) δ
        (Φ.etaAt (Φ.o6Eta θ) θ) (ThetaSideFaithful.Good (sievedSupp Φ) θ)
        (fun n => ((dataMθ D₀ C₀ T Θ ℓ h).withChoices h δ).admissible θ n) Φ.ap
        (sievedCoeff Φ Sunit θ) :=
  oddStageSource_sieved Φ (apBridge_of_ap_eq hMN hadm Φ hap) hprepV hunit hSp h33 h34 h35 hvis
    hPrep (oddMinimumTarget_final_bound D₀ C₀ T Θ ℓ h δ hδ) hM WU R hR

end Canonical

/-! ## The odd density models at the refined leaves -/

section Density

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
  {P : Prints} {hMN : ModularNewform} {hℓ' : 0 < ℓ}
  {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}

/-- **The odd density models at the theta side of the refined leaves** (PROVED): the stage-side
fields `hgood` (from `NewformLevelBad`), `hap` (by definition), `hbad` (from `ModularNewform`),
`supp` and `off` (from the division-prime support and `UnitSieveAt`) are discharged; the
remaining inputs are (F.5) on the odd filter, `OddMinimumTarget` with `ExtraDepthAbove`, and
eventually `UnitSieveAt`, `ExtraO7` and a constituent package. -/
theorem oddDensityModels_thetaLeavesE (hB : NewformLevelBad) (hadm : Adm ℓ)
    (Λ : MsThetaCM.ThetaLeavesE P hMN hℓ' I s hr sel)
    (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) (hℓ : 0 < ℓ)
    (hS : StageSupport (boundData s (StageKummer.level ℓ)))
    (hcomp : CompanionLeaf (boundData s (StageKummer.level ℓ)))
    (hU : ¬ (boundData s (StageKummer.level ℓ)).OddEmptyUnit)
    (hJB : (boundData s (StageKummer.level ℓ)).S ⊆ (Λ.toThetaLeaves.toFaithful.odd hL hsign).B)
    (C : ℚ)
    (hF5 : ∀ j (n : ℤ), (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
        (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
        (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
        Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
        Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
        Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
        ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
        Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
        hJB).labelData.oddAdmissible j n →
      ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
        (min ((boundData s (StageKummer.level ℓ)).Mθ j : ℚ)
          (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
        (ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n)))
    (hminA : OddMinimumTarget (boundData s (StageKummer.level ℓ)))
    (hx : ExtraDepthAbove (boundData s (StageKummer.level ℓ)).stages
      (boundData s (StageKummer.level ℓ)).Mθ
      (fun j n => ZInQ.Manuscript.RC.vZ ((boundData s (StageKummer.level ℓ)).aθ j n))
      (boundData s (StageKummer.level ℓ)).admissible
      (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
        (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
        (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
        Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
        Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
        Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
        ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
        Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
        hJB).labelData.oddAdmissible (boundData s (StageKummer.level ℓ)).δo)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in ((boundData s (StageKummer.level ℓ)).stages : Filter ℕ),
      UnitSieveAt Λ.toThetaLeaves.toFaithful
        (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
          (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
          (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
          Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
          Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
          Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
          ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
          Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
          hJB).Sunit θ ∧
      ExtraO7 Λ.toThetaLeaves.toFaithful
        (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
          (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
          (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
          Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
          Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
          Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
          ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
          Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
          hJB).labelData θ ∧
      Nonempty (ConstituentPackage (boundData s (StageKummer.level ℓ))
        (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
          (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
          (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
          Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
          Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
          Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
          ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
          Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
          hJB).labelData Wc θ (Λ.toThetaLeaves.toFaithful.stage θ))) :
    OddDensityModels (boundData s (StageKummer.level ℓ))
      (coordAt I s Λ.toThetaLeaves.toFaithful.F Λ.toThetaLeaves.toFaithful.hr
        (scaleπ I Λ.toThetaLeaves.toFaithful.hr) (scaleQ I Λ.toThetaLeaves.toFaithful.hr)
        (scale_an I Λ.toThetaLeaves.toFaithful.hr) Λ.toThetaLeaves.toFaithful.hN
        Λ.toThetaLeaves.toFaithful.hcop Λ.toThetaLeaves.toFaithful.H
        Λ.toThetaLeaves.toFaithful.hm Λ.toThetaLeaves.toFaithful.J
        Λ.toThetaLeaves.toFaithful.O
        Λ.toThetaLeaves.toFaithful.G Λ.toThetaLeaves.toFaithful.relations
        ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩
        Λ.toThetaLeaves.toFaithful.sel Λ.toThetaLeaves.toFaithful.refs hL hsign hℓ hS hcomp hU
        hJB).labelData :=
  oddDensityModels_actual_E I s _ _ _ _ _ _ _ _ _ _ _ _ Λ.toThetaLeaves.toFaithful.relations
    ⟨Λ.toThetaLeaves.toFaithful.elkik, Λ.toThetaLeaves.toFaithful.kills⟩ _ _ hL hsign hℓ hS
    hcomp hU hJB hB hMN hadm C hF5 hminA hx
    (fun Wc => (hdata Wc).mono fun θ ⟨hu, hx7, hP⟩ =>
      ⟨offFilterVanish_of_unitSieve Λ.toThetaLeaves.toFaithful _ θ (fun _ => Iff.rfl) hu,
        (oddFilterCoeff_iff Λ.toThetaLeaves.toFaithful _ θ).mpr hx7, hP⟩)

end Density

end ZInQ.Manuscript.RC.Ms2OddSide
