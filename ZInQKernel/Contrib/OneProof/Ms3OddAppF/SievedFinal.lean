import ZInQKernel.Contrib.OneProof.Ms3OddAppF.Sieved
import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide

/-!
# The odd-side App F inputs at the canonical final datum through the sieved stage (lane T8)

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) at the actual theta stage whose Schwartz
function carries the fixed unit-squareclass conditions at `avoidSet ℓ h` (tex 8563–8566,
9477–9479), the support of the odd source (tex 9471–9489) and the odd minimum (tex
10151–10200).

`W4OAppF` (in `Ms2Final.W4OddSide`) asks, eventually on the ultrafilter, the statement
`UnitSieveAt` about the repository's actual stage, whose local weights carry no unit-squareclass
factor; that statement is not a property of those weights. In the manuscript the factor is part
of the Schwartz function of the odd source (tex 8563–8566). Here the odd density models at the
same instance and the same canonical label data are produced through the sieved stage:

* `ms3_hleg_of` (PROVED): the Legendre vanishing of the actual coefficients, read on any datum
  with the same stages, precision and `h_*`;
* `OddAppFSieved` (definition, data): the inputs `C`, (F.5), `ExtraDepthAbove`, and eventually on the
  ultrafilter for every cutoff (O.7) at the extra indices (`OddFilterCoeff`) and a corrected
  package at the sieved stage (`SievedOddPackage`). There is no `UnitSieveAt` field and no
  `ConstituentPackage` field;
* **`ms3_oddModels`** (PROVED): the conclusion of `w4o_oddModels` (the same `OddDensityModels`
  at the same datum and label data) from `OddAppFSieved` and the post leaves' `δ`. Every stage-side
  input of the stage model is PROVED from the genuine stage (`hgood` from the unit modulus,
  `hbad` from `ModularNewform` and `Adm ℓ`, the support, the phases, the eigenvalue, the
  Legendre vanishing, and `off` from the sieve).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff SupportVanish)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final

/-! ## The Legendre vanishing on a datum with the same stages -/

section Generic

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]

/-- **The Legendre vanishing of the actual coefficients** (PROVED; tex 2531–2532, from the proved
division-prime local support), read on the theta side of any datum `W'` with the theta stages,
precision and `h_*` of the faithful input. -/
theorem ms3_hleg_of (Φ : ThetaSideFaithful I s) {W' : WData ℓ}
    (T : Visibility.ThetaSide W'.toRCData Φ.Coeff) (θ : ℕ)
    (hT : ∀ x, Visibility.thetaCoeff (T.S θ) x = Visibility.thetaCoeff (Φ.theta.S θ) x)
    (hM : W'.Mθ θ = W.Mθ θ) (hh : W'.hstar = W.hstar) (n : ℕ)
    (hleg : legendreSym (Φ.stage θ).ell (n : ℤ) ≠ 1) :
    (2 : Φ.Coeff) ^ W'.Mθ θ ∣ Visibility.thetaCoeff (T.S θ) ((-W'.hstar * n : ℤ) : ℚ) := by
  have hz := Ms2OddSide.stageCoeff_eq_zero_of_legendre Φ θ n hleg
  rw [ThetaSideFaithful.stageCoeff, Ms2OddSide.mk_eq_zero_iff] at hz
  rw [hT, hM, hh]
  exact hz

end Generic

/-! ## The canonical final datum -/

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}


/-- **The unit-squareclass statement at the canonical final datum, on the sieved stage**
(PROVED): for the sieved actual stage of the leaves at the unit support `avoidSet ℓ h`, every
squarefree index outside `positivePrepared (avoidSet ℓ h)` has coefficient zero (the statement
`UnitSieveAt` of `W4OAppF`, read on the stage whose Schwartz function carries the factor). -/
theorem ms3_unitSieve_sieved (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) →
      ∀ h : ℤ, IsGenusPartner ℓ h → Odd2Leaves P hM hadm.1 (Θ ℓ h))
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {O' : Type} [CommRing O']
    (ι : (@ThetaSideFaithful.Coeff ℓ _ _ _ _ (neZero_newformLevel P hadm.1)
      (neZero_level P hadm.1) (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)))
      →+* O') (θ n : ℕ) (hn : Squarefree n)
    (hp : ¬ Stages.positivePrepared (avoidSet ℓ h) (n : ℤ)) :
    (Ms2OddSide.sievedS (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq) ι
      (odd2_stage (X ℓ hadm hSel h hG) θ)).aθ n = 0 := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  exact sievedS_aθ_eq_zero ι _ (by
    rw [Ms2OddSide.stage_m (odd2_faithful (X ℓ hadm hSel h hG)) θ]
    exact w4o_m_pos (odd2_faithful (X ℓ hadm hSel h hG))) n hn hp

/-- **The odd-side App F inputs through the sieved stage** at the instance `odd2_odd`: the
constant `C` and (F.5) on the intrinsic odd filter, the extra depths `ExtraDepthAbove δ`, and,
eventually on the ultrafilter for every cutoff, (O.7) at the extra indices and a corrected
package at the sieved actual stage (unit support `avoidSet ℓ h`). Kind: definition (data). -/
structure OddAppFSieved (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)) : Type 1 where
  /-- the constant of (F.5) -/
  C : ℚ
  /-- (F.5) on the intrinsic odd filter -/
  hF5 : ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j : ℚ)
        (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
          (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
  /-- the depths along the extra indices of the odd filter stay above `δ` -/
  hx : ExtraDepthAbove ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
    (fun j n => ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible δ
  /-- (O.7) at the extra indices and the corrected packages at the sieved actual stages -/
  hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ ∧
    Nonempty (SievedOddPackage (avoidSet ℓ h) (fun q hq => avoidSet_prime q hq)
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))

/-- **The odd density models through the sieved stage** (PROVED): the conclusion of
`w4o_oddModels`, from `OddAppFSieved` and the post leaves' `δ`. `hmin` is `w4o_hmin`; the stage
models are `sievedOddStageModel` at the actual stages of the leaves, with every stage-side
input proved from the genuine stage. -/
theorem ms3_oddModels (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (hδ : IsLeast (dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).depthSet δ)
    (o : OddAppFSieved (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c) :
    OddDensityModels
      ((canonDataK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ
        h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData := by
  have := neZero_newformLevel P hadm.1
  have := neZero_level P hadm.1
  have := isElliptic_EcurveZ hadm.1
  let J := oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)
  let Φ := odd2_faithful (X ℓ hadm hSel h hG)
  have hMt : Tendsto ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).Mθ (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).stages : Filter ℕ) atTop := by
    rw [J.hstages.Mθ_eq, J.hstages.stages_eq]
    have h1 : Tendsto (fun i : ℕ => J.a + 1 + 1 + i) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_left i _) tendsto_id
    exact h1.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  exact sieved_oddDensityModels _ J.T (fun θ => odd2_stage (X ℓ hadm hSel h hG) θ) Φ.hm
    (w4o_m_pos Φ) (fun θ => Ms2OddSide.stage_m Φ θ) (fun _ _ => rfl) hMt o.C o.hF5
    (w4o_hmin hK X hB hadm hSel hG hodd hℓ c hδ o.hx)
    (fun θ n hn => ms3_hleg_of Φ J.T θ (fun _ => rfl) rfl rfl n hn)
    (fun θ => w4o_hgood_of Φ _ θ (w4o_unit_dvd_of Φ _ rfl) rfl)
    (fun θ => odd2_stage_ap (X ℓ hadm hSel h hG) θ)
    (fun θ => w4o_hbad_of hM hadm Φ θ)
    (fun θ => w4o_supp_of Φ θ)
    (fun θ n _ hD => odd2_hζ (X ℓ hadm hSel h hG) θ n hD)
    o.hdata

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddAppF
