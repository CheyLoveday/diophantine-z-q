import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsFinalGlue_Address
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsThetaCM_ApTie

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms2Final_Odd` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.OddDensity (StageModel oddDensityModels_of_stageModels)
open ZInQ.Manuscript.RC.MsOddModel (StageSideInputs ConstituentPackage stageModel_of)
open ZInQ.Manuscript.RC.MsThetaCM (ThetaLeavesENBNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar oddStagedWithChoicesNC
  canonCoordInputsKNBNC)
open Filter
section Local

variable (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
  {W : WData ℓ}
/-- **The per-datum leaves of the odd side** at a stage setup `Θ` of a datum `W`: the rational
scale and the row-total selection of `Θ.I`, the theta-side leaves with the Hecke eigenvalue
`a_q(E_ℓ)` at the setup `Θ.s` (`ThetaLeavesENBNC`, Proposition F.2), and the multiplier clause at
the setup's multiplier `Θ.L`. Kind: definition (data). -/
structure Odd2LeavesNBNC (Θ : ThetaSetupNC W) : Type 1 where
  /-- the scale of `Θ.I` is rational -/
  hr : ∃ c : ℚ, (c : ℂ) = Θ.I.κ
  /-- the genus selection has a value at every prepared parameter -/
  sel : ∀ D, W.prepared D → (Θ.I.selG D).isSome
  /-- the theta-side leaves with Hecke eigenvalue `a_q(E_ℓ)` -/
  Λ : @ThetaLeavesENBNC P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
    (isElliptic_EcurveZ hℓ.1) hr sel
  /-- the multiplier `Θ.L` kills the native torsion -/
  hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L

/-- **The odd sign on a datum with a stage setup** (PROVED): the admissible parameters of `W` are
prepared (`StagesFrom`), and prepared parameters are positive-prepared at `Sunit ⊇ S₀(ℓ)`. -/
theorem odd2_hsignNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (Θ : ThetaSetupNC W)
    (shim : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {Sunit : Finset ℕ}
    (hprep : W.prepared = preparedSeparated Sunit W.S) (hbase : S0 ℓ ⊆ Sunit) :
    Visibility.AdmissibleOddSign W.toRCData :=
  OddStagedLeaf.admissibleOddSign_of_positivePreparedNB
    (OddStagedLeaf.bfhTwistSign_of_fieldsNB P shim car fal) P.oddModular hadm
    (rootNumberNode_proofNB P ℓ hadm hSel) hbase fun θ Dd hD => by
      have hD' : W.admissible θ Dd := hD
      rw [Θ.s.hstages.admissible_eq] at hD'
      have hp := hD'.1
      rw [hprep] at hp
      exact hp.1

variable {P hM hℓ} {Θ : ThetaSetupNC W}
/-- The faithful theta-side input of the leaves (definition). -/
abbrev odd2_faithfulNBNC (X : Odd2LeavesNBNC P hM hℓ Θ) :
    @ThetaSideFaithfulNC ℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
      (isElliptic_EcurveZ hℓ.1) :=
  @ThetaLeavesNBNC.toFaithful P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
    (isElliptic_EcurveZ hℓ.1) X.hr X.sel
    (@ThetaLeavesENBNC.toThetaLeaves P hM ℓ hℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ)
      (neZero_levelNB P hℓ) (isElliptic_EcurveZ hℓ.1) X.hr X.sel X.Λ)

/-- **The odd staged instance of the leaves** (definition): `ThetaSideFaithfulNC.odd` (that is,
`rowOddNC` of the actual stages) of the faithful input, on the bound data of `Θ.s`. -/
def odd2_instanceNBNC (X : Odd2LeavesNBNC P hM hℓ Θ) (hsign : Visibility.AdmissibleOddSign W.toRCData) :
    OddStagedInstanceNC (boundDataNC Θ.s (StageKummer.level ℓ)) :=
  @ThetaSideFaithfulNC.odd ℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
    (isElliptic_EcurveZ hℓ.1) (odd2_faithfulNBNC X) X.hL hsign

/-- The stage eigenvalue of the faithful input is `a_q(E_ℓ)` (PROVED, `rfl`). -/
theorem odd2_stage_apNBNC (X : Odd2LeavesNBNC P hM hℓ Θ) (θ : ℕ) :
    (@ThetaSideFaithfulNC.stage ℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
      (isElliptic_EcurveZ hℓ.1) (odd2_faithfulNBNC X) θ).ap = AddressGenuine.apo ℓ := by
  funext q
  rfl

/-- The phases of the theta side of the leaves are two-power roots of unity at every admissible
index (PROVED, `boundThetaSide_ζ_twoPower` at the actual stages and rows). -/
theorem odd2_hζNBNC (X : Odd2LeavesNBNC P hM hℓ Θ) (θ n : ℕ) (hD : W.admissible θ n) :
    ∃ k : ℕ, (@ThetaSideFaithfulNC.theta ℓ W Θ.I Θ.L Θ.s (neZero_newformLevelNB P hℓ)
      (neZero_levelNB P hℓ) (isElliptic_EcurveZ hℓ.1) (odd2_faithfulNBNC X)).ζ θ n ^ (2 ^ k : ℕ) = 1 := by
  have := neZero_newformLevelNB P hℓ
  have := neZero_levelNB P hℓ
  have := isElliptic_EcurveZ hℓ.1
  exact MsOddModel.boundThetaSide_ζ_twoPowerNC Θ.s (fun i => (odd2_faithfulNBNC X).stage i)
    (fun i D hD => (odd2_faithfulNBNC X).rows i D hD)
    (contractAtNC Θ.I Θ.s (odd2_faithfulNBNC X).F (odd2_faithfulNBNC X).hN (odd2_faithfulNBNC X).H) θ n hD

end Local

section PostField

variable {P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB}
  {hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ}
  {C₀ : ∀ ℓ : ℕ, Even.CentralNormalizationNC (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ}
/-- The actual theta stage of the leaves at `θ` (definition). -/
abbrev odd2_stageNBNC {ℓ : ℕ} {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {W : WData ℓ} {Θ' : ThetaSetupNC W}
    (X : Odd2LeavesNBNC P hM hℓ Θ') (θ : ℕ) :=
  @ThetaSideFaithfulNC.stage ℓ W Θ'.I Θ'.L Θ'.s (neZero_newformLevelNB P hℓ) (neZero_levelNB P hℓ)
    (isElliptic_EcurveZ hℓ.1) (odd2_faithfulNBNC X) θ

end PostField

end ZInQ.Contrib.OneProof.Ms2Final
