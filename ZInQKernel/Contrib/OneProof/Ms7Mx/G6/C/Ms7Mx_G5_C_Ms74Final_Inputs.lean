import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7E1_Level

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms74Final_Inputs` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms74Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.GenusData (GenusLeavesNB genusOddInstance_of_leavesNBNC)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusionNC)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E1 (MinimalBadDividesLevel LevelSupport3
  padicValNat_ecurveDeltaNat_of_dvd padicValRat_ecurve_Δ)
section Pins

variable (Lv : GenusLeavesNB) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ)
/-- **The pins of the guarded stage setups, the exclusion set as in the text** (Prop, a
specification of `Θ`; tex 8366–8368): `hI` as `Ms6Final.SetupPins3G.hI`; `hB`: the exclusion set of
every setup contains the support of `k` and the primes of `N φ(N)` (the text: these primes and any
other finite set). -/
structure SetupPins74NBNC (Θ : ThetaFamGNBNC Lv D₀ C₀ T) : Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) (hc : Cond3GNBNC D₀ C₀ T ℓ h),
    HEq (Θ ℓ h hadm hSel hG).I
      (genusOddInstance_of_leavesNBNC Lv hc.1 (W0GNC D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1.1))
  hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h),
    supportOfK (kSelectionGNC C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆
      (Θ ℓ h hadm hSel hG).s.B

variable {Lv D₀ C₀ T} {ℓ : ℕ} {h : ℤ}
/-- **The support lies in the exclusion set** (PROVED; replaces `Ms6Final.hB3P`). -/
theorem hB74NBNC (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B) :
    supportOfK (kSelectionGNC C₀ T) ℓ h ⊆ s.s.B :=
  Finset.subset_union_left.trans hB

/-- **The tame exclusion** (PROVED; replaces `Ms6Final.tame3P`). -/
theorem tame74NBNC (s : ThetaSetupNC ((dataMGNC (base3GNBNC Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionGNC C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B)
    [NeZero (StageKummer.level ℓ)] : TameExclusionNC s.s := by
  unfold TameExclusionNC
  exact Finset.subset_union_right.trans hB

end Pins

end ZInQ.Contrib.OneProof.Ms74Final
