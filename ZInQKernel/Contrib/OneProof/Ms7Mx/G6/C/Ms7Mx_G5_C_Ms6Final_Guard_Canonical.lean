import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms6Final_Guard_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsFinalGlue_Address

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_Canonical` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms6Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even EvenReading KSplitSeed KSplitOldUnit CompanionUnit
open ZInQ.Manuscript.RC.Wiring.KernelFields
/-- **`kSelectionGNC` satisfies `KSpecNB`** (PROVED from BCDT and Hasse's bound, as
`kSelection_kSpec`). -/
theorem kSelectionG_kSpecNBNC (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hH : PrintsAnalytic.HasseConvergence) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) :
    KSpecNB (kSelectionGNC C₀ T) where
  disjoint ℓ h := by
    unfold kSelectionGNC
    split
    · split
      · rename_i hA
        rw [Finset.disjoint_left]
        intro p hp hpk
        exact (Classical.choice hA).filter.2.2.2 p (avoidSet_subset_exclusions ℓ (T ℓ h) h hp)
          (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hpk))
      · exact avoidSet_disjoint_kChoice ℓ h
    · exact avoidSet_disjoint_kChoice ℓ h
  companion ℓ h hℓ hex := by
    unfold kSelectionGNC
    rw [dite_eq_left_of_eq_true (eq_true hℓ.1)]
    split
    · exact isCompanionFor_of_selectionNBNC hB hH hℓ
        (hstar_ne_zero_of_isCompanionFor hex.choose_spec) _
    · exact kChoice_spec hex

/-- `KSpecNB` of the guarded selection-based `k` (PROVED, BCDT from `Prints`, Hasse's bound
PROVED). -/
theorem kSpecMGNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) : KSpecNB (kSelectionGNC C₀ T) :=
  kSelectionG_kSpecNBNC P.oddModular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved C₀ T

end ZInQ.Contrib.OneProof.Ms6Final
