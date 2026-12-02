import ZInQKernel.Contrib.OneProof.RCKernelFields.FieldsK
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Hasse_Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Companion_Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate6
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RCKernelFields.FieldsK`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
/-- **The specification of a choice of the final companion.** `disjoint`: the primes of the
chosen `k` avoid the avoidance set, at every `ℓ` and `h`. `companion`: at `ℓ > 0`, whenever some
integer has the properties `IsCompanionFor ℓ h`, the chosen `k` has them. -/
structure KSpecNB (kSel : ℕ → ℤ → ℤ) : Prop where
  disjoint : ∀ (ℓ : ℕ) (h : ℤ), Disjoint (avoidSet ℓ h) (kSel ℓ h).natAbs.primeFactors
  companion : ∀ (ℓ : ℕ) (h : ℤ), ZInQ.Contrib.CloudB3RC53.Adm ℓ → (∃ k, IsCompanionFor ℓ h k) →
    IsCompanionFor ℓ h (kSel ℓ h)

/-- **`PreLeaves.stage_support` over a choice satisfying `KSpecNB`** (PROVED, at every `ℓ` and
`h`): the support `avoidSet ∪ primes(k)` consists of primes and contains `S₀` and the primes of
`h`; the intrinsic unit support is `avoidSet`, disjoint from the primes of `k` by
`KSpecNB.disjoint`. -/
theorem stageSupport_canonDataKNB (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpecNB kSel) (ℓ : ℕ) (h : ℤ) :
    StageSupport ((canonDataK D₀ kSel ℓ h).withHstar h) where
  support_prime := supportOfK_prime
  support_base := (S0_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK kSel ℓ h)
  support_hstar := (hstar_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK kSel ℓ h)
  prepared_eq := ⟨avoidSet ℓ h, avoidSet_subset_supportOfK kSel ℓ h, S0_subset_avoidSet ℓ h,
    hstar_subset_avoidSet ℓ h, hK.disjoint ℓ h, rfl⟩

/-- **`PostLeaves.companion` over a choice satisfying `KSpecNB`** (PROVED from
`Companion.companionLeaf_ofNB`, `exists_isCompanionForNB` and `KSpecNB.companion`), with `LstarTargetOdd`
by `lstarTarget_ofNB` from the odd instance, an explicit input. -/
theorem companionLeaf_canonDataKNB (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpecNB kSel)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hRN : Nonvanishing.FromRC8.RootNumberExistsM)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hodd : Nonempty (OddStagedInstance ((canonDataK D₀ kSel ℓ h).withHstar h))) (δ : ℤ) :
    CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ) := by
  obtain ⟨I⟩ := hodd
  have hL : LstarTargetOdd ((canonDataK D₀ kSel ℓ h).withHstar h).toRCData :=
    lstarTarget_ofNB hℓ hRN (lstarNormalized_of_instance I.toOddInstance.toGenusOddInstance) hBCDT
  obtain ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0, -⟩ :=
    hK.companion ℓ h hℓ (exists_isCompanionForNB hHL hTS hBCDT hℓ hw hG.1.ne)
  exact Companion.companionLeaf_ofNB _ hL ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0⟩
    (fun p hp hpd => Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hk0.ne⟩))

end ZInQ.Manuscript.RC.Wiring.KernelFields
