import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_FieldsK
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_OddModels

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_FieldsK` (generated): its declarations over the central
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
namespace ZInQ.Manuscript.RC.Wiring.KernelFields

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53
/-- **`PostLeaves.companion` over a choice satisfying `KSpecNB`** (PROVED from
`Companion.companionLeaf_ofNB`, `exists_isCompanionForNB` and `KSpecNB.companion`), with `LstarTargetOdd`
by `lstarTarget_ofNBNC` from the odd instance, an explicit input. -/
theorem companionLeaf_canonDataKNBNC (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) {kSel : ℕ → ℤ → ℤ}
    (hK : KSpecNB kSel)
    (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hRN : Nonvanishing.FromRC8.RootNumberExistsM)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) {h : ℤ} (hG : IsGenusPartner ℓ h)
    (hodd : Nonempty (OddStagedInstanceNC ((canonDataK D₀ kSel ℓ h).withHstar h))) (δ : ℤ) :
    CompanionLeaf ((canonDataK D₀ kSel ℓ h).withChoices h δ) := by
  obtain ⟨I⟩ := hodd
  have hL : LstarTargetOdd ((canonDataK D₀ kSel ℓ h).withHstar h).toRCData :=
    lstarTarget_ofNBNC hℓ hRN (lstarNormalized_of_instanceNC I.toOddInstance.toGenusOddInstanceNC) hBCDT
  obtain ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0, -⟩ :=
    hK.companion ℓ h hℓ (exists_isCompanionForNB hHL hTS hBCDT hℓ hw hG.1.ne)
  exact Companion.companionLeaf_ofNB _ hL ⟨hk0, hksq, h1, h3, hk4, h2N, hcop, hL0⟩
    (fun p hp hpd => Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hk0.ne⟩))

end ZInQ.Manuscript.RC.Wiring.KernelFields
