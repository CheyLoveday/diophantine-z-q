import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_Selection
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RCKernelFields_FieldsK
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_CompanionUnit_Provider
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_Selection` (generated): its declarations over the central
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
open ZInQ.Manuscript.RC.Even EvenReading KSplitSeed KSplitOldUnit CompanionUnit
/-- **A selected `k` has the companion properties** (PROVED from `NegativeFilter`, `modEight`
and `central`, with `L_*(k) ≠ 0 ↔ L(E_ℓ^{(k)}, 1) ≠ 0` from BCDT and Hasse's bound). -/
theorem isCompanionFor_of_selectionNBNC (hB : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    (hH : PrintsAnalytic.HasseConvergence) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    {C : CentralNormalizationNC (Ecurve ℓ)} {T : Finset ℕ} {h : ℤ} (h0 : h ≠ 0)
    (A : SelectionNC C (oldSupport ℓ) T h) : IsCompanionFor ℓ h A.k := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ.1
  have h8 := A.modEight
  obtain ⟨hk0, hsf, hsq, hav⟩ := A.filter
  refine ⟨hk0, hsf, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro p hp hd
    exact hsq p (Nat.mem_primeFactors.mpr ⟨hp, hd, mul_ne_zero two_ne_zero A.level_pos.ne'⟩)
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd]
    refine Nat.coprime_of_dvd fun p hp hpk hph => ?_
    exact hav p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp, hph, Int.natAbs_ne_zero.mpr h0⟩)) (Int.natCast_dvd.mpr hpk)
  · exact (GlueSweep.Even.lstar_ne_zero_iff_of_bcdtNBNC hH C
      (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ))
      (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) hk0.ne
      (Int.odd_iff.mpr (by omega))).mp A.central
  · exact fun p hp => hav p (avoidSet_subset_exclusions ℓ T h hp)

end ZInQ.Manuscript.RC.Wiring.KernelFields
