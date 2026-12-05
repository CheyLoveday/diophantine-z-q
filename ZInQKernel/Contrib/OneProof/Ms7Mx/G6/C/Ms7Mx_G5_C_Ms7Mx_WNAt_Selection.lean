import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Selection
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_KSplitOldUnit_Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_WNAt_Binder
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Canonical
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_WNAt_Selection` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppE ZInQ.Manuscript.RC.KSplitOldUnit
  ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CompanionUnit
/-- **The old source from a negative reference** (PROVED; the proof of
`CompanionUnit.oldSource_of_negative_reference`, Waldspurger's input from clause (a)). -/
theorem oldSource_of_negative_referenceAtNBNC {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence) (hWN : WaldspurgerNonvanishingAt)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalizationNC (Ecurve ℓ)) (h9 : EvenLowerBoundNC (Ecurve ℓ) C)
    {Sold T : Finset ℕ} {hstar : ℤ} {D₀ : ℕ}
    (hF : NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)))
    (hL : C.Lstar (-(D₀ : ℤ)) ≠ 0) :
    Nonempty (OldSourceNC C (levelPrimes ℓ) (exclusions Sold T hstar) D₀) := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ.1
  have hB := bcdtThmA_of_modularNewformNB hM
  have hd : 0 < D₀ := by have := hF.1; omega
  have hsf : Squarefree D₀ := by simpa only [← Int.squarefree_natAbs, Int.natAbs_neg,
    Int.natAbs_natCast] using hF.2.1
  have hnd : ∀ p ∈ levelPrimes ℓ, ¬ p ∣ D₀ := fun p hp hdvd =>
    (hF.2.2.1 p hp).1 (by simpa using (Int.natCast_dvd.mpr hdvd :
      (p : ℤ) ∣ (D₀ : ℤ)))
  obtain ⟨P, -, -⟩ := evenPhaseData_of_printsAtNBNC hW hR HalfIntegral.halfIntegralTwist hH
    (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) C
    (Or.inr rfl) (levelPrimes ℓ) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (two_mem_levelPrimes hN.1) (hcond_primeFactorsNB hM inferInstance (hB.adm hℓ) hN) hd hsf hnd
    (by simpa only [neg_one_mul] using hL) (hWN.selection ℓ hℓ.1 Sold T hstar D₀ hF)
  obtain ⟨O, -⟩ := oldSource_of_phaseNBNC P hL (fun p hp hdvd =>
    hF.2.2.2 p hp (by simpa using (Int.natCast_dvd.mpr hdvd : (p : ℤ) ∣ (D₀ : ℤ))))
    hW inferInstance (GlueSweep.Even.twistContinuation_of_bcdtNB hH (Ecurve ℓ)
      (hB.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) h9
  exact ⟨O⟩

/-- **The companion selection from the prints** (PROVED; the proof of
`CompanionUnit.exists_selection_of_prints`, Waldspurger's input from clause (a)). -/
theorem exists_selection_of_printsAtNBNC {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalizationNC (Ecurve ℓ)) (h9 : EvenLowerBoundNC (Ecurve ℓ) C)
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    Nonempty (SelectionNC C Sold T hstar) := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ.1
  have hN := rootNumberAt_newformLevelNB hw hM (hM.2.adm hℓ)
  obtain ⟨D₀, hF, hL⟩ := exists_negative_referenceNBNC hℓ hN hM hH hBFH C Sold T hSold hT hstar
  obtain ⟨O⟩ := oldSource_of_negative_referenceAtNBNC hℓ hN hM hH hWN hW hR C h9 hF hL
  obtain ⟨A, -⟩ := exists_selection_of_sourceNC hN.1 hSold hT hF O
  exact ⟨A⟩

open ZInQ.Manuscript.RC.Wiring.KernelFields in
/-- **The selection branch is taken** (PROVED; the proof of
`Ms6Final.exists_selection_kSelectionG`, Waldspurger's input from clause (a)). -/
theorem exists_selection_kSelectionGAtNBNC {C₀ : Ms6Final.CNGNC} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ}
    {h : ℤ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : PrintsAnalytic.HasseConvergence)
    (hBFH : Nonvanishing.BFHNonvanishing) (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (h9 : EvenLowerBoundNC (Ecurve ℓ) (C₀ ℓ hℓ.1)) (hT : ∀ p ∈ T ℓ h, p.Prime) :
    ∃ hA : Nonempty (SelectionNC (C₀ ℓ hℓ.1) (oldSupport ℓ) (T ℓ h) h),
      Ms6Final.kSelectionGNC C₀ T ℓ h = (Classical.choice hA).k ∧
        CompanionOldUnitNC (Classical.choice hA).old (Ms6Final.kSelectionGNC C₀ T ℓ h) := by
  have hA := exists_selection_of_printsAtNBNC hℓ hw hM hH hBFH hWN hW hR (C₀ ℓ hℓ.1) h9
    (oldSupport ℓ) (T ℓ h) oldSupport_prime hT h
  exact ⟨hA, Ms6Final.kSelectionG_of_nonemptyNC hℓ.1 hA, Ms6Final.companionOldUnit_kSelectionGNC hℓ.1 hA⟩

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
