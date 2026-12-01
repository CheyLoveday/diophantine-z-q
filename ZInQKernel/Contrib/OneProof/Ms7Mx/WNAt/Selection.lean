import ZInQKernel.Contrib.OneProof.Ms7Mx.WNAt.Binder
import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical

/-!
# Clause (a): the companion selection from Waldspurger's nonvanishing at the negative references

Manuscript `diophantine_zq.tex`, fixing the final companion (tex 2595–2603) and Appendix E
(tex 7792–8134).

The companion selection reads the print `WaldspurgerNonvanishing` only at `E_ℓ`, `σ = −1`,
`S₀ = levelPrimes ℓ` and the reference `D₀` of the negative filter
(`CompanionUnit.oldSource_of_negative_reference`). Here the chain to the guarded selection
branch, by the proofs of the originals, from clause (a) of `WaldspurgerNonvanishingAt`:

* **`oldSource_of_negative_referenceAt`**, **`exists_selection_of_printsAt`** (PROVED): as
  `CompanionUnit.oldSource_of_negative_reference`, `CompanionUnit.exists_selection_of_prints`;
* **`exists_selection_kSelectionGAt`** (PROVED): as `Ms6Final.exists_selection_kSelectionG`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.WaldNV

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppE ZInQ.Manuscript.RC.KSplitOldUnit
  ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CompanionUnit

/-- **The old source from a negative reference** (PROVED; the proof of
`CompanionUnit.oldSource_of_negative_reference`, Waldspurger's input from clause (a)). -/
theorem oldSource_of_negative_referenceAt {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ModularNewform) (hH : HasseConvergence) (hWN : WaldspurgerNonvanishingAt)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalization (Ecurve ℓ)) (h9 : EvenLowerBound (Ecurve ℓ) C)
    {Sold T : Finset ℕ} {hstar : ℤ} {D₀ : ℕ}
    (hF : NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)))
    (hL : C.Lstar (-(D₀ : ℤ)) ≠ 0) :
    Nonempty (OldSource C (levelPrimes ℓ) (exclusions Sold T hstar) D₀) := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ
  have hB := bcdtThmA_of_modularNewform hM
  have hd : 0 < D₀ := by have := hF.1; omega
  have hsf : Squarefree D₀ := by simpa only [← Int.squarefree_natAbs, Int.natAbs_neg,
    Int.natAbs_natCast] using hF.2.1
  have hnd : ∀ p ∈ levelPrimes ℓ, ¬ p ∣ D₀ := fun p hp hdvd =>
    (hF.2.2.1 p hp).1 (by simpa using (Int.natCast_dvd.mpr hdvd :
      (p : ℤ) ∣ (D₀ : ℤ)))
  obtain ⟨P, -, -⟩ := evenPhaseData_of_printsAt hW hR HalfIntegral.halfIntegralTwist hB hH C
    (Or.inr rfl) (levelPrimes ℓ) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (two_mem_levelPrimes hN.1) (hcond_primeFactors hM inferInstance hN) hd hsf hnd
    (by simpa only [neg_one_mul] using hL) (hWN.selection ℓ hℓ Sold T hstar D₀ hF)
  obtain ⟨O, -⟩ := oldSource_of_phase P hL (fun p hp hdvd =>
    hF.2.2.2 p hp (by simpa using (Int.natCast_dvd.mpr hdvd : (p : ℤ) ∣ (D₀ : ℤ))))
    hW inferInstance (GlueSweep.Even.twistContinuation_of_bcdt hB hH (Ecurve ℓ)) h9
  exact ⟨O⟩

/-- **The companion selection from the prints** (PROVED; the proof of
`CompanionUnit.exists_selection_of_prints`, Waldspurger's input from clause (a)). -/
theorem exists_selection_of_printsAt {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : ModularNewform) (hH : HasseConvergence) (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : WaldspurgerNonvanishingAt) (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalization (Ecurve ℓ)) (h9 : EvenLowerBound (Ecurve ℓ) C)
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    Nonempty (Selection C Sold T hstar) := by
  let : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hℓ
  have hN := rootNumberAt_newformLevel hw hM
  obtain ⟨D₀, hF, hL⟩ := exists_negative_reference hℓ hN hM hH hBFH C Sold T hSold hT hstar
  obtain ⟨O⟩ := oldSource_of_negative_referenceAt hℓ hN hM hH hWN hW hR C h9 hF hL
  obtain ⟨A, -⟩ := exists_selection_of_source hN.1 hSold hT hF O
  exact ⟨A⟩

open ZInQ.Manuscript.RC.Wiring.KernelFields in
/-- **The selection branch is taken** (PROVED; the proof of
`Ms6Final.exists_selection_kSelectionG`, Waldspurger's input from clause (a)). -/
theorem exists_selection_kSelectionGAt {C₀ : Ms6Final.CNG} {T : ℕ → ℤ → Finset ℕ} {ℓ : ℕ}
    {h : ℤ} (hℓ : 0 < ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : PrintsAnalytic.ModularNewform) (hH : PrintsAnalytic.HasseConvergence)
    (hBFH : Nonvanishing.BFHNonvanishing) (hWN : WaldspurgerNonvanishingAt)
    (hW : PrintsAnalytic.WaldspurgerCor2) (hR : AppE.RamseyAlgebraicModel)
    (h9 : EvenLowerBound (Ecurve ℓ) (C₀ ℓ hℓ)) (hT : ∀ p ∈ T ℓ h, p.Prime) :
    ∃ hA : Nonempty (Selection (C₀ ℓ hℓ) (oldSupport ℓ) (T ℓ h) h),
      Ms6Final.kSelectionG C₀ T ℓ h = (Classical.choice hA).k ∧
        CompanionOldUnit (Classical.choice hA).old (Ms6Final.kSelectionG C₀ T ℓ h) := by
  have hA := exists_selection_of_printsAt hℓ hw hM hH hBFH hWN hW hR (C₀ ℓ hℓ) h9
    (oldSupport ℓ) (T ℓ h) oldSupport_prime hT h
  exact ⟨hA, Ms6Final.kSelectionG_of_nonempty hℓ hA, Ms6Final.companionOldUnit_kSelectionG hℓ hA⟩

end ZInQ.Contrib.OneProof.Ms7Mx.WaldNV
