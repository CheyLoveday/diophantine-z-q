import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AppE_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitOldUnit_Comparison

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.CompanionUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring
/-- A single choice retaining the reference, the original source and the
same-index reading. The support is prescribed by `finalSupport` after `k`
is fixed. -/
structure SelectionNC {ℓ : ℕ} (C : CentralNormalizationNC (Ecurve ℓ))
    (Sold T : Finset ℕ) (hstar : ℤ) where
  D₀ : ℕ
  reference : NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ))
  old : OldSourceNC C (levelPrimes ℓ) (exclusions Sold T hstar) D₀
  k : ℤ
  filter : NegativeFilter ℓ Sold T hstar k
  level_pos : 0 < CST.newformLevel (Ecurve ℓ)
  modEight : k % 8 = 1
  oldUnit : CompanionOldUnitNC old k
  central : C.Lstar k ≠ 0

/-- With the old source prepared in the correct class, choose `k` by the
attained minimum. Its nonzero central value is a consequence of (E.11). -/
theorem exists_selection_of_sourceNC {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)}
    {Sold T : Finset ℕ} {hstar : ℤ} {D₀ : ℕ}
    (hN : 0 < CST.newformLevel (Ecurve ℓ))
    (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (href : NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)))
    (O : OldSourceNC C (levelPrimes ℓ) (exclusions Sold T hstar) D₀) :
    ∃ A : SelectionNC C Sold T hstar, ∃ e : A.D₀ = D₀, (e ▸ A.old) = O := by
  obtain ⟨k, hk, hu⟩ := exists_companionOldUnitNC O
  have hf := (negativeFilter_iff_oldRetained hk href.2.2.1).mpr ((companionOldUnit_iffNC O k).mp hu).1
  have h8 := (hf.2.2.1 2 (two_mem_levelPrimes hN)).2.1 rfl
  have hS : ∀ p ∈ finalSupport ℓ Sold T hstar k, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact Nat.prime_of_mem_primeFactors hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact (Finset.mem_union.mp hp).elim (hSold p) (hT p)
        · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hL := (old_transport_inputsNC O hk hu hS
    (fun _ hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp))
    (fun _ hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp))
    (fun _ hp => Finset.mem_union_right _ hp)).1
  exact ⟨⟨D₀, href, O, k, hf, hN, h8, hu, hL⟩, rfl, rfl⟩

end ZInQ.Manuscript.RC.CompanionUnit
