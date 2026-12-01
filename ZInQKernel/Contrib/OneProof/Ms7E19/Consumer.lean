import ZInQKernel.Contrib.OneProof.Ms7E19.Adapter
import ZInQKernel.Contrib.OneProof.RC.CompanionUnit.Provider

/-!
# The use site from the two printed leaves

`CompanionUnit.exists_negative_reference` and `CompanionUnit.exists_selection_of_prints` take
`hBFH : Nonvanishing.BFHNonvanishing` and use it only at `A = E_ℓ`, `w = -1`. Both already take
`ModularNewform` and `HasseConvergence`; here `hBFH` is replaced by the two printed leaves
`BFHNonvanishingPos` and `LiTwistNewformSign`, through `bfhNonvanishing_of_printed`. PROVED.

`liTwistNewformSign_of_twistedFE` derives the curve form of Li's theorem from the tree's twisted
functional equation `TwistedFunctionalEquation` (Hecke's equation for `L(s, f, χ_D)`), with
`ModularNewform`, `HasseConvergence` and the proved twist dictionary: the twist `A^{(D)}` has a
newform (modularity) whose level is the level `D² N` of the twisted functional equation
(uniqueness of level and sign).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring CompanionUnit

/-- **The negative reference from the two printed leaves** (PROVED): the conclusion of
`CompanionUnit.exists_negative_reference`, with its `BFHNonvanishing` input replaced by
`BFHNonvanishingPos` and `LiTwistNewformSign`. -/
theorem exists_negative_reference_of_printed {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ModularNewform) (hH : HasseConvergence)
    (hPos : BFHNonvanishingPos) (hLi : LiTwistNewformSign)
    (C : CentralNormalization (Ecurve ℓ))
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    ∃ D₀ : ℕ, NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)) ∧ C.Lstar (-(D₀ : ℤ)) ≠ 0 :=
  exists_negative_reference hℓ hN hM hH (bfhNonvanishing_of_printed hPos hLi hM) C Sold T hSold hT
    hstar

/-- **The companion selection from the two printed leaves** (PROVED): the conclusion of
`CompanionUnit.exists_selection_of_prints`, with its `BFHNonvanishing` input replaced by
`BFHNonvanishingPos` and `LiTwistNewformSign`. -/
theorem exists_selection_of_printed {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : ModularNewform) (hH : HasseConvergence)
    (hPos : BFHNonvanishingPos) (hLi : LiTwistNewformSign)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalization (Ecurve ℓ)) (h9 : EvenLowerBound (Ecurve ℓ) C)
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    Nonempty (Selection C Sold T hstar) :=
  exists_selection_of_prints hℓ hw hM hH (bfhNonvanishing_of_printed hPos hLi hM) hWN hW hR C h9
    Sold T hSold hT hstar

/-- **The curve form of Li's theorem from the twisted functional equation** (PROVED):
`TwistedFunctionalEquation`, `ModularNewform` and `HasseConvergence` give `LiTwistNewformSign`. -/
theorem liTwistNewformSign_of_twistedFE (hTFE : TwistedFunctionalEquation) (hM : ModularNewform)
    (hH : HasseConvergence) : LiTwistNewformSign := by
  intro A hA _ N w hAw D hD hDN
  have hroot := twistedRootNumberCurve_of hTFE hM TwistDictionary.twistDictionary hH A hA N w hAw
    D hD hDN
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast IsFundamentalDiscriminant.ne_zero hD
  have hA' : (qtwist A D).IsElliptic := qtwist_isElliptic (hE := hA) hD0
  obtain ⟨M, _, g, hg⟩ := hM _ hA'
  obtain ⟨hlev, -⟩ := eq_level_and_sign_of_rootNumberAt hg hroot
  subst hlev
  exact ⟨⟨inferInstance, g, hg⟩, hroot⟩

/-- **The negative reference from BFH clause (ii) at sign `+1` and the twisted functional
equation** (PROVED). -/
theorem exists_negative_reference_of_pos_twistedFE {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ModularNewform) (hH : HasseConvergence)
    (hPos : BFHNonvanishingPos) (hTFE : TwistedFunctionalEquation)
    (C : CentralNormalization (Ecurve ℓ))
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    ∃ D₀ : ℕ, NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)) ∧ C.Lstar (-(D₀ : ℤ)) ≠ 0 :=
  exists_negative_reference_of_printed hℓ hN hM hH hPos (liTwistNewformSign_of_twistedFE hTFE hM hH)
    C Sold T hSold hT hstar

end ZInQ.Manuscript.RC.Ms7E19
