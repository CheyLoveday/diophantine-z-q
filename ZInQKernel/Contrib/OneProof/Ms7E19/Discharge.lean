import ZInQKernel.Contrib.OneProof.Ms7E19.Consumer
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.TwistedFE

/-!
# The negative case of BFH clause (ii) from the sign `+1` case alone

The tree proves Hecke's twisted functional equation (`twistedFunctionalEquation_proved`, the
statement `TwistedFunctionalEquation`). With it, the curve form `LiTwistNewformSign` is a theorem
under `ModularNewform` and `HasseConvergence`, the inputs the use site already takes
(`liTwistNewformSign_proved`): the twist `A^{(D)}` has a newform by modularity, and its level is the
level `D² N` of the twisted functional equation. So at the use site `BFHNonvanishing` reduces to
the printed sign `+1` case `BFHNonvanishingPos` alone:

* `bfhNonvanishing_iff_pos`: under `ModularNewform` and `HasseConvergence`,
  `BFHNonvanishing ↔ BFHNonvanishingPos`;
* `exists_negative_reference_of_pos`, `exists_selection_of_pos`: the two consumers with
  `BFHNonvanishing` replaced by `BFHNonvanishingPos`.

At the newform level, the sign clause of `LiNewformTwist` (Li's Theorem 8) follows from its
newness clause (Theorem 7, `LiNewformTwistNew`) and the twisted functional equation
(`newformSign_twist`, `liNewformTwist_of_new`).

Everything here is PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even AppE KSplitOldUnit PrintsAnalytic Wiring CompanionUnit

/-- **The curve form of Li's theorem is a theorem of the tree** (PROVED) under `ModularNewform`
and `HasseConvergence`. -/
theorem liTwistNewformSign_proved (hM : ModularNewform) (hH : HasseConvergence) :
    LiTwistNewformSign :=
  liTwistNewformSign_of_twistedFE twistedFunctionalEquation_proved hM hH

/-- **`BFHNonvanishing` is its sign `+1` case** (PROVED) under `ModularNewform` and
`HasseConvergence`. -/
theorem bfhNonvanishing_iff_pos (hM : ModularNewform) (hH : HasseConvergence) :
    Nonvanishing.BFHNonvanishing ↔ BFHNonvanishingPos :=
  ⟨bfhNonvanishingPos_of_bfhNonvanishing,
    fun hPos => bfhNonvanishing_of_printed hPos (liTwistNewformSign_proved hM hH) hM⟩

/-- **The negative reference from BFH clause (ii) at sign `+1`** (PROVED). -/
theorem exists_negative_reference_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hN : RootNumberAt (Ecurve ℓ) (CST.newformLevel (Ecurve ℓ)) (-1))
    (hM : ModularNewform) (hH : HasseConvergence) (hPos : BFHNonvanishingPos)
    (C : CentralNormalization (Ecurve ℓ))
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    ∃ D₀ : ℕ, NegativeFilter ℓ Sold T hstar (-(D₀ : ℤ)) ∧ C.Lstar (-(D₀ : ℤ)) ≠ 0 :=
  exists_negative_reference_of_printed hℓ hN hM hH hPos (liTwistNewformSign_proved hM hH) C Sold T
    hSold hT hstar

/-- **The companion selection from BFH clause (ii) at sign `+1`** (PROVED). -/
theorem exists_selection_of_pos {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1))
    (hM : ModularNewform) (hH : HasseConvergence) (hPos : BFHNonvanishingPos)
    (hWN : WaldspurgerNonvanishing) (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel)
    (C : CentralNormalization (Ecurve ℓ)) (h9 : EvenLowerBound (Ecurve ℓ) C)
    (Sold T : Finset ℕ) (hSold : ∀ p ∈ Sold, p.Prime) (hT : ∀ p ∈ T, p.Prime) (hstar : ℤ) :
    Nonempty (Selection C Sold T hstar) :=
  exists_selection_of_printed hℓ hw hM hH hPos (liTwistNewformSign_proved hM hH) hWN hW hR C h9
    Sold T hSold hT hstar

/-! ### Li's Theorem 8 from Theorem 7 and the twisted functional equation -/

/-- **Li, Theorem 7 alone** (PRINT; Math. Ann. 212 (1975), pp. 301–303): the newness clause of
`LiNewformTwist`, without the sign. -/
def LiNewformTwistNew : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : HeckeRing.GL2.Newform N 2) (_ : f.χ = 1) (D : ℤ),
    IsFundamentalDiscriminant D → IsCoprime D (N : ℤ) →
      ∃ (_ : NeZero (D.natAbs ^ 2 * N)) (g : HeckeRing.GL2.Newform (D.natAbs ^ 2 * N) 2)
        (_ : g.χ = 1), ∀ n : ℕ, 0 < n → nfCoeff g n = twistCoeff (nfCoeff f) D n

/-- **The sign of the twisted newform** (PROVED): if a newform `g` of level `D² N` has the
coefficients `χ_D(n) a_n(f)`, then its sign is `w(f) χ_D(-N)`. `L(g, s)` is the entire
continuation of the twisted series (identity theorem on `Re s > 2`), so the twisted functional
equation and the functional equation of `g` have the same level, and the signs agree
(`level_sign_unique`, `L(g, s) ≢ 0`). -/
theorem newformSign_twist (hTFE : TwistedFunctionalEquation) {N : ℕ} [NeZero N]
    (f : HeckeRing.GL2.Newform N 2) (hχ : f.χ = 1) {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hDN : IsCoprime D (N : ℤ)) [NeZero (D.natAbs ^ 2 * N)]
    (g : HeckeRing.GL2.Newform (D.natAbs ^ 2 * N) 2) (hg : g.χ = 1)
    (hcoef : ∀ n : ℕ, 0 < n → nfCoeff g n = twistCoeff (nfCoeff f) D n) :
    newformSign g hg = newformSign f hχ * ((kroneckerNegOne D * kronecker D N : ℤ) : ℂ) := by
  obtain ⟨F, hF, hFE⟩ := hTFE N 2 f hχ two_pos D hD hDN
  have hL := isEntireContinuation_L two_pos g
  have hσ : (((2 : ℤ) : ℝ) / 2 + 1) = 2 := by norm_num
  have hEq : F = ModularForm.L two_pos g.toCuspForm := by
    have hU : {s : ℂ | 2 < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : F =ᶠ[nhds (3 : ℂ)] ModularForm.L two_pos g.toCuspForm := by
      refine Filter.mem_of_superset hU fun s hs => ?_
      have hs' : (((2 : ℤ) : ℝ) / 2 + 1) < s.re := by rw [hσ]; exact hs
      show F s = ModularForm.L two_pos g.toCuspForm s
      rw [hF.2 s hs', hL.2 s hs']
      exact LSeries_congr (fun {n} hn => (hcoef n (Nat.pos_of_ne_zero hn)).symm) s
    funext z
    have hFa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1
    have hGa := Complex.analyticOnNhd_univ_iff_differentiable.mpr hL.1
    exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa isPreconnected_univ (Set.mem_univ 3) hev
      (Set.mem_univ z)
  subst hEq
  have hFE2 : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      completedL (D.natAbs ^ 2 * N) (ModularForm.L two_pos g.toCuspForm) (2 - s) =
        (newformSign f hχ * ((kroneckerNegOne D * kronecker D N : ℤ) : ℂ)) *
          completedL (D.natAbs ^ 2 * N) (ModularForm.L two_pos g.toCuspForm) s := by
    intro s hs0 hs2
    have h := hFE s hs0 (by exact_mod_cast hs2)
    rw [show ((2 : ℤ) : ℂ) = 2 by norm_num] at h
    exact h
  exact (level_sign_unique (CuspForm.differentiable_L two_pos g.toCuspForm) (g.L_ne_zero two_pos)
    (NeZero.pos _) (NeZero.pos _) (newform_functional_equation_two g hg) hFE2).2

/-- **Li's Theorem 8 follows from Theorem 7** (PROVED) with the tree's twisted functional
equation: `LiNewformTwistNew → LiNewformTwist`. -/
theorem liNewformTwist_of_new (h7 : LiNewformTwistNew) : LiNewformTwist := by
  intro N _ f hχ D hD hDN
  obtain ⟨_, g, hg, hcoef⟩ := h7 N f hχ D hD hDN
  exact ⟨inferInstance, g, hg, hcoef,
    newformSign_twist twistedFunctionalEquation_proved f hχ hD hDN g hg hcoef⟩

end ZInQ.Manuscript.RC.Ms7E19
