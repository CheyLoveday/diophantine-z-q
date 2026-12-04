import ZInQKernel.Contrib.OneProof.RC.Rings.LambdaTwo
import ZInQKernel.Contrib.OneProof.MsProp96.StartSplit
import ZInQKernel.Contrib.OneProof.RC.Wiring.KmIdentMatrixDisk

/-!
# The integral ring `𝒪` at `(2)` and the shared start coordinate `uprimAt`

Manuscript (`diophantine_zq.tex`): `𝒪 = \widehat{Λ_{(2)}}` (tex 2747–2748, 3728); every
determinant coordinate uses the retained integral determinant basis, and the coordinate is that
of `[z] ⊗ [λ]` (tex 2758–2759, 3886–3888); the paired functional has separate integral
representatives at the localizations, with the same generic value (tex 3715–3718, 3750–3756).

* **`twoPlace`**, **`KHat`** (`Frac 𝒪`, the completion of `Frac Λ` at `(2)`), **`OHat`** (`𝒪`),
  and **`OAt2`**, the faithful integral ring at `(2)` of the coefficient ring `KHat` (`𝒪` itself,
  not the image of `Λ`); the scoped `Λ`-algebra structure of `KHat` through `Frac Λ`.
* **`algebraMap_mem_OAt2_iff`** (PROVED): `𝒪 ∩ Frac Λ = Λ_{(2)}`;
  **`algebraMap_lambda_mem_OAt2`** (PROVED): `Λ ⊂ 𝒪`.
* **`uprimAt`** (definition): the Knudsen–Mumford coordinate of `[z] ⊗ [λ_R]` over a field `FR`,
  for a cycle `z` of an integral model `X` over `Λ` and a closed functional `λ_R` over an
  intermediate ring `R` (a localization `Λ_𝔭`, or `𝒪`): the model and its basis stay integral;
  only the representative of `λ` lives over `R`.
* **`uprimAt_coboundary`** (PROVED): the coordinate depends on `λ_R` only modulo coboundaries.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.LimFun

open Matrix IsDedekindDomain
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo v2 v2_nonneg_iff_mem_range le_v2_iff_two_pow_dvd)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx kmCoord)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam)

/-! ### The integral ring at `(2)` -/

/-- The height-one prime `(2)` of the discrete valuation ring `Λ_{(2)}` (tex 2747–2748). -/
def twoPlace : HeightOneSpectrum LambdaTwo :=
  ⟨IsLocalRing.maximalIdeal LambdaTwo, inferInstance,
    IsDiscreteValuationRing.not_a_field LambdaTwo⟩

/-- `(2)` is the only height-one prime of `Λ_{(2)}`. Kind: PROVED. -/
theorem eq_twoPlace (v : HeightOneSpectrum LambdaTwo) : v = twoPlace :=
  HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal v.isMaximal)

/-- `Frac 𝒪`: the completion of `Frac Λ` at `(2)` (tex 2747–2748, 3728). -/
abbrev KHat : Type := twoPlace.adicCompletion (FractionRing Lambda)

/-- `𝒪 = \widehat{Λ_{(2)}}` (tex 2747–2748, 3728). -/
abbrev OHat : ValuationSubring KHat := twoPlace.adicCompletionIntegers (FractionRing Lambda)

/-- **The faithful integral ring at `(2)`** of the coefficient ring `KHat`: `𝒪` itself (the
instantiation of `O` for the start functional, tex 3864–3866, 3872; not the image of `Λ`). -/
abbrev OAt2 : Subring KHat := OHat.toSubring

/-- The `Λ`-algebra structure of `KHat` through `Frac Λ` (scoped). -/
scoped instance instAlgebraLambdaKHat : Algebra Lambda KHat :=
  ((algebraMap (FractionRing Lambda) KHat).comp
    (algebraMap Lambda (FractionRing Lambda))).toAlgebra

/-- The tower `Λ → Frac Λ → KHat` (scoped). -/
scoped instance instIsScalarTowerKHat : IsScalarTower Lambda (FractionRing Lambda) KHat :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- **`𝒪 ∩ Frac Λ = Λ_{(2)}`** (tex 2747–2748): an element of `Frac Λ` lies in `𝒪` iff its
`(2)`-adic valuation is nonnegative. Kind: PROVED. -/
theorem algebraMap_mem_OAt2_iff (x : FractionRing Lambda) :
    algebraMap (FractionRing Lambda) KHat x ∈ OAt2 ↔ 0 ≤ v2 x := by
  rw [v2_nonneg_iff_mem_range, ValuationSubring.mem_toSubring,
    HeightOneSpectrum.mem_adicCompletionIntegers]
  have hv : Valued.v (algebraMap (FractionRing Lambda) KHat x) =
      twoPlace.valuation (FractionRing Lambda) x :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' twoPlace x
  rw [hv]
  constructor
  · intro h
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one _ x fun v => by
      rw [eq_twoPlace v]
      exact h
  · rintro ⟨r, rfl⟩
    exact HeightOneSpectrum.valuation_le_one twoPlace r

/-- **`Λ ⊂ 𝒪`**. Kind: PROVED. -/
theorem algebraMap_lambda_mem_OAt2 (x : Lambda) : algebraMap Lambda KHat x ∈ OAt2 := by
  have h : algebraMap Lambda KHat x =
      algebraMap (FractionRing Lambda) KHat (algebraMap Lambda (FractionRing Lambda) x) := rfl
  rw [h, algebraMap_mem_OAt2_iff]
  simpa using (le_v2_iff_two_pow_dvd 0 x).mpr (by simp)

/-! ### The shared coordinate -/

section Coordinate

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- `kmCoord` depends on the functional only through its value. Kind: PROVED. -/
theorem kmCoord_congr_lam {K : Type} [CommRing K] (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K)
    {lam lam' : ι2 → K} (h : lam = lam') (hz : C.d1 *ᵥ z = 0) (hlam : lam ᵥ* C.d1 = 0)
    (hlam' : lam' ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit) :
    kmCoord C z lam hz hlam σ = kmCoord C z lam' hz hlam' σ := by
  subst h
  rfl

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3] in
/-- A closed functional over `R` stays closed over `FR` on the integral model. Kind: PROVED. -/
theorem uprimAt_hlam (X : FourCx Lambda ι0 ι1 ι2 ι3) (R FR : Type) [CommRing R] [CommRing FR]
    [Algebra Lambda R] [Algebra R FR] [Algebra Lambda FR] [IsScalarTower Lambda R FR]
    {lamR : ι2 → R} (hlamR : lamR ᵥ* (fcMap X (algebraMap Lambda R)).d1 = 0) :
    (algebraMap R FR ∘ lamR) ᵥ* (fcMap X (algebraMap Lambda FR)).d1 = 0 := by
  have h := fcMap_hlam (fcMap X (algebraMap Lambda R)) (algebraMap R FR) hlamR
  have e : (fcMap (fcMap X (algebraMap Lambda R)) (algebraMap R FR)).d1 =
      (fcMap X (algebraMap Lambda FR)).d1 := by
    ext i j
    simp [fcMap, IsScalarTower.algebraMap_apply Lambda R FR]
  rwa [e] at h

/-- **The shared start coordinate** (tex 2758–2759, 3886–3888): the Knudsen–Mumford coordinate of
`[z] ⊗ [λ_R]` over the field `FR`, for a cycle `z` of the integral model `X` over `Λ` and a closed
functional `λ_R` over the intermediate ring `R` (`Λ_𝔭`, or `𝒪`); the model and its basis are
the integral ones, only the representative of `λ` lives over `R`. -/
def uprimAt (X : FourCx Lambda ι0 ι1 ι2 ι3) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
    (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0) (R FR : Type) [CommRing R] [Field FR]
    [Algebra Lambda R] [Algebra R FR] [Algebra Lambda FR] [IsScalarTower Lambda R FR]
    (lamR : ι2 → R) (hlamR : lamR ᵥ* (fcMap X (algebraMap Lambda R)).d1 = 0) : FR :=
  kmCoord (fcMap X (algebraMap Lambda FR)) (algebraMap Lambda FR ∘ z) (algebraMap R FR ∘ lamR)
    (fcMap_hz X _ hz) (uprimAt_hlam X R FR hlamR) σ

/-- **The coordinate depends on `λ_R` only modulo coboundaries** (tex 3750–3752: the functional is
determined in the derived category). Kind: PROVED. -/
theorem uprimAt_coboundary (X : FourCx Lambda ι0 ι1 ι2 ι3)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit) (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0)
    (R FR : Type) [CommRing R] [Field FR] [Algebra Lambda R] [Algebra R FR] [Algebra Lambda FR]
    [IsScalarTower Lambda R FR] (lamR : ι2 → R)
    (hlamR : lamR ᵥ* (fcMap X (algebraMap Lambda R)).d1 = 0) (μ : ι3 → R)
    (hlamR' : (lamR + μ ᵥ* (fcMap X (algebraMap Lambda R)).d2) ᵥ*
      (fcMap X (algebraMap Lambda R)).d1 = 0) :
    uprimAt X σ z hz R FR (lamR + μ ᵥ* (fcMap X (algebraMap Lambda R)).d2) hlamR' =
      uprimAt X σ z hz R FR lamR hlamR := by
  have e : algebraMap R FR ∘ (lamR + μ ᵥ* (fcMap X (algebraMap Lambda R)).d2) =
      algebraMap R FR ∘ lamR + (algebraMap R FR ∘ μ) ᵥ* (fcMap X (algebraMap Lambda FR)).d2 := by
    ext b
    simp only [Function.comp_apply, Pi.add_apply, map_add, vecMul, dotProduct, map_sum, map_mul]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [fcMap, IsScalarTower.algebraMap_apply Lambda R FR]
  unfold uprimAt
  rw [kmCoord_congr_lam _ _ e (fcMap_hz X _ hz) (uprimAt_hlam X R FR hlamR')
    (by rw [← e]; exact uprimAt_hlam X R FR hlamR')]
  exact ZInQ.Manuscript.RC.Wiring.KmIdent.kmCoord_add_boundary_functional _ _ _ _
    (uprimAt_hlam X R FR hlamR) _ σ

end Coordinate

end ZInQ.Contrib.OneProof.Ms7Mx.LimFun
