import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.FormulaTransport
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Interface
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric2.DetectorPair
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric5.ComplexPoints
import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Lift

/-! **The level reading over a field of characteristic 0 is a rational reading**
(rc-model-generic8, item 2 (d)).

Over an algebraically closed field `K` with the scalar tower `LocalIntegers ell → ℚ → K`:

* `levelPointOfRat x`: a `ℚ`-point `x` of the pinned rational algebra, composed with the generic-fibre
  map `ModelGeneric5.levelToRat`, as a `LocalIntegers ell`-point of the pinned level algebra.
  `levelPointOfRat_surjective`: every level point is of this form (through `AlgHom.liftEquiv` and
  the base change `Y0RationalBaseChange`).
* `Y0LevelPoints_levelPointOfRat`: `Y0LevelPoints (levelPointOfRat x) = rationalPoints x`
  (`detectorFibrePoints_eq_rationalPoints`).
* `levelPointOfRat_atkin`: `levelPointOfRat x ∘ atkinLevelAlg = levelPointOfRat (x ∘ atkinRatAlg)`
  (`levelToRat_atkinLevel`).
* `Y0LevelPoints_atkinLevel_formulaSeam` (**item 2 on the level reading**): for `#K = 𝔠` and
  characteristic 0 (any `LocalIntegers ell`-algebra structure: it factors through `ℚ` by
  generic7's `localIntegers_ringHom_ext`), a pair `(E, C)` representing `Y0LevelPoints y` and the R0 seam `g` at a generator
  `c` of `C_Q`, `Y0LevelPoints (y ∘ atkinLevelAlg)` is the class of
  `(E.cyclicQuotientCurve C_Q Q, g(E[Q] ⊔ C))`; generic7's `rationalPoints_atkinRat_formulaSeam`.

Provenance: on the spot (c). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels
  WeierstrassCurve.ModelTorsion
open scoped TauCeti.ExactDivisor TensorProduct

section General

variable {ell N : ℕ} [Fact ell.Prime] [NeZero N] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
  {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [Algebra ℚ K]
  [Algebra (LocalIntegers ell) K] [IsScalarTower (LocalIntegers ell) ℚ K]

/-- A rational point composed with the generic-fibre map, as a level point. -/
def levelPointOfRat (x : ModelGeneric.Y0RationalAlgebra h₂ →ₐ[ℚ] K) :
    Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] K where
  toRingHom := x.toRingHom.comp (ModelGeneric5.levelToRat h₅ htame h₂)
  commutes' r := by
    change x (ModelGeneric5.levelToRat h₅ htame h₂ (algebraMap _ _ r)) = _
    rw [ModelGeneric5.levelToRat_algebraMap, x.commutes,
      ← IsScalarTower.algebraMap_apply]

theorem levelPointOfRat_apply (x : ModelGeneric.Y0RationalAlgebra h₂ →ₐ[ℚ] K)
    (a : Pinned.Y0LevelAlgebra h₅ htame h₂) :
    levelPointOfRat h₅ htame h₂ x a = x (ModelGeneric5.levelToRat h₅ htame h₂ a) := rfl

theorem levelPointOfRat_surjective :
    Function.Surjective (levelPointOfRat (K := K) h₅ htame h₂) := by
  intro y
  let e := ModelGeneric.Y0RationalBaseChange h₅ htame h₂
  refine ⟨(AlgHom.liftEquiv (LocalIntegers ell) ℚ (Pinned.Y0LevelAlgebra h₅ htame h₂) K y).comp
    e.symm.toAlgHom, ?_⟩
  ext a
  change (AlgHom.liftEquiv (LocalIntegers ell) ℚ (Pinned.Y0LevelAlgebra h₅ htame h₂) K y)
    (e.symm (e ((1 : ℚ) ⊗ₜ a))) = y a
  rw [AlgEquiv.symm_apply_apply]
  simp [AlgHom.liftEquiv]

theorem Y0LevelPoints_levelPointOfRat (x : ModelGeneric.Y0RationalAlgebra h₂ →ₐ[ℚ] K) :
    Pinned.Y0LevelPoints h₅ htame h₂ (levelPointOfRat h₅ htame h₂ x) =
      ModelGeneric2.rationalPoints h₂ x := by
  rw [← ModelGeneric2.detectorFibrePoints_eq_rationalPoints h₅ htame h₂ x]
  change _ = Pinned.Y0LevelPoints h₅ htame h₂ ((AlgHom.liftEquiv (LocalIntegers ell) ℚ
    (Pinned.Y0LevelAlgebra h₅ htame h₂) K).symm _)
  congr 1

theorem levelPointOfRat_atkin {Q : ℕ} (hQ : Q ∥ N)
    (x : ModelGeneric.Y0RationalAlgebra h₂ →ₐ[ℚ] K) :
    (levelPointOfRat h₅ htame h₂ x).comp (ModelGeneric7.atkinLevelAlg h₅ htame h₂ hQ) =
      levelPointOfRat h₅ htame h₂ (x.comp (ModelGeneric5.atkinRatAlg h₂ hQ)) := by
  ext a
  change x (ModelGeneric5.levelToRat h₅ htame h₂ (ModelGeneric5.atkinLevel h₅ htame h₂ hQ a)) =
    x (ModelGeneric5.atkinRat h₂ hQ (ModelGeneric5.levelToRat h₅ htame h₂ a))
  rw [ModelGeneric5.levelToRat_atkinLevel]

end General

section CharZero

variable {ell N : ℕ} [Fact ell.Prime] [NeZero N] (h₅ : 5 ≤ ell)
  (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
  {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
  [Algebra (LocalIntegers ell) K]

open ModelGeneric6 in
/-- **Item 2 on the level reading** (characteristic 0, `#K = 𝔠`, R0 seams). -/
theorem Y0LevelPoints_atkinLevel_formulaSeam
    (hcard : Cardinal.mk K = Cardinal.continuum)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ N)
    (y : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] K)
    (E : WeierstrassCurve K) [hE : E.IsElliptic] (C : CyclicSubgroups E.toAffine.Point N)
    (hEC : (Quot.mk _ ⟨E, hE, C⟩ : PairClasses K N) = Pinned.Y0LevelPoints h₅ htame h₂ y)
    (c : E.toAffine.Point) (hcC : smulSubgroup (N / Q) C.1 = AddSubgroup.zmultiples c)
    (hc : addOrderOf c = Q)
    [hE' : (E.cyclicQuotientCurve (smulSubgroup (N / Q) C.1) Q).IsElliptic]
    (g : E.toAffine.Point →+ (E.cyclicQuotientCurve (smulSubgroup (N / Q) C.1) Q).toAffine.Point)
    (hg : g.ker = smulSubgroup (N / Q) C.1)
    (hgF : ModelGeneric7.FormulaSeam E (smulSubgroup (N / Q) C.1) c Q g) :
    Pinned.Y0LevelPoints h₅ htame h₂ (y.comp (ModelGeneric7.atkinLevelAlg h₅ htame h₂ hQ)) =
      Quot.mk _ ⟨_, hE', atkinImage E hq he hQe (Nat.mul_div_cancel' hQ.dvd).symm hQ.coprime
        (Nat.cast_ne_zero.mpr (NeZero.ne N)) two_ne_zero C g hg⟩ := by
  haveI : IsScalarTower (LocalIntegers ell) ℚ K := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (ModelGeneric7.localIntegers_ringHom_ext ell (algebraMap (LocalIntegers ell) K)
      ((algebraMap ℚ K).comp (algebraMap (LocalIntegers ell) ℚ))) r
  obtain ⟨x, rfl⟩ := levelPointOfRat_surjective h₅ htame h₂ y
  rw [levelPointOfRat_atkin, Y0LevelPoints_levelPointOfRat]
  rw [Y0LevelPoints_levelPointOfRat] at hEC
  exact ModelGeneric7.rationalPoints_atkinRat_formulaSeam hcard h₂ hq he hQe hQ x E C hEC c hcC hc
    g hg hgF

end CharZero

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.levelPointOfRat
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.levelPointOfRat_surjective
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.Y0LevelPoints_levelPointOfRat
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.levelPointOfRat_atkin
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.Y0LevelPoints_atkinLevel_formulaSeam
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.levelPointOfRat_apply
