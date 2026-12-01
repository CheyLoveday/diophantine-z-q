import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois descent of points of a Weierstrass curve

For a finite Galois extension `H/K` of fields over `ℚ` and a Weierstrass curve `E` over `ℚ`:

* `exists_baseChange_eq_of_fixed`: a point of `E(H)` fixed by every `σ ∈ Gal(H/K)` comes from
  `E(K)`. Its coordinates lie in the fixed field of `Gal(H/K)`, which is `K`
  (`IsGalois.mem_range_algebraMap_iff_fixed`), and nonsingularity descends along the injective
  map `K → H` (`baseChange_nonsingular`).
* `trace_fixed`: the trace `Σ_{σ ∈ Gal(H/K)} σ y` of a point `y ∈ E(H)` is fixed by `Gal(H/K)`.
* `exists_baseChange_eq_trace`: the trace comes from `E(K)`.

Every declaration is PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.BaseZeroLeaf

open WeierstrassCurve WeierstrassCurve.Affine

variable (E : WeierstrassCurve ℚ) {K H : Type} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsGalois K H] [Algebra ℚ K] [Algebra ℚ H] [IsScalarTower ℚ K H]
  [DecidableEq K] [DecidableEq H]

/-- **A Galois-invariant point descends** (PROVED): a point of `E(H)` fixed by every
`σ ∈ Gal(H/K)` is the base change of a point of `E(K)`. -/
theorem exists_baseChange_eq_of_fixed (Q : (E.baseChange H).toAffine.Point)
    (hQ : ∀ σ : H ≃ₐ[K] H, Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ) Q = Q) :
    ∃ P : (E.baseChange K).toAffine.Point, Point.baseChange K H P = Q := by
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨0, rfl⟩
  · have hfix : ∀ σ : H ≃ₐ[K] H, σ x = x ∧ σ y = y := by
      intro σ
      have h := hQ σ
      rw [Point.map_some, Point.some.injEq] at h
      exact h
    obtain ⟨x0, hx0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr
      fun σ => (hfix σ).1
    obtain ⟨y0, hy0⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr
      fun σ => (hfix σ).2
    have hinj : Function.Injective (Algebra.ofId K H : K →ₐ[K] H) := (Algebra.ofId K H).injective
    have hns : (E.toAffine.baseChange K).Nonsingular x0 y0 := by
      have h := hxy
      rw [← hx0, ← hy0] at h
      exact (E.toAffine.baseChange_nonsingular (f := Algebra.ofId K H) hinj x0 y0).mp h
    refine ⟨Point.some x0 y0 hns, ?_⟩
    change Point.map (W' := E.toAffine) (Algebra.ofId K H) (Point.some x0 y0 hns) = _
    rw [Point.map_some, Point.some.injEq]
    exact ⟨hx0, hy0⟩

variable [Fintype (H ≃ₐ[K] H)]

omit [FiniteDimensional K H] [IsGalois K H] [DecidableEq K] in
/-- **The trace is Galois-invariant** (PROVED): `τ Σ_σ σ y = Σ_σ (τσ) y = Σ_σ σ y`. -/
theorem trace_fixed (y : (E.baseChange H).toAffine.Point) (τ : H ≃ₐ[K] H) :
    Point.map (W' := E.toAffine) (τ.toAlgHom.restrictScalars ℚ)
        (∑ σ : H ≃ₐ[K] H, Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ) y) =
      ∑ σ : H ≃ₐ[K] H, Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ) y := by
  rw [map_sum]
  simp_rw [Point.map_map]
  have hcomp : ∀ σ : H ≃ₐ[K] H,
      (τ.toAlgHom.restrictScalars ℚ).comp (σ.toAlgHom.restrictScalars ℚ) =
        ((τ * σ : H ≃ₐ[K] H).toAlgHom.restrictScalars ℚ) := fun σ => AlgHom.ext fun _ => rfl
  simp_rw [hcomp]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

/-- **The trace descends** (PROVED): for `y ∈ E(H)` there is `P ∈ E(K)` whose base change to `H`
is `Σ_{σ ∈ Gal(H/K)} σ y`. -/
theorem exists_baseChange_eq_trace (y : (E.baseChange H).toAffine.Point) :
    ∃ P : (E.baseChange K).toAffine.Point, Point.baseChange K H P =
      ∑ σ : H ≃ₐ[K] H, Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ) y :=
  exists_baseChange_eq_of_fixed E _ (trace_fixed E y)

end ZInQ.Manuscript.RC.BaseZeroLeaf
