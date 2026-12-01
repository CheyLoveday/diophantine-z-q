import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Basic

/-!
# Transport of points of a Weierstrass curve along field embeddings

Generic facts used to read the Heegner points of the anchored datum (points of `E(ℚ̄)` with
coordinates in the ring class fields `H_n ⊆ ℚ̄`) as points of `E(H_n)`, and to compare the action of
`G_ℚ` on them with the action of `Gal(H_n/K)` (manuscript `diophantine_zq.tex`, tex 2914–2936).

* `exists_map_eq_map`: a point over `L` whose image in `E(M)` has coordinates in the image of an
  injective map `g : L' → M` comes from `E(L')`.
* `galAct`: the action of `Gal(H/K)` on `E(H)` as a monoid map to `Module.End ℤ (E(H))`.
* `map_map_eq_of_comp`: compatible field maps give compatible point maps.

Every declaration is PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open WeierstrassCurve WeierstrassCurve.Affine

variable (E : WeierstrassCurve ℚ)

section Lift

variable {L L' M : Type} [Field L] [Field L'] [Field M] [Algebra ℚ L] [Algebra ℚ L']
  [Algebra ℚ M] [DecidableEq L] [DecidableEq L'] [DecidableEq M]

/-- **Points with coordinates in the image of an embedding come from it** (PROVED). If every
element of the image of `f : L → M` lies in the image of the injective `g : L' → M`, every point of
`E(L)` pushed to `E(M)` is the image of a point of `E(L')`. -/
theorem exists_map_eq_map (f : L →ₐ[ℚ] M) (g : L' →ₐ[ℚ] M) (hg : Function.Injective g)
    (h : ∀ x : L, ∃ x' : L', g x' = f x) (Q : (E.baseChange L).toAffine.Point) :
    ∃ Q' : (E.baseChange L').toAffine.Point,
      Point.map (W' := E.toAffine) g Q' = Point.map (W' := E.toAffine) f Q := by
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨x', hx'⟩ := h x
    obtain ⟨y', hy'⟩ := h y
    have hf : Function.Injective f := f.toRingHom.injective
    have hM : (E.toAffine.baseChange M).Nonsingular (f x) (f y) :=
      (E.toAffine.baseChange_nonsingular (f := f) hf x y).mpr hxy
    have hns : (E.toAffine.baseChange L').Nonsingular x' y' := by
      rw [← hx', ← hy'] at hM
      exact (E.toAffine.baseChange_nonsingular (f := g) hg x' y').mp hM
    refine ⟨Point.some x' y' hns, ?_⟩
    rw [Point.map_some, Point.map_some, Point.some.injEq]
    exact ⟨hx', hy'⟩

end Lift

section Act

variable {K H : Type} [Field K] [Field H] [Algebra K H] [Algebra ℚ K] [Algebra ℚ H]
  [IsScalarTower ℚ K H] [DecidableEq H]

/-- **The Galois action on `E(H)`** (definition): `σ ↦ (Q ↦ σ Q)`, as a monoid map from
`Gal(H/K)` to the `ℤ`-linear endomorphisms. -/
def galAct : (H ≃ₐ[K] H) →* Module.End ℤ (E.baseChange H).toAffine.Point where
  toFun σ := (Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ)).toIntLinearMap
  map_one' := by
    ext Q
    change Point.map (W' := E.toAffine) ((1 : H ≃ₐ[K] H).toAlgHom.restrictScalars ℚ) Q = Q
    rcases Q with _ | ⟨x, y, h⟩
    · rfl
    · rw [Point.map_some]
      rfl
  map_mul' σ τ := by
    ext Q
    change Point.map (W' := E.toAffine) ((σ * τ).toAlgHom.restrictScalars ℚ) Q =
      Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ)
        (Point.map (W' := E.toAffine) (τ.toAlgHom.restrictScalars ℚ) Q)
    rw [Point.map_map]
    rfl

theorem galAct_apply (σ : H ≃ₐ[K] H) (Q : (E.baseChange H).toAffine.Point) :
    galAct E σ Q = Point.map (W' := E.toAffine) (σ.toAlgHom.restrictScalars ℚ) Q := rfl

end Act

section Comp

variable {A B C : Type} [Field A] [Field B] [Field C] [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- **Compatible field maps give compatible point maps** (PROVED): if `g ∘ f = g' ∘ f'` then
`g (f Q) = g' (f' Q)`. -/
theorem map_map_eq_of_comp {B' : Type} [Field B'] [Algebra ℚ B'] (f : A →ₐ[ℚ] B) (g : B →ₐ[ℚ] C)
    [DecidableEq B'] (f' : A →ₐ[ℚ] B') (g' : B' →ₐ[ℚ] C) (h : ∀ a, g (f a) = g' (f' a))
    (Q : (E.baseChange A).toAffine.Point) :
    Point.map (W' := E.toAffine) g (Point.map (W' := E.toAffine) f Q) =
      Point.map (W' := E.toAffine) g' (Point.map (W' := E.toAffine) f' Q) := by
  have hc : g.comp f = g'.comp f' := AlgHom.ext h
  rw [Point.map_map, Point.map_map, hc]

end Comp

end ZInQ.Contrib.OneProof.MsHeegnerStages
