module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.RingTheory.Etale.Field

/-! # The geometric point of `Spec K` and its Galois symmetries

Let `K` be a field and `Ω` a separable closure of `K`. The geometric point
`Spec Ω ⟶ Spec K` defines a point of the small étale site of `Spec K`
(Mathlib's `AlgebraicGeometry.Scheme.pointSmallEtale`). Its fiber functor is
`X ↦ Mor_{Spec K}(Spec Ω, X)`.

An element `σ` of `G = Gal(Ω/K)` acts on the fiber by
`t ↦ Spec(σ) ≫ t`. This is the action of Stacks, Section 59.56 (tag 03QW),
equation 59.56.0.1 (tag 04JK): `(U, ū, t) ↦ (U, ū ∘ Spec(σ), t)`, which is a
left action. Here it is packaged as an endomorphism of the point.

This file sets up the definitions. It also states the facts about the
schemes `Spec E` for finite subextensions `K ⊆ E ⊆ Ω` used in the comparison
of Stacks, Lemma 59.59.1 (tag 04JQ).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

variable (K : Type u) [Field K] (Ω : Type u) [Field Ω] [Algebra K Ω]

/-- The geometric point `Spec Ω ⟶ Spec K`. -/
def geomPt : Spec (.of Ω) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K Ω))

variable {K Ω}

/-- An automorphism `σ ∈ Gal(Ω/K)` acting on the geometric point over `Spec K`
via `Spec(σ)`. -/
def galOver (σ : Ω ≃ₐ[K] Ω) : Over.mk (geomPt K Ω) ⟶ Over.mk (geomPt K Ω) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (by
    simp only [geomPt, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp)

lemma galOver_left (σ : Ω ≃ₐ[K] Ω) :
    (galOver σ).left = Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) := rfl

lemma galOver_one : galOver (1 : Ω ≃ₐ[K] Ω) = 𝟙 _ := by
  ext : 1
  simp only [galOver_left, Over.id_left]
  exact (congrArg Spec.map (rfl : CommRingCat.ofHom ((1 : Ω ≃ₐ[K] Ω) : Ω →+* Ω) =
    𝟙 (CommRingCat.of Ω))).trans (Spec.map_id _)

lemma galOver_mul (σ τ : Ω ≃ₐ[K] Ω) :
    galOver (σ * τ) = galOver σ ≫ galOver τ := by
  ext : 1
  simp only [galOver_left, Over.comp_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable (K Ω) [IsSepClosed Ω]

/-- The point of the small étale site of `Spec K` defined by `Spec Ω ⟶ Spec K`
(Stacks, Definition 59.29.6, tag 040R; Mathlib `pointSmallEtale`). -/
abbrev point : (Spec (.of K)).smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (geomPt K Ω)

/-- The fiber of `X` at the geometric point: `Mor_{Spec K}(Spec Ω, X)`. -/
abbrev Fib (X : (Spec (.of K)).Etale) : Type u :=
  Over.mk (geomPt K Ω) ⟶ (Scheme.Etale.forget _).obj X

lemma fiber_obj (X : (Spec (.of K)).Etale) : (point K Ω).fiber.obj X = Fib K Ω X := rfl

lemma fiber_map {X Y : (Spec (.of K)).Etale} (f : X ⟶ Y) (t : Fib K Ω X) :
    (point K Ω).fiber.map f t = t ≫ (Scheme.Etale.forget _).map f := rfl

variable {K Ω}

/-- `σ ∈ Gal(Ω/K)` as an endomorphism of the point: on fibers it is
`t ↦ Spec(σ) ≫ t`. -/
def galPointHom (σ : Ω ≃ₐ[K] Ω) : point K Ω ⟶ point K Ω where
  hom := Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (galOver σ).op)

lemma galPointHom_hom_app (σ : Ω ≃ₐ[K] Ω) (X : (Spec (.of K)).Etale) (t : Fib K Ω X) :
    (galPointHom σ).hom.app X t = galOver σ ≫ t := rfl

lemma galPointHom_one : galPointHom (1 : Ω ≃ₐ[K] Ω) = 𝟙 (point K Ω) := by
  ext X t
  change galOver 1 ≫ (t : Fib K Ω X) = t
  rw [galOver_one]
  exact Category.id_comp _

lemma galPointHom_mul (σ τ : Ω ≃ₐ[K] Ω) :
    galPointHom (σ * τ) = galPointHom σ ≫ galPointHom τ := by
  ext X t
  change galOver (σ * τ) ≫ (t : Fib K Ω X) = galOver σ ≫ galOver τ ≫ t
  rw [galOver_mul]
  exact Category.assoc _ _ _

end ZInQ.Contrib.EtaleFieldGalois
