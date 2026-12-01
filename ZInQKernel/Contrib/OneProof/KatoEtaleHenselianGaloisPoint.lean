module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianSection
public import ZInQKernel.Contrib.OneProof.EtaleFieldGalois
public import ZInQKernel.Contrib.OneProof.HochschildSerreDiscrete
public import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedGamma

/-! # The closed geometric point of a henselian local scheme and its Galois symmetries

Let `A` be a henselian local ring with residue field `κ`, and let `Ω` be a separable
closure of `κ`. The geometric point `x̄ : Spec Ω → Spec κ → Spec A` is a point of the
small étale site of `Spec A` (Mathlib's `pointSmallEtale`). Its fiber functor is
`X ↦ Mor_{Spec A}(Spec Ω, X)`.

An element `σ ∈ Gal(Ω/κ)` acts on the fiber by `t ↦ Spec(σ) ≫ t`, as in Stacks,
Section 59.56 (tag 03QW), equation 59.56.0.1. This is packaged as a `PointAction`, so the
stalk `F_x̄` of an abelian sheaf carries a `Gal(Ω/κ)`-action.

Every element of a fiber has an open stabilizer: an étale neighbourhood is of finite
type over `A`, so the image of an affine chart in `Ω` generates a finite subextension of
`Ω/κ`, whose fixing subgroup stabilizes the element. Hence the stalk is a discrete
module (Stacks, Definition 59.57.1, tag 0A2H), and the stalk with its Galois action is a
functor to discrete `Gal(Ω/κ)`-modules. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section GaloisPoint

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω]

/-- The geometric point `Spec Ω → Spec κ → Spec A` over the closed point. -/
def henselianGeomPoint : Spec (.of Ω) ⟶ Spec (.of A) :=
  geomPt (ResidueField A) Ω ≫ henselianClosedPoint A

variable {A Ω}

/-- An automorphism `σ ∈ Gal(Ω/κ)`, as an automorphism of the geometric point over
`Spec A`, via `Spec(σ)`. -/
def henselianGaloisOver (σ : Ω ≃ₐ[ResidueField A] Ω) :
    Over.mk (henselianGeomPoint A Ω) ⟶ Over.mk (henselianGeomPoint A Ω) :=
  Over.homMk (galOver σ).left (by
    have h : (galOver σ).left ≫ geomPt (ResidueField A) Ω = geomPt (ResidueField A) Ω :=
      Over.w (galOver σ)
    change (galOver σ).left ≫ geomPt (ResidueField A) Ω ≫ henselianClosedPoint A =
      geomPt (ResidueField A) Ω ≫ henselianClosedPoint A
    rw [← Category.assoc, h])

lemma henselianGaloisOver_left (σ : Ω ≃ₐ[ResidueField A] Ω) :
    (henselianGaloisOver σ).left = Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) := rfl

lemma henselianGaloisOver_one :
    henselianGaloisOver (1 : Ω ≃ₐ[ResidueField A] Ω) = 𝟙 _ := by
  ext : 1
  have h := congrArg CommaMorphism.left (galOver_one (K := ResidueField A) (Ω := Ω))
  exact h

lemma henselianGaloisOver_mul (σ τ : Ω ≃ₐ[ResidueField A] Ω) :
    henselianGaloisOver (σ * τ) = henselianGaloisOver σ ≫ henselianGaloisOver τ := by
  ext : 1
  have h := congrArg CommaMorphism.left (galOver_mul σ τ)
  exact h

variable (A Ω) [IsSepClosed Ω]

/-- The closed geometric point `x̄` of `Spec A`, as a point of the small étale site. -/
abbrev henselianGaloisPoint : (Spec (.of A)).smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (henselianGeomPoint A Ω)

variable {A Ω}

/-- `σ ∈ Gal(Ω/κ)` as an endomorphism of the point `x̄`: on fibers, `t ↦ Spec(σ) ≫ t`. -/
def henselianGaloisPointHom (σ : Ω ≃ₐ[ResidueField A] Ω) :
    henselianGaloisPoint A Ω ⟶ henselianGaloisPoint A Ω where
  hom := Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (henselianGaloisOver σ).op)

lemma henselianGaloisPointHom_one :
    henselianGaloisPointHom (1 : Ω ≃ₐ[ResidueField A] Ω) = 𝟙 (henselianGaloisPoint A Ω) := by
  ext X t
  change henselianGaloisOver 1 ≫ t = t
  rw [henselianGaloisOver_one]
  exact Category.id_comp _

lemma henselianGaloisPointHom_mul (σ τ : Ω ≃ₐ[ResidueField A] Ω) :
    henselianGaloisPointHom (σ * τ) = henselianGaloisPointHom σ ≫ henselianGaloisPointHom τ := by
  ext X t
  change henselianGaloisOver (σ * τ) ≫ t = henselianGaloisOver σ ≫ henselianGaloisOver τ ≫ t
  rw [henselianGaloisOver_mul]
  exact Category.assoc _ _ _

variable (A Ω)

/-- The action of `Gal(Ω/κ)` on the closed geometric point of `Spec A`. -/
def henselianGaloisAction :
    PointAction (henselianGaloisPoint A Ω) (Ω ≃ₐ[ResidueField A] Ω) where
  act := henselianGaloisPointHom
  act_one := henselianGaloisPointHom_one
  act_mul := henselianGaloisPointHom_mul

variable {A Ω}

lemma henselianGaloisAction_smul (σ : Ω ≃ₐ[ResidueField A] Ω) {X : (Spec (.of A)).Etale}
    (t : (henselianGaloisPoint A Ω).fiber.obj X) :
    (henselianGaloisAction A Ω).smul σ t = henselianGaloisOver σ ≫ t := rfl

lemma henselianGaloisAction_smul_left (σ : Ω ≃ₐ[ResidueField A] Ω) {X : (Spec (.of A)).Etale}
    (t : (henselianGaloisPoint A Ω).fiber.obj X) :
    ((henselianGaloisAction A Ω).smul σ t).left =
      Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ t.left := rfl

variable [Algebra.IsSeparable (ResidueField A) Ω]

/-- **Open stabilizers.** Every element of a fiber of the closed geometric point is fixed
by the fixing subgroup of a finite subextension of `Ω/κ`. -/
theorem henselianGaloisAction_isOpen_fiberStab (X : (Spec (.of A)).Etale)
    (t : (henselianGaloisPoint A Ω).fiber.obj X) :
    IsOpen (((henselianGaloisAction A Ω).fiberStab t : Subgroup (Ω ≃ₐ[ResidueField A] Ω)) :
      Set (Ω ≃ₐ[ResidueField A] Ω)) := by
  obtain ⟨y, hy⟩ : ∃ y : Spec (.of Ω) ⟶ X.left, y = t.left := ⟨_, rfl⟩
  have ht : y ≫ X.hom = henselianGeomPoint A Ω := hy ▸ Over.w t
  obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat) (j : Spec R ⟶ X.left)
      (_ : IsOpenImmersion j) (y' : Spec (.of Ω) ⟶ Spec R), y' ≫ j = y := by
    obtain ⟨R, j, _, hj, _⟩ := X.left.exists_affine_mem_range_and_range_subset
      (x := y.base default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  have : Etale X.hom := X.prop
  let φ := Spec.preimage (j ≫ X.hom)
  have hφ : Spec.map φ = j ≫ X.hom := Spec.map_preimage _
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; infer_instance
    exact RingHom.FiniteType.of_finitePresentation
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 this)
  let ψ := Spec.preimage y'
  have hψ : Spec.map ψ = y' := Spec.map_preimage _
  have hcomp : φ ≫ ψ = CommRingCat.ofHom (residue A) ≫
      CommRingCat.ofHom (algebraMap (ResidueField A) Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hφ, reassoc_of% hy', ht, Spec.map_comp]
    rfl
  let _ : Algebra A R := φ.hom.toAlgebra
  let _ : Algebra A Ω := ((algebraMap (ResidueField A) Ω).comp (residue A)).toAlgebra
  have hftA : Algebra.FiniteType A R := hft
  have hk : ∀ a : A, ψ (algebraMap A R a) = algebraMap A Ω a := fun a =>
    congrArg (fun g => g.hom a) hcomp
  let ψa : R →ₐ[A] Ω := { ψ.hom with commutes' := hk }
  obtain ⟨s, hs⟩ := hftA.out
  let E := IntermediateField.adjoin (ResidueField A) ((ψa : R → Ω) '' (s : Set R))
  have hfd : FiniteDimensional (ResidueField A) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen E)
  intro σ hσ
  have hσfix : ∀ r ∈ (s : Set R), σ (ψ r) = ψ r := fun r hr =>
    (mem_fixingSubgroup_iff _).1 hσ (ψ r)
      (IntermediateField.subset_adjoin _ _ ⟨r, hr, rfl⟩)
  let ψσ : R →ₐ[A] Ω :=
    { (σ : Ω →+* Ω).comp ψ.hom with
      commutes' := fun a => by
        change σ (ψ (algebraMap A R a)) = algebraMap A Ω a
        rw [hk]
        exact σ.commutes (residue A a) }
  have hext : ψσ = ψa := AlgHom.ext_of_adjoin_eq_top hs (fun r hr => hσfix r hr)
  have hring : ψ ≫ CommRingCat.ofHom (σ : Ω →+* Ω) = ψ := by
    ext r
    exact congrArg (fun g : R →ₐ[A] Ω => g r) hext
  have h2 : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Spec.map ψ = Spec.map ψ := by
    rw [← Spec.map_comp, hring]
  change (henselianGaloisAction A Ω).smul σ t = t
  apply Over.OverMorphism.ext
  rw [henselianGaloisAction_smul_left, ← hy, ← hy', ← hψ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h2)

/-- The stalk at the closed geometric point, with its Galois action, is a discrete
module. -/
theorem henselianGaloisAction_stalk_isDiscrete (F : EtaleAb (Spec (.of A))) :
    IsDiscreteAction (Ω ≃ₐ[ResidueField A] Ω) ((henselianGaloisAction A Ω).stalkFunctor.obj F) := by
  intro x
  obtain ⟨X, t, a, rfl⟩ := (henselianGaloisPoint A Ω).toPresheafFiber_jointly_surjective x
  change IsOpen ((stabSubgroup ((henselianGaloisAction A Ω).stalkFunctor.obj F) _ :
    Subgroup (Ω ≃ₐ[ResidueField A] Ω)) : Set (Ω ≃ₐ[ResidueField A] Ω))
  refine Subgroup.isOpen_mono ?_ (henselianGaloisAction_isOpen_fiberStab X t)
  intro σ hσ
  change (((henselianGaloisAction A Ω).stalkRep F σ).asHom).hom
    (((henselianGaloisPoint A Ω).toPresheafFiber X t F.obj).hom a) = _
  rw [(henselianGaloisAction A Ω).stalkRep_apply F σ X t a,
    show (henselianGaloisAction A Ω).smul σ t = t from hσ]
  rfl

variable (A Ω)

/-- The stalk at the closed geometric point with its Galois action, as a functor to
discrete `Gal(Ω/κ)`-modules. -/
def henselianGaloisStalk : EtaleAb (Spec (.of A)) ⥤ DiscMod (Ω ≃ₐ[ResidueField A] Ω) :=
  ObjectProperty.lift _ (henselianGaloisAction A Ω).stalkFunctor
    henselianGaloisAction_stalk_isDiscrete

@[simp] lemma henselianGaloisStalk_obj_obj (F : EtaleAb (Spec (.of A))) :
    ((henselianGaloisStalk A Ω).obj F).obj = (henselianGaloisAction A Ω).stalkFunctor.obj F :=
  rfl

end GaloisPoint

end ZInQ.Manuscript.RC.KatoSupport
