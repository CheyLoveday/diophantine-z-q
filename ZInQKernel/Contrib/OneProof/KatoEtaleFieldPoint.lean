import ZInQKernel.Contrib.OneProof.KatoEtaleRestrictionEquivalence
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointStalkUnit
import ZInQKernel.Contrib.OneProof.EtaleFieldGalois

/-! # Geometric points of an étale scheme over a field and an extension of the base

Let `f : F →+* L` be a map of fields, `s = Spec f : Spec L ⟶ Spec F`, `Ω_F` a separable
closure of `F`, `Ω_L` a separably closed field over `L`, and `ι : Ω_F →+* Ω_L` compatible
with `f`. Then `Spec ι` is a morphism from the geometric point `Spec Ω_L ⟶ Spec L ⟶ Spec F`
to the geometric point `x̄ : Spec Ω_F ⟶ Spec F` over `Spec F`.

* `spec_map_field_cancel`: morphisms out of the spectrum of a field are determined after
  precomposition with `Spec ι` for any field extension `ι`.
* `fieldPointHom_app_bijective`: for every `X` étale over `Spec F`, precomposition with
  `Spec ι` is a bijection `Mor_F(Spec Ω_F, X) ≃ Mor_F(Spec Ω_L, X)`. Surjectivity uses an
  affine chart `Spec R ⊆ X`: `R` is étale, hence finite, over `F`, so the image of `R` in
  `Ω_L` consists of separable algebraic elements over `F`, which lie in `ι(Ω_F)` since
  `Ω_F` is separably closed.
* `fieldFiberIso`: the fiber functors of the two points are isomorphic. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Morphisms out of the spectrum of a field are determined after precomposition with the
spectrum of a field extension. -/
theorem spec_map_field_cancel {K₁ K₂ : Type u} [Field K₁] [Field K₂] (ι : K₁ →+* K₂)
    {X : Scheme.{u}} {a b : Spec (.of K₁) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom ι) ≫ a = Spec.map (CommRingCat.ofHom ι) ≫ b) : a = b := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K₁ X).symm.surjective a
  obtain ⟨⟨y, ψ⟩, rfl⟩ := (Scheme.SpecToEquivOfField K₁ X).symm.surjective b
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h ⊢
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h
  have h' : (⟨x, φ ≫ CommRingCat.ofHom ι⟩ : Σ x, X.residueField x ⟶ CommRingCat.of K₂) =
      ⟨y, ψ ≫ CommRingCat.ofHom ι⟩ :=
    (Scheme.SpecToEquivOfField K₂ X).symm.injective h
  rw [Scheme.SpecToEquivOfField_eq_iff] at h'
  obtain ⟨hxy, h2⟩ := h'
  dsimp only at hxy h2
  subst hxy
  have hφψ : φ = ψ := by
    ext z
    have h3 := congrArg (fun k => k.hom z) h2
    simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp] at h3
    exact ι.injective h3
  rw [hφψ]

section FieldPoint

variable {F L : Type u} [Field F] [Field L] (f : F →+* L)
  (ΩF : Type u) [Field ΩF] [Algebra F ΩF] (ΩL : Type u) [Field ΩL] [Algebra L ΩL]
  (ι : ΩF →+* ΩL) (hι : ι.comp (algebraMap F ΩF) = (algebraMap L ΩL).comp f)

include hι in
theorem geomPt_comp_specMap :
    Spec.map (CommRingCat.ofHom ι) ≫ geomPt F ΩF =
      geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [geomPt, geomPt, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hι]

/-- `Spec ι` as a morphism of geometric points over `Spec F`. -/
def fieldOverHom :
    Over.mk (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) ⟶ Over.mk (geomPt F ΩF) :=
  Over.homMk (Spec.map (CommRingCat.ofHom ι)) (geomPt_comp_specMap f ΩF ΩL ι hι)

lemma fieldOverHom_left :
    (fieldOverHom f ΩF ΩL ι hι).left = Spec.map (CommRingCat.ofHom ι) := rfl

variable [IsSepClosed ΩF] [IsSepClosed ΩL]

/-- The morphism of points of the small étale site of `Spec F` given by `Spec ι`: on fibers,
`t ↦ Spec ι ≫ t`. -/
def fieldPointHom :
    Scheme.pointSmallEtale (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) ⟶ point F ΩF where
  hom := Functor.whiskerLeft (Scheme.Etale.forget _)
    (coyoneda.map (fieldOverHom f ΩF ΩL ι hι).op)

lemma fieldPointHom_hom_app (X : (Spec (.of F)).Etale) (t : Fib F ΩF X) :
    (fieldPointHom f ΩF ΩL ι hι).hom.app X t = fieldOverHom f ΩF ΩL ι hι ≫ t := rfl

/-- **Geometric points of étale `F`-schemes do not change along `Spec ι`.** -/
theorem fieldPointHom_app_bijective [Algebra.IsSeparable F ΩF] (X : (Spec (.of F)).Etale) :
    Function.Bijective ((fieldPointHom f ΩF ΩL ι hι).hom.app X) := by
  constructor
  · intro t₁ t₂ h
    have h' : Spec.map (CommRingCat.ofHom ι) ≫ t₁.left = Spec.map (CommRingCat.ofHom ι) ≫ t₂.left :=
      congrArg CommaMorphism.left h
    exact Over.OverMorphism.ext (spec_map_field_cancel ι h')
  · intro t'
    obtain ⟨y, hy⟩ : ∃ y : Spec (.of ΩL) ⟶ X.left, y = t'.left := ⟨_, rfl⟩
    have ht : y ≫ X.hom = geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f) := hy ▸ Over.w t'
    obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat) (j : Spec R ⟶ X.left)
        (_ : IsOpenImmersion j) (y' : Spec (.of ΩL) ⟶ Spec R), y' ≫ j = y := by
      obtain ⟨R, j, _, hj, _⟩ := X.left.exists_affine_mem_range_and_range_subset
        (x := y.base default) (U := ⊤) (by simp)
      refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a default]
    have : Etale X.hom := X.prop
    let φ := Spec.preimage (j ≫ X.hom)
    have hφ : Spec.map φ = j ≫ X.hom := Spec.map_preimage _
    have hét : φ.hom.Etale := by
      have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
    let ψ := Spec.preimage y'
    have hψ : Spec.map ψ = y' := Spec.map_preimage _
    have hcomp : φ ≫ ψ = CommRingCat.ofHom ((algebraMap L ΩL).comp f) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, hφ, reassoc_of% hy', ht, geomPt, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
    let _ : Algebra F R := φ.hom.toAlgebra
    have hEt : Algebra.Etale F R := hét
    let _ : Algebra F ΩL := ((algebraMap L ΩL).comp f).toAlgebra
    have hk : ∀ a : F, ψ (algebraMap F R a) = algebraMap F ΩL a := fun a =>
      congrArg (fun g => g.hom a) hcomp
    let ψa : R →ₐ[F] ΩL := { ψ.hom with commutes' := hk }
    have hmem : ∀ r : R, ψ r ∈ ι.range := by
      intro r
      have : (RingHom.ker ψa).IsPrime := RingHom.ker_isPrime ψa
      have hsepq : IsSeparable F (Ideal.Quotient.mk (RingHom.ker ψa) r) :=
        Algebra.IsSeparable.isSeparable F _
      have hsep : IsSeparable F (ψ r) := by
        have h1 : ψ r = Ideal.kerLiftAlg ψa (Ideal.Quotient.mk (RingHom.ker ψa) r) :=
          (Ideal.kerLiftAlg_mk ψa r).symm
        rw [h1, IsSeparable, minpoly.algHom_eq _ (Ideal.kerLiftAlg_injective ψa)]
        exact hsepq
      have hint : IsIntegral F (ψ r) := hsep.isIntegral
      have hsplit := IsSepClosed.splits_codomain (f := algebraMap F ΩF) (minpoly F (ψ r)) hsep
      refine hsplit.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hint)) ?_
      rw [Polynomial.map_map, hι, Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
      exact minpoly.aeval F (ψ r)
    let e : ΩF ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b hab => ι.injective (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
    let ψ' : R →+* ΩF := e.symm.toRingHom.comp (ψ.hom.codRestrict ι.range hmem)
    have hψ' : ∀ r, ι (ψ' r) = ψ r := fun r =>
      congrArg Subtype.val (e.apply_symm_apply ⟨ψ r, hmem r⟩)
    have hψι : CommRingCat.ofHom ψ' ≫ CommRingCat.ofHom ι = ψ := by
      ext r
      exact hψ' r
    have hφψ' : φ ≫ CommRingCat.ofHom ψ' = CommRingCat.ofHom (algebraMap F ΩF) := by
      ext a
      apply ι.injective
      change ι (ψ' (φ a)) = ι (algebraMap F ΩF a)
      rw [hψ']
      exact (congrArg (fun g => g.hom a) hcomp).trans
        (congrArg (fun g : F →+* ΩL => g a) hι).symm
    refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom ψ') ≫ j) ?_, ?_⟩
    · change (Spec.map (CommRingCat.ofHom ψ') ≫ j) ≫ X.hom = geomPt F ΩF
      rw [Category.assoc, ← hφ, ← Spec.map_comp, hφψ']
      rfl
    · apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom ψ') ≫ j = t'.left
      rw [← Spec.map_comp_assoc, hψι, hψ, hy', hy]

variable [Algebra.IsSeparable F ΩF]

instance fieldPointHom_hom_isIso : IsIso (fieldPointHom f ΩF ΩL ι hι).hom := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  exact (isIso_iff_bijective _).2 (fieldPointHom_app_bijective f ΩF ΩL ι hι X)

/-- The fiber functors of `x̄` and of `Spec Ω_L ⟶ Spec L ⟶ Spec F` are isomorphic. -/
def fieldFiberIso :
    (point F ΩF).fiber ≅
      (Scheme.pointSmallEtale (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f))).fiber :=
  asIso (fieldPointHom f ΩF ΩL ι hι).hom

end FieldPoint

end ZInQ.Manuscript.RC.KatoSupport
