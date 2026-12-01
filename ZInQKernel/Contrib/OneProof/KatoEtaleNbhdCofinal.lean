import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdCommon
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Filtered.Final

/-! Pointed étale neighbourhoods are cofinal among étale neighbourhoods of a geometric point.

Let `A` be a commutative ring and `Ω` a separably closed field with an `A`-algebra structure,
giving the geometric point `s : Spec Ω ⟶ Spec A`. The category of elements of the fiber functor
of the point of the small étale site defined by `s` is the category of étale neighbourhoods
`(W, w)` of `s`. Sending a pointed étale neighbourhood `B` to `(Spec B, Spec(B → Ω))` defines a
functor from `(Nbhd A Ω)ᵒᵖ` to this category of elements, which is fully faithful and initial
(Stacks, Lemma 04HX, see also 03PQ): every étale neighbourhood of `s` is dominated by an affine
one. Consequently the stalk at `s` of a presheaf on the small étale site of `Spec A` is the
colimit of its values over the pointed étale neighbourhoods. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω] [IsSepClosed Ω]

/-- The lift of the geometric point to a neighbourhood, as an element of the fiber of the
point of the small étale site. -/
noncomputable def nbhdPointOver (B : Nbhd A Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber.obj ((nbhdEtale A Ω).obj (op B)) :=
  Over.homMk (nbhdPointLift A Ω B) (nbhdPointLift_comp A Ω B)

lemma nbhdPointOver_left (B : Nbhd A Ω) :
    (nbhdPointOver A Ω B).left = nbhdPointLift A Ω B := rfl

omit [IsSepClosed Ω] in
lemma nbhdPointLift_map {B B' : Nbhd A Ω} (f : B ⟶ B') :
    nbhdPointLift A Ω B' ≫ Spec.map (CommRingCat.ofHom f.1.toRingHom) =
      nbhdPointLift A Ω B := by
  rw [nbhdPointLift, nbhdPointLift, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  exact Nbhd.pt_comp f x

/-- Pointed étale neighbourhoods as étale neighbourhoods of the geometric point, i.e. as
elements of the fiber functor of the corresponding point of the small étale site. -/
noncomputable def nbhdToElements :
    (Nbhd A Ω)ᵒᵖ ⥤ (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber.Elements where
  obj B := Functor.elementsMk _ ((nbhdEtale A Ω).obj B) (nbhdPointOver A Ω B.unop)
  map {B B'} f := Functor.Elements.homMk ((nbhdEtale A Ω).map f) (by
    apply Over.OverMorphism.ext
    exact nbhdPointLift_map A Ω f.unop)
  map_id B := by
    apply Functor.Elements.Hom.ext
    exact (nbhdEtale A Ω).map_id B
  map_comp f g := by
    apply Functor.Elements.Hom.ext
    exact (nbhdEtale A Ω).map_comp f g

theorem nbhdToElements_comp_π :
    nbhdToElements A Ω ⋙ Functor.Elements.π _ = nbhdEtale A Ω := rfl

lemma nbhdToElements_obj (B : (Nbhd A Ω)ᵒᵖ) :
    (nbhdToElements A Ω).obj B =
      Functor.elementsMk _ ((nbhdEtale A Ω).obj B) (nbhdPointOver A Ω B.unop) := rfl

lemma nbhdToElements_map_hom {B B' : (Nbhd A Ω)ᵒᵖ} (f : B ⟶ B') :
    ((nbhdToElements A Ω).map f).hom = (nbhdEtale A Ω).map f := rfl

instance nbhdToElements_faithful : (nbhdToElements A Ω).Faithful where
  map_injective {B B'} f f' h := by
    have h1 : Spec.map (CommRingCat.ofHom f.unop.1.toRingHom) =
        Spec.map (CommRingCat.ofHom f'.unop.1.toRingHom) :=
      congrArg (fun g => g.hom.left) h
    have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    apply Quiver.Hom.unop_inj
    exact Nbhd.hom_ext fun x => RingHom.congr_fun h2 x

instance nbhdToElements_full : (nbhdToElements A Ω).Full where
  map_surjective {B B'} g := by
    let φ : CommRingCat.of B'.unop.Ring ⟶ CommRingCat.of B.unop.Ring :=
      Spec.preimage g.hom.left
    have hφ : Spec.map φ = g.hom.left := Spec.map_preimage _
    have hA : φ.hom.comp (algebraMap A B'.unop.Ring) = algebraMap A B.unop.Ring := by
      have h1 : Spec.map (CommRingCat.ofHom (algebraMap A B'.unop.Ring) ≫ φ) =
          Spec.map (CommRingCat.ofHom (algebraMap A B.unop.Ring)) := by
        rw [Spec.map_comp, hφ]
        exact MorphismProperty.Over.w g.hom
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    let ψ : B'.unop.Ring →ₐ[A] B.unop.Ring :=
      { φ.hom with commutes' := fun a => RingHom.congr_fun hA a }
    have hpt : B.unop.pt.comp ψ = B'.unop.pt := by
      have h2 : Spec.map (φ ≫ CommRingCat.ofHom B.unop.pt.toRingHom) =
          Spec.map (CommRingCat.ofHom B'.unop.pt.toRingHom) := by
        rw [Spec.map_comp, hφ]
        exact congrArg (fun t => t.left) g.map_val
      have h3 := congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
      exact AlgHom.ext fun x => RingHom.congr_fun h3 x
    refine ⟨Quiver.Hom.op (show B'.unop ⟶ B.unop from ⟨ψ, hpt⟩), ?_⟩
    apply Functor.Elements.Hom.ext
    apply MorphismProperty.Over.Hom.ext
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) = g.hom.left
    rw [← hφ]
    rfl

/-- The existence half of cofinality: every étale neighbourhood of the geometric point is
dominated by a pointed étale neighbourhood (an affine open containing the image of the point). -/
theorem nbhdToElements_exists
    (d : (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber.Elements) :
    ∃ B, Nonempty ((nbhdToElements A Ω).obj B ⟶ d) := by
  induction d with | @mk X l
  cases X with | _ Y f
  obtain ⟨y, hl, rfl⟩ := Over.homMk_surjective l
  dsimp at y hl
  obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ Y)
      (_ : IsOpenImmersion j) (y' : Spec (CommRingCat.of Ω) ⟶ Spec R), y' ≫ j = y := by
    obtain ⟨R, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := y default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let φ : CommRingCat.of A ⟶ R := Spec.preimage (j ≫ f)
  have hφ : Spec.map φ = j ≫ f := Spec.map_preimage _
  let _ : Algebra A R := φ.hom.toAlgebra
  have hEt : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.Etale A R := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at hEt
    exact RingHom.etale_algebraMap.mp hEt
  let ψ : R ⟶ CommRingCat.of Ω := Spec.preimage y'
  have hψ : Spec.map ψ = y' := Spec.map_preimage _
  have hψA : ψ.hom.comp φ.hom = algebraMap A Ω := by
    have h1 : Spec.map (φ ≫ ψ) = Spec.map (CommRingCat.ofHom (algebraMap A Ω)) := by
      rw [Spec.map_comp, hψ, hφ, reassoc_of% hy', hl]
      rfl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  let α : R →ₐ[A] Ω := { ψ.hom with commutes' := fun a => RingHom.congr_fun hψA a }
  obtain ⟨B, e, he⟩ := Nbhd.exists_iso R α
  have hw : (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ j) ≫ f =
      nbhdStructureMap A Ω B := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]
    congr 1
    ext a
    exact e.commutes a
  have hpt : nbhdPointLift A Ω B ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ j =
      y := by
    rw [← hy', ← Category.assoc]
    congr 1
    rw [nbhdPointLift, ← Spec.map_comp, ← hψ]
    congr 1
    ext x
    exact AlgHom.congr_fun he x
  refine ⟨op B, ⟨Functor.Elements.homMk
    (MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫ j) hw
      trivial) ?_⟩⟩
  apply Over.OverMorphism.ext
  exact hpt

/-- Pointed étale neighbourhoods are cofinal among the étale neighbourhoods of the geometric
point (Stacks, Lemma 04HX). -/
instance nbhdToElements_initial : (nbhdToElements A Ω).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (nbhdToElements_exists A Ω)

section Colimit

variable {C : Type*} [Category* C] [HasColimitsOfSize.{u, u} C]

/-- The stalk colimit over all étale neighbourhoods of the geometric point is the colimit over
the pointed étale neighbourhoods. -/
noncomputable def nbhdStalkColimitIso (P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ C) :
    colimit ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P) ≅
      colimit ((nbhdEtale A Ω).op ⋙ P) :=
  (Functor.Final.colimitIso (nbhdToElements A Ω).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P)).symm

@[reassoc (attr := simp)]
theorem ι_nbhdStalkColimitIso_hom (P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ C)
    (B : (Nbhd A Ω)ᵒᵖ) :
    colimit.ι ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P)
        (op ((nbhdToElements A Ω).obj B)) ≫ (nbhdStalkColimitIso A Ω P).hom =
      colimit.ι ((nbhdEtale A Ω).op ⋙ P) (op B) :=
  Functor.Final.ι_colimitIso_inv (nbhdToElements A Ω).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P) (op B)

@[reassoc (attr := simp)]
theorem ι_nbhdStalkColimitIso_inv (P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ C)
    (B : (Nbhd A Ω)ᵒᵖ) :
    colimit.ι ((nbhdEtale A Ω).op ⋙ P) (op B) ≫ (nbhdStalkColimitIso A Ω P).inv =
      colimit.ι ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P)
        (op ((nbhdToElements A Ω).obj B)) :=
  Functor.Final.ι_colimitIso_hom (nbhdToElements A Ω).op
    ((Functor.Elements.π (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).fiber).op ⋙ P) (op B)

/-- The canonical map to the stalk from the sections over a neighbourhood goes, under
`nbhdStalkColimitIso`, to the colimit injection at that neighbourhood. -/
@[reassoc]
theorem toPresheafFiber_nbhdStalkColimitIso_hom (P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ C)
    (B : Nbhd A Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).toPresheafFiber ((nbhdEtale A Ω).obj (op B))
        (nbhdPointOver A Ω B) P ≫ (nbhdStalkColimitIso A Ω P).hom =
      colimit.ι ((nbhdEtale A Ω).op ⋙ P) (op (op B)) :=
  ι_nbhdStalkColimitIso_hom A Ω P (op B)

/-- The fiber of a presheaf at the geometric point as a colimit over pointed étale
neighbourhoods. -/
noncomputable def nbhdPresheafFiberIso (P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ C) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).presheafFiber.obj P ≅
      colimit ((nbhdEtale A Ω).op ⋙ P) :=
  nbhdStalkColimitIso A Ω P

/-- The fiber of a sheaf at the geometric point as a colimit over pointed étale
neighbourhoods. -/
noncomputable def nbhdSheafFiberIso
    (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology C) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).sheafFiber.obj G ≅
      colimit ((nbhdEtale A Ω).op ⋙
        (sheafToPresheaf (Spec (CommRingCat.of A)).smallEtaleTopology C).obj G) :=
  nbhdStalkColimitIso A Ω _

end Colimit

end ZInQ.Manuscript.RC.KatoSupport
