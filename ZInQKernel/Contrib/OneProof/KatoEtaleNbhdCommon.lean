import ZInQKernel.Contrib.OneProof.StrictHenselization
import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityCompat

/-! Pointed étale neighbourhoods as affine étale schemes.

For a commutative ring `A` and a field `Ω` with an `A`-algebra structure, a pointed étale
neighbourhood `B` (an object of `StrictHenselization.Nbhd A Ω`) gives the affine étale
`Spec A`-scheme `Spec B`. This file records the two functors (to the small affine étale site
and to the small étale site of `Spec A`) and the geometric point `Spec Ω ⟶ Spec A`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω]

/-- The geometric point `Spec Ω ⟶ Spec A` attached to the algebra structure. -/
noncomputable def nbhdGeomPoint : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A Ω))

instance nbhd_etale_specMap (B : Nbhd A Ω) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap A B.Ring))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- The structure map `Spec B ⟶ Spec A` of a neighbourhood. -/
noncomputable abbrev nbhdStructureMap (B : Nbhd A Ω) :
    Spec (CommRingCat.of B.Ring) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B.Ring))

lemma nbhdStructureMap_map {B B' : Nbhd A Ω} (f : B ⟶ B') :
    Spec.map (CommRingCat.ofHom f.1.toRingHom) ≫ nbhdStructureMap A Ω B =
      nbhdStructureMap A Ω B' := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact f.1.commutes x

/-- Pointed étale neighbourhoods as objects of the small affine étale site of `Spec A`. -/
noncomputable def nbhdAffineEtale : (Nbhd A Ω)ᵒᵖ ⥤ (Spec (CommRingCat.of A)).AffineEtale where
  obj B := Scheme.AffineEtale.mk (nbhdStructureMap A Ω B.unop)
  map {B B'} f := MorphismProperty.CostructuredArrow.homMk
    (CommRingCat.ofHom f.unop.1.toRingHom).op trivial (nbhdStructureMap_map A Ω f.unop)
  map_id B := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    rfl
  map_comp f g := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    rfl

/-- Pointed étale neighbourhoods as objects of the small étale site of `Spec A`. -/
noncomputable abbrev nbhdEtale : (Nbhd A Ω)ᵒᵖ ⥤ (Spec (CommRingCat.of A)).Etale :=
  nbhdAffineEtale A Ω ⋙ Scheme.AffineEtale.Spec _

lemma nbhdEtale_obj_hom (B : (Nbhd A Ω)ᵒᵖ) :
    ((nbhdEtale A Ω).obj B).hom = nbhdStructureMap A Ω B.unop := rfl

/-- The lift of the geometric point to a neighbourhood. -/
noncomputable def nbhdPointLift (B : Nbhd A Ω) :
    Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of B.Ring) :=
  Spec.map (CommRingCat.ofHom B.pt.toRingHom)

lemma nbhdPointLift_comp (B : Nbhd A Ω) :
    nbhdPointLift A Ω B ≫ nbhdStructureMap A Ω B = nbhdGeomPoint A Ω := by
  rw [nbhdPointLift, nbhdStructureMap, nbhdGeomPoint, ← Spec.map_comp]
  congr 1
  ext x
  exact B.pt.commutes x

end ZInQ.Manuscript.RC.KatoSupport
