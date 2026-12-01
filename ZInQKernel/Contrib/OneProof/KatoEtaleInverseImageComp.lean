import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage

/-! Composition of étale inverse images. The inverse image along a composite
is the composite of the inverse images, by uniqueness of left adjoints applied
to the composition isomorphism of direct images; the units of the adjunctions
are compatible with this isomorphism, both as sheaf morphisms and on
sections. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The composition isomorphism of étale direct images, on sections: it is
restriction along the canonical isomorphism of iterated base changes. -/
theorem etaleDirectImageComp_hom_app_sections (F : EtaleAb X) (V : Z.Etale) :
    ((sheafToPresheaf _ _).map ((etaleDirectImageComp f g AddCommGrpCat.{u}).hom.app F)).app
        (op V) =
      F.obj.map ((etaleBaseChangeComp f g).hom.app V).op :=
  rfl

/-- The inverse of the composition isomorphism of étale direct images, on
sections. -/
theorem etaleDirectImageComp_inv_app_sections (F : EtaleAb X) (V : Z.Etale) :
    ((sheafToPresheaf _ _).map ((etaleDirectImageComp f g AddCommGrpCat.{u}).inv.app F)).app
        (op V) =
      F.obj.map ((etaleBaseChangeComp f g).inv.app V).op :=
  rfl

end

variable {Y TU U : Scheme.{u}} (p' : Y ⟶ TU) (tU : TU ⟶ U)

/-- The adjunction `f^* ⊣ f_*` for the composite `p' ≫ tU`, with right adjoint
rewritten as the composite of direct images. -/
noncomputable def etaleInverseImageCompAdjunction :
    etaleInverseImage (p' ≫ tU) ⊣
      etaleDirectImage p' AddCommGrpCat.{u} ⋙ etaleDirectImage tU AddCommGrpCat.{u} :=
  (etaleInverseImageAdjunction (p' ≫ tU)).ofNatIsoRight
    (etaleDirectImageComp p' tU AddCommGrpCat.{u}).symm

/-- Inverse images compose: `p'^* ∘ tU^* ≅ (p' ≫ tU)^*`. -/
noncomputable def etaleInverseImageComp :
    etaleInverseImage tU ⋙ etaleInverseImage p' ≅ etaleInverseImage (p' ≫ tU) :=
  Adjunction.leftAdjointUniq
    ((etaleInverseImageAdjunction tU).comp (etaleInverseImageAdjunction p'))
    (etaleInverseImageCompAdjunction p' tU)

theorem etaleInverseImageCompAdjunction_unit_app (G : EtaleAb U) :
    (etaleInverseImageCompAdjunction p' tU).unit.app G =
      (etaleInverseImageAdjunction (p' ≫ tU)).unit.app G ≫
        (etaleDirectImageComp p' tU AddCommGrpCat.{u}).inv.app _ := by
  simp [etaleInverseImageCompAdjunction]

/-- Compatibility of the units with the composition isomorphism, as sheaf
morphisms `G ⟶ (p' ≫ tU)_* (p'^* tU^* G)`. -/
theorem etaleInverseImageComp_unit_sheaf (G : EtaleAb U) :
    (etaleInverseImageAdjunction (p' ≫ tU)).unit.app G ≫
        (etaleDirectImage (p' ≫ tU) AddCommGrpCat.{u}).map
          ((etaleInverseImageComp p' tU).inv.app G) =
      (etaleInverseImageAdjunction tU).unit.app G ≫
        (etaleDirectImage tU AddCommGrpCat.{u}).map
          ((etaleInverseImageAdjunction p').unit.app ((etaleInverseImage tU).obj G)) ≫
        (etaleDirectImageComp p' tU AddCommGrpCat.{u}).hom.app _ := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (etaleInverseImageCompAdjunction p' tU)
    ((etaleInverseImageAdjunction tU).comp (etaleInverseImageAdjunction p')) G
  rw [← Adjunction.leftAdjointUniq_inv_app, etaleInverseImageCompAdjunction_unit_app,
    Adjunction.comp_unit_app] at h
  rw [Category.assoc, ← NatTrans.naturality] at h
  rw [← cancel_mono ((etaleDirectImageComp p' tU AddCommGrpCat.{u}).inv.app _)]
  refine (Category.assoc _ _ _).trans (h.trans ?_)
  simp only [Category.assoc]
  erw [Iso.hom_inv_id_app, Category.comp_id]

theorem etaleInverseImageComp_unit (G : EtaleAb U) (Z : U.Etale) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (p' ≫ tU)).unit.app G)).app (op Z) ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageComp p' tU).inv.app G)).app
        (op ((etaleBaseChange (p' ≫ tU)).obj Z)) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction tU).unit.app G)).app (op Z) ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p').unit.app
        ((etaleInverseImage tU).obj G))).app (op ((etaleBaseChange tU).obj Z)) ≫
      ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
        ((etaleBaseChangeComp p' tU).hom.app Z).op := by
  have h := congrArg (fun φ => ((sheafToPresheaf _ _).map φ).app (op Z))
    (etaleInverseImageComp_unit_sheaf p' tU G)
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  exact h

end ZInQ.Manuscript.RC.KatoSupport
