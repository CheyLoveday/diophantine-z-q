import ZInQKernel.Contrib.OneProof.KatoEtaleFiniteBaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp

/-! # Units under finite base change and composite inverse images

* `katoR1_fbc_unit`: for a cartesian square with `π`, `π'` finite étale, the adjoint (under
  `g^* ⊣ g_*`) of finite base change `g^* π_* π^{-1} F ⟶ π'_* g'^* π^{-1} F ⟶ π'_* π'^{-1} g^* F`
  is `π_*` of `π^{-1}` of the unit of `g`, followed by `π^{-1} g_* ≅ g'_* π'^{-1}` and the
  composition square of direct images.
* `katoR1_unit_counit`: for a composite `g = ε ≫ η`, the adjoint of
  `g^* η_* G ≅ ε^* η^* η_* G ⟶ ε^* G` is `η_*` of the unit of `ε`, followed by the composition
  isomorphism of direct images and the transport along `g = ε ≫ η`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section FBC

variable {X Y T T' : Scheme.{u}} (π : X ⟶ Y) (g : T ⟶ Y) (π' : T' ⟶ T) (g' : T' ⟶ X)
  [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π']

/-- **Finite base change on units.** -/
theorem katoR1_fbc_unit (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction g).unit.app ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      (etaleDirectImage g AddCommGrpCat.{u}).map
        ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
          (etaleDirectImage π' AddCommGrpCat.{u}).map ((etaleFBCInverseImageMap π g π' g' hsq).app F)) =
    (etaleDirectImage π AddCommGrpCat.{u}).map
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
            ((etaleInverseImageAdjunction g).unit.app F) ≫
          (etaleFBCStar π g π' g' hsq).hom.app ((etaleInverseImage g).obj F)) ≫
      (etaleDirectImageSquare π g π' g' hsq.w.symm).app
        ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)) := by
  have hm := unit_mateEquiv_symm (etaleInverseImageAdjunction g) (etaleInverseImageAdjunction g')
    (etaleFBCStar π g π' g' hsq).hom F
  have hB := unit_mateEquiv_symm (etaleInverseImageAdjunction g') (etaleInverseImageAdjunction g)
    (etaleDirectImageSquare π g π' g' hsq.w.symm) ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)
  have hD : (etaleFBCDirect π g π' g' hsq hπ hπ').hom =
      (mateEquiv (etaleInverseImageAdjunction g') (etaleInverseImageAdjunction g)).symm
        (etaleDirectImageSquare π g π' g' hsq.w.symm) :=
    etaleFBCDirect_hom_eq π g π' g' hsq hπ hπ'
  have hn := (etaleDirectImageSquare π g π' g' hsq.w.symm).naturality
    ((etaleFBCInverseImageMap π g π' g' hsq).app F)
  dsimp only [Functor.id_obj, Functor.comp_map, Functor.comp_obj] at hm hB hn
  rw [hD, Functor.map_comp, ← Category.assoc, ← hB, Category.assoc, ← hn, ← Category.assoc,
    ← Functor.map_comp, hm]
  rfl

/-- **Finite base change on units, on sections over `W`.** -/
theorem katoR1_fbc_unit_app (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (W : Y.Etale) :
    ((etaleInverseImageAdjunction g).unit.app ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      (etaleDirectImage g AddCommGrpCat.{u}).map
        ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
          (etaleDirectImage π' AddCommGrpCat.{u}).map
            ((etaleFBCInverseImageMap π g π' g' hsq).app F))).hom.app (Opposite.op W) =
    ((etaleInverseImageAdjunction g).unit.app F).hom.app
        (Opposite.op ((etalePostcompose π).obj ((etaleBaseChange π).obj W))) ≫
      ((etaleInverseImage g).obj F).obj.map
        ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app
          ((etaleBaseChange π).obj W)).op ≫
      ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)).obj.map
        ((etaleBaseChangeSquareIso π g π' g' hsq.w.symm).hom.app W).op := by
  rw [katoR1_fbc_unit π g π' g' hsq hπ hπ' F, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, etaleFBC_directImage_map_app, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, etaleFBCStar_hom_app, etaleDirectImageSquare_app_hom_app]
  exact Category.assoc _ _ _

end FBC

section Comp

variable {Y Q T : Scheme.{u}} (η : Q ⟶ Y) (ε : T ⟶ Q)

/-- The adjoint of `(ε ≫ η)^* η_* G ≅ ε^* η^* η_* G ⟶ ε^* G` (counit of `η`). -/
theorem katoR1_unit_counit_comp (G : Sheaf Q.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction (ε ≫ η)).unit.app ((etaleDirectImage η AddCommGrpCat.{u}).obj G) ≫
      (etaleDirectImage (ε ≫ η) AddCommGrpCat.{u}).map
        ((etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj G) ≫
          (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app G)) =
      (etaleDirectImage η AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction ε).unit.app G) ≫
        (etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.app ((etaleInverseImage ε).obj G) := by
  have h1 := (etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.naturality
    ((etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app G))
  have h2 := (etaleInverseImageAdjunction ε).unit.naturality
    ((etaleInverseImageAdjunction η).counit.app G)
  have h3 := (etaleInverseImageAdjunction η).right_triangle_components G
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2 h3
  rw [Functor.map_comp, ← Category.assoc, etaleInverseImageComp_unit_sheaf, Category.assoc,
    Category.assoc, ← h1, ← Functor.map_comp_assoc, ← h2, Functor.map_comp_assoc, ← Category.assoc,
    h3]
  exact Category.id_comp _

/-- The same, with the transport along `g = ε ≫ η`. -/
theorem katoR1_unit_counit (g : T ⟶ Y) (h : g = ε ≫ η)
    (G : Sheaf Q.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction g).unit.app ((etaleDirectImage η AddCommGrpCat.{u}).obj G) ≫
      (etaleDirectImage g AddCommGrpCat.{u}).map
        ((eqToIso (congrArg etaleInverseImage h)).hom.app ((etaleDirectImage η AddCommGrpCat.{u}).obj G) ≫
          (etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj G) ≫
          (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app G)) =
      (etaleDirectImage η AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction ε).unit.app G) ≫
        (etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.app ((etaleInverseImage ε).obj G) ≫
        (eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).inv.app
          ((etaleInverseImage ε).obj G) := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  exact katoR1_unit_counit_comp η ε G

end Comp

section Congr

variable {X Y Z : Scheme.{u}}

/-- For `f = g`, the identification `W ×_{Y,g} X ⟶ W ×_{Y,f} X`. -/
def katoR1BCCongr {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (etaleBaseChange g).obj W ⟶ (etaleBaseChange f).obj W :=
  eqToHom (by rw [h])

/-- `η_* j_* ≅ (η ≫ j)_* = η_{Y*}` (composition followed by transport) on sections over `W`
(morphism form). -/
theorem katoR1_compCongr_app (η : X ⟶ Y) (j : Y ⟶ Z) (ηY : X ⟶ Z) (h : η ≫ j = ηY)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    ((etaleDirectImageComp η j AddCommGrpCat.{u} ≪≫
        eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).hom.app G).hom.app
          (Opposite.op W) =
      G.obj.map (katoR1BCCongr h W ≫ (etaleBaseChangeComp η j).hom.app W).op := by
  subst h
  simp [katoR1BCCongr]
  rfl

/-- Sections of `η_* j_* ≅ (η ≫ j)_* = η_{Y*}` (composition followed by transport). -/
theorem katoR1_compCongr_sections (η : X ⟶ Y) (j : Y ⟶ Z) (ηY : X ⟶ Z) (h : η ≫ j = ηY)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (a : ((etaleDirectImage j AddCommGrpCat.{u}).obj
      ((etaleDirectImage η AddCommGrpCat.{u}).obj G)).obj.obj (Opposite.op W)) :
    (((etaleDirectImageComp η j AddCommGrpCat.{u} ≪≫
        eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).hom.app G).hom.app
          (Opposite.op W)).hom a =
      (G.obj.map (katoR1BCCongr h W ≫ (etaleBaseChangeComp η j).hom.app W).op).hom a := by
  subst h
  simp [katoR1BCCongr]
  rfl

/-- A transport of direct images on sections over `W` (morphism form). -/
theorem katoR1_congrHom_app {f g : X ⟶ Y} (h : f = g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale) :
    ((eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).hom.app F).hom.app
        (Opposite.op W) = F.obj.map (katoR1BCCongr h W).op := by
  subst h
  simp [katoR1BCCongr]

/-- Sections of a transport of direct images. -/
theorem katoR1_congrHom_sections {f g : X ⟶ Y} (h : f = g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale)
    (b : ((etaleDirectImage f AddCommGrpCat.{u}).obj F).obj.obj (Opposite.op W)) :
    (((eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).hom.app F).hom.app
        (Opposite.op W)).hom b =
      (F.obj.map (katoR1BCCongr h W).op).hom b := by
  subst h
  simp [katoR1BCCongr]
  rfl

/-- The composition isomorphism of direct images on sections (morphism form). -/
theorem katoR1_comp_app (η : X ⟶ Y) (j : Y ⟶ Z) (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (W : Z.Etale) :
    ((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app G).hom.app (Opposite.op W) =
      G.obj.map ((etaleBaseChangeComp η j).hom.app W).op :=
  rfl

/-- Sections of the composition isomorphism of direct images. -/
theorem katoR1_comp_sections (η : X ⟶ Y) (j : Y ⟶ Z)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (a : ((etaleDirectImage j AddCommGrpCat.{u}).obj
      ((etaleDirectImage η AddCommGrpCat.{u}).obj G)).obj.obj (Opposite.op W)) :
    (((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app G).hom.app (Opposite.op W)).hom a =
      (G.obj.map ((etaleBaseChangeComp η j).hom.app W).op).hom a :=
  rfl

/-- The inverse of a transport of direct images on sections over `W` (morphism form). -/
theorem katoR1_congrInv_app {f g : X ⟶ Y} (h : f = g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale) :
    ((eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).inv.app F).hom.app
        (Opposite.op W) = F.obj.map (katoR1BCCongr h.symm W).op := by
  subst h
  simp [katoR1BCCongr]

/-- Sections of the inverse of a transport of direct images. -/
theorem katoR1_congrInv_sections {f g : X ⟶ Y} (h : f = g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Y.Etale)
    (b : ((etaleDirectImage g AddCommGrpCat.{u}).obj F).obj.obj (Opposite.op W)) :
    (((eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{u}) h)).inv.app F).hom.app
        (Opposite.op W)).hom b =
      (F.obj.map (katoR1BCCongr h.symm W).op).hom b := by
  subst h
  simp [katoR1BCCongr]
  rfl

end Congr

section Abstract

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {𝒬 : Type u₁} {𝒰 : Type u₂} {𝒴 : Type u₃} {𝒯 : Type u₄} [Category.{v₁} 𝒬]
  [Category.{v₂} 𝒰] [Category.{v₃} 𝒴] [Category.{v₄} 𝒯]

/-- Components of a chain of isomorphisms of the shape of `katoGPGlobalStep`. -/
theorem katoR1_chain_app (a : 𝒬 ⥤ 𝒰) (b : 𝒰 ⥤ 𝒴) (gs : 𝒴 ⥤ 𝒯) (d : 𝒬 ⥤ 𝒴) (dl : 𝒴 ⥤ 𝒬)
    (es : 𝒬 ⥤ 𝒯) (DC : a ⋙ b ≅ d) (IC : gs ≅ dl ⋙ es) (GC : d ⋙ dl ≅ 𝟭 𝒬) (G : 𝒬) :
    ((Functor.associator a b gs).symm ≪≫ Functor.isoWhiskerRight DC gs ≪≫
        Functor.isoWhiskerLeft d IC ≪≫ (Functor.associator d dl es).symm ≪≫
        Functor.isoWhiskerRight GC es ≪≫ Functor.leftUnitor es).hom.app G =
      gs.map (DC.hom.app G) ≫ IC.hom.app (d.obj G) ≫ es.map (GC.hom.app G) := by
  simp

/-- Unit naturality, composed form. -/
theorem katoR1_unit_nat_comp {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X Y : C} (f : X ⟶ Y) {Z : D} (k : L.obj Y ⟶ Z) :
    adj.unit.app X ≫ R.map (L.map f ≫ k) = f ≫ adj.unit.app Y ≫ R.map k := by
  have h := adj.unit.naturality f
  dsimp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h
  rw [Functor.map_comp, ← Category.assoc, ← h, Category.assoc]

/-- Components of a composite of five sheaf morphisms. -/
theorem katoR1_comp5_app {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {A : Type u₂} [Category.{v₂} A] {F₀ F₁ F₂ F₃ F₄ F₅ : Sheaf J A} (d : F₀ ⟶ F₁) (e : F₁ ⟶ F₂)
    (f : F₂ ⟶ F₃) (g : F₃ ⟶ F₄) (h : F₄ ⟶ F₅) (U : Cᵒᵖ) :
    ((d ≫ e) ≫ f ≫ g ≫ h).hom.app U =
      d.hom.app U ≫ e.hom.app U ≫ f.hom.app U ≫ g.hom.app U ≫ h.hom.app U := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]

end Abstract

end ZInQ.Manuscript.RC.KatoSupport
