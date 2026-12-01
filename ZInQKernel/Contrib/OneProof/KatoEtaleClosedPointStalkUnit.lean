import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage

/-! Stage description of the stalk of the étale inverse image: on the colimit
injection at a neighbourhood of the image point, the inverse of
`etaleInverseImageStalkIso` is the adjunction unit followed by the injection
at the base-changed neighbourhood. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section StalkUnitPoint

variable {C : Type*} [Category C] {J : GrothendieckTopology C} (Φ : J.Point.{u})
  {A : Type*} [Category A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]

/-- The unit of the skyscraper adjunction, followed by a projection, is the
colimit injection into the fiber. -/
theorem stalkUnit_skyscraperSheafAdjunction_unit_π (G : Sheaf J A) (W : C)
    (y : Φ.fiber.obj W) :
    (Φ.skyscraperSheafAdjunction.unit.app G).hom.app (op W) ≫
        Pi.π (fun (_ : Φ.fiber.obj W) ↦ Φ.sheafFiber.obj G) y =
      Φ.toPresheafFiber W y G.obj := by
  have h : (Φ.skyscraperSheafAdjunction.unit.app G).hom =
      Φ.skyscraperPresheafHomEquiv (𝟙 (Φ.presheafFiber.obj G.obj)) := by
    rw [← Adjunction.homEquiv_id]
    exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _)
  rw [h]
  exact (Φ.skyscraperPresheafHomEquiv_app_π (P := G.obj) (𝟙 _) W y).trans (Category.comp_id _)

/-- The counit of the skyscraper adjunction, on a colimit injection, is a projection. -/
theorem stalkUnit_toPresheafFiber_skyscraperSheafAdjunction_counit (M : A) (W : C)
    (y : Φ.fiber.obj W) :
    Φ.toPresheafFiber W y (Φ.skyscraperSheaf M).obj ≫ Φ.skyscraperSheafAdjunction.counit.app M =
      Pi.π (fun (_ : Φ.fiber.obj W) ↦ M) y := by
  have h : Φ.skyscraperSheafAdjunction.counit.app M =
      Φ.skyscraperPresheafHomEquiv.symm
        (𝟙 (Φ.skyscraperSheaf M) : Φ.skyscraperSheaf M ⟶ Φ.skyscraperSheaf M).hom := by
    rw [← Adjunction.homEquiv_symm_id]
    exact Φ.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 _)
  rw [h]
  exact (Φ.toPresheafFiber_skyscraperPresheafHomEquiv_symm (P := (Φ.skyscraperSheaf M).obj)
    (M := M) (𝟙 _) W y).trans (Category.id_comp _)

omit [HasProducts.{u} A] in
/-- The sheaf fiber functor on a colimit injection. -/
@[reassoc]
theorem stalkUnit_toPresheafFiber_sheafFiber_map {G G' : Sheaf J A} (g : G ⟶ G') (W : C)
    (y : Φ.fiber.obj W) :
    Φ.toPresheafFiber W y G.obj ≫ Φ.sheafFiber.map g =
      g.hom.app (op W) ≫ Φ.toPresheafFiber W y G'.obj :=
  Φ.toPresheafFiber_naturality g.hom W y

end StalkUnitPoint

section StalkUnitComap

variable {C D : Type*} [Category C] [Category D] {K : GrothendieckTopology D}
  (Φ : K.Point.{u}) (F : C ⥤ D) [RepresentablyFlat F] {J : GrothendieckTopology C}
  (hF : CoverPreserving J K F) [InitiallySmall.{u} (F ⋙ Φ.fiber).Elements]
  (A : Type*) [Category A] [HasProducts.{u} A] [Functor.IsContinuous F J K]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint] [HasColimitsOfSize.{u, u} A]

/-- The comparison of the fiber at the comap point with the fiber of the
pulled-back sheaf, on a colimit injection: the adjunction unit followed by the
colimit injection at the image neighbourhood. -/
theorem stalkUnit_toPresheafFiber_sheafFiberComapIso_hom (H : Sheaf J A) (V : C)
    (y : (Φ.comap F hF).fiber.obj V) :
    (Φ.comap F hF).toPresheafFiber V y H.obj ≫ (Φ.sheafFiberComapIso F hF A).hom.app H =
      ((F.sheafAdjunctionContinuous A J K).unit.app H).hom.app (op V) ≫
        Φ.toPresheafFiber (F.obj V) y ((F.sheafPullback A J K).obj H).obj := by
  rw [GrothendieckTopology.Point.sheafFiberComapIso_hom_app]
  dsimp only [GrothendieckTopology.Point.sheafFiber, Functor.comp_map, Functor.comp_obj]
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  erw [stalkUnit_toPresheafFiber_skyscraperSheafAdjunction_counit]
  refine whisker_eq _ ?_
  exact (whisker_eq _ (Category.id_comp _)).trans
    (stalkUnit_skyscraperSheafAdjunction_unit_π Φ _ (F.obj V) y)

end StalkUnitComap

theorem toPresheafFiber_etaleInverseImageStalkIso_inv {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (H : EtaleAb Y) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale (s ≫ f)).fiber.obj V) :
    (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber V x H.obj ≫
        (etaleInverseImageStalkIso f s).inv.app H =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app (op V) ≫
        (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj V)
          ((etaleComapFiberIso f s).inv.app V x) ((etaleInverseImage f).obj H).obj := by
  simp only [etaleInverseImageStalkIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  dsimp only [pointSheafFiberIsoOfFiberIso]
  have h1 : (Scheme.pointSmallEtale (s ≫ f)).toPresheafFiber V x H.obj ≫
      (GrothendieckTopology.Point.Hom.mk (etaleComapFiberIso f s).inv :
        (Scheme.pointSmallEtale s).comap (etaleBaseChange f) (etaleBaseChange_coverPreserving f) ⟶
          Scheme.pointSmallEtale (s ≫ f)).sheafFiber.app H =
      ((Scheme.pointSmallEtale s).comap (etaleBaseChange f)
        (etaleBaseChange_coverPreserving f)).toPresheafFiber V
          ((etaleComapFiberIso f s).inv.app V x) H.obj := by
    exact colimit.ι_desc _ _
  refine (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans ?_)
  exact stalkUnit_toPresheafFiber_sheafFiberComapIso_hom (Scheme.pointSmallEtale s)
    (etaleBaseChange f) (etaleBaseChange_coverPreserving f) AddCommGrpCat.{u} H V _

/-- Variant of `etaleInverseImageStalkIso` with the image point given by an equation. -/
noncomputable def etaleInverseImageStalkIso' {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (s' : Spec (.of Ω) ⟶ Y) (h : s ≫ f = s') :
    etaleInverseImage f ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := AddCommGrpCat.{u}) ≅
      (Scheme.pointSmallEtale s').sheafFiber := by
  subst h
  exact etaleInverseImageStalkIso f s

/-- The point of the base-changed neighbourhood determined by a point of a
neighbourhood of the image point and the geometric point itself. -/
noncomputable def etaleComapFiberElt {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (s' : Spec (.of Ω) ⟶ Y) (h : s ≫ f = s')
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V) :=
  Over.homMk (pullback.lift x.left s ((Over.w x).trans h.symm)) (pullback.lift_snd _ _ _)

theorem etaleComapFiberElt_fst {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (s' : Spec (.of Ω) ⟶ Y) (h : s ≫ f = s')
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (etaleComapFiberElt f s s' h V x).left ≫ pullback.fst _ _ = x.left :=
  pullback.lift_fst _ _ _

theorem etaleComapFiberElt_snd {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (s' : Spec (.of Ω) ⟶ Y) (h : s ≫ f = s')
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (etaleComapFiberElt f s s' h V x).left ≫ pullback.snd _ _ = s :=
  pullback.lift_snd _ _ _

theorem toPresheafFiber_etaleInverseImageStalkIso'_inv {X Y : Scheme.{u}} (f : X ⟶ Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) (s' : Spec (.of Ω) ⟶ Y)
    (h : s ≫ f = s') (H : EtaleAb Y) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s').fiber.obj V) :
    (Scheme.pointSmallEtale s').toPresheafFiber V x H.obj ≫
        (etaleInverseImageStalkIso' f s s' h).inv.app H =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app (op V) ≫
        (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange f).obj V)
          (etaleComapFiberElt f s s' h V x) ((etaleInverseImage f).obj H).obj := by
  subst h
  have hx : etaleComapFiberElt f s (s ≫ f) rfl V x = (etaleComapFiberIso f s).inv.app V x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (etaleComapFiberElt_fst f s _ rfl V x).trans (pullback.lift_fst _ _ _).symm
    · exact (etaleComapFiberElt_snd f s _ rfl V x).trans (pullback.lift_snd _ _ _).symm
  rw [hx]
  exact toPresheafFiber_etaleInverseImageStalkIso_inv f s H V x

end ZInQ.Manuscript.RC.KatoSupport
