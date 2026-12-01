module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityBase

/-! Step S3 of the continuity of étale cohomology along cofiltered limits (Stacks 03Q6, 09YQ):
for an étale `Y`-scheme `T` presented as a cofiltered limit of affine étale `X`-schemes `D_j`,
the value at `T` of the left Kan extension of a presheaf `F'` on the affine étale site of `X`
along base change is `colim_j F'(D_j)`. The presentation gives a final functor into the
indexing category of the pointwise left Kan extension; finality uses that étale morphisms are
locally of finite presentation (Stacks 01ZC). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X}

set_option backward.isDefEq.respectTransparency false in
theorem affineEtaleToScheme_map_injective {U V : X.AffineEtale} {f g : U ⟶ V}
    (h : (affineEtaleToScheme X).map f = (affineEtaleToScheme X).map g) : f = g :=
  (Scheme.AffineEtale.Spec X).map_injective (MorphismProperty.Over.Hom.ext h)

/-- Two morphisms into a base change agree if their first projections agree. -/
theorem etaleAffineBaseChange_hom_ext {T : Y.Etale} {U : X.AffineEtale}
    {a b : T ⟶ (etaleAffineBaseChange p).obj U}
    (h : a.left ≫ pullback.fst _ _ = b.left ≫ pullback.fst _ _) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext h
  exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm

@[reassoc (attr := simp)]
theorem etaleAffineBaseChange_map_left_fst {U V : X.AffineEtale} (g : U ⟶ V) :
    ((etaleAffineBaseChange p).map g).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (affineEtaleToScheme X).map g :=
  pullback.lift_fst _ _ _

namespace EtaleProPresentation

variable {J : Type u} [SmallCategory J] [IsCofiltered J] {T : Y.Etale}
  (P : EtaleProPresentation p J T)

/-- The canonical map `T ⟶ D_j ×_X Y` induced by the projection `T ⟶ D_j`. -/
def toBaseChange (j : J) : T ⟶ (etaleAffineBaseChange p).obj (P.D.obj j) :=
  MorphismProperty.Over.homMk (pullback.lift (P.π.app j) T.hom (P.w j)) (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem toBaseChange_left_fst (j : J) :
    (P.toBaseChange j).left ≫ pullback.fst _ _ = P.π.app j :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem toBaseChange_comp_map {j j' : J} (g : j ⟶ j') :
    P.toBaseChange j ≫ (etaleAffineBaseChange p).map (P.D.map g) = P.toBaseChange j' := by
  apply etaleAffineBaseChange_hom_ext
  have := P.π.naturality g
  simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map, Category.id_comp,
    Functor.comp_map] at this
  rw [toBaseChange_left_fst, this]
  change (P.toBaseChange j).left ≫ ((etaleAffineBaseChange p).map (P.D.map g)).left ≫ _ = _
  rw [etaleAffineBaseChange_map_left_fst, ← Category.assoc, toBaseChange_left_fst]
  rfl

/-- The functor from the (opposite of the) index category to the indexing category of the
pointwise left Kan extension at `T`. -/
@[simps!]
def toCostructuredArrow : Jᵒᵖ ⥤ CostructuredArrow (etaleAffineBaseChange p).op (op T) where
  obj j := CostructuredArrow.mk (Y := op (P.D.obj j.unop)) (P.toBaseChange j.unop).op
  map {j j'} g := CostructuredArrow.homMk (P.D.map g.unop).op (by
    apply Quiver.Hom.unop_inj
    exact P.toBaseChange_comp_map g.unop)
  map_id j := by ext; simp
  map_comp f g := by ext; simp

/-- The structure morphisms `D_j ⟶ X` as a natural transformation to the constant diagram. -/
@[simps]
def structureNatTrans : P.D ⋙ affineEtaleToScheme X ⟶ (Functor.const J).obj X where
  app j := ((Scheme.AffineEtale.Spec X).obj (P.D.obj j)).hom
  naturality j j' g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map]
    exact MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map (P.D.map g))

instance isAffine_D_obj (j : J) : IsAffine ((P.D ⋙ affineEtaleToScheme X).obj j) := by
  change IsAffine (Scheme.Spec.obj (P.D.obj j).left); infer_instance

instance isAffineHom_D_map {j j' : J} (g : j ⟶ j') :
    IsAffineHom ((P.D ⋙ affineEtaleToScheme X).map g) :=
  isAffineHom_of_isAffine _

scoped instance _root_.ZInQ.Manuscript.RC.KatoSupport.affineEtale_locallyOfFinitePresentation
    (U : X.AffineEtale) : LocallyOfFinitePresentation ((Scheme.AffineEtale.Spec X).obj U).hom := by
  have := ((Scheme.AffineEtale.Spec X).obj U).prop
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance final_toCostructuredArrow : P.toCostructuredArrow.Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro d
    let U := d.left.unop
    let φ : T ⟶ (etaleAffineBaseChange p).obj U := d.hom.unop
    obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (P.D ⋙ affineEtaleToScheme X) P.structureNatTrans ((Scheme.AffineEtale.Spec X).obj U).hom
      _ P.isLimit (φ.left ≫ pullback.fst _ _) (by
        ext j
        simp only [NatTrans.comp_app, structureNatTrans_app, Functor.const_map_app,
          Category.assoc, pullback.condition]
        erw [P.w j, MorphismProperty.Over.w_assoc φ])
    let gA : P.D.obj i ⟶ U := (Scheme.AffineEtale.Spec X).preimage
      (MorphismProperty.Over.homMk g hg2)
    refine ⟨op i, ⟨CostructuredArrow.homMk gA.op ?_⟩⟩
    apply Quiver.Hom.unop_inj
    apply etaleAffineBaseChange_hom_ext
    change (P.toBaseChange i).left ≫ ((etaleAffineBaseChange p).map gA).left ≫ _ = _
    rw [etaleAffineBaseChange_map_left_fst, ← Category.assoc, toBaseChange_left_fst]
    have : (affineEtaleToScheme X).map gA = g := by
      change ((Scheme.AffineEtale.Spec X).map gA).left = g
      rw [Functor.map_preimage]; rfl
    rw [this, ← hg1]
  · intro d c s s'
    have key : ∀ s : d ⟶ P.toCostructuredArrow.obj c,
        P.π.app c.unop ≫ (affineEtaleToScheme X).map s.left.unop =
          d.hom.unop.left ≫ pullback.fst _ _ := by
      intro s
      have hw := congrArg Quiver.Hom.unop (CostructuredArrow.w s)
      change P.toBaseChange c.unop ≫ (etaleAffineBaseChange p).map s.left.unop = d.hom.unop at hw
      rw [← hw]
      change _ = (P.toBaseChange c.unop).left ≫
        ((etaleAffineBaseChange p).map s.left.unop).left ≫ _
      rw [etaleAffineBaseChange_map_left_fst, ← Category.assoc]
      erw [toBaseChange_left_fst]
    obtain ⟨k, hik, heq⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
      (P.D ⋙ affineEtaleToScheme X) P.structureNatTrans
      ((Scheme.AffineEtale.Spec X).obj d.left.unop).hom _ P.isLimit
      ((affineEtaleToScheme X).map s.left.unop) ((affineEtaleToScheme X).map s'.left.unop)
      (MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map s.left.unop)).symm
      (MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map s'.left.unop)).symm
      ((key s).trans (key s').symm)
    refine ⟨op k, hik.op, ?_⟩
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply affineEtaleToScheme_map_injective
    change (affineEtaleToScheme X).map (P.D.map hik ≫ s.left.unop) =
      (affineEtaleToScheme X).map (P.D.map hik ≫ s'.left.unop)
    rw [Functor.map_comp, Functor.map_comp]
    exact heq

/-- S3: value of the Lan pullback at a pro-presented object: the colimit over the
indexing category of the pointwise left Kan extension is computed on the cofinal subdiagram
given by the presentation (step of Stacks 03Q6, 09YQ). -/
def lanValueIso (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (etaleLanPullback p F').obj (op T) ≅ colimit (P.D.op ⋙ F') :=
  (Iso.refl _ : (etaleLanPullback p F').obj (op T) ≅
      ((etaleAffineBaseChange p).op.leftKanExtension F').obj (op T)) ≪≫
  (etaleAffineBaseChange p).op.leftKanExtensionObjIsoColimit F' (op T) ≪≫
    (Functor.Final.colimitIso P.toCostructuredArrow
      (CostructuredArrow.proj (etaleAffineBaseChange p).op (op T) ⋙ F')).symm

/-- The coprojection `F'(D_j) ⟶ colim` followed by the inverse of `lanValueIso` is the
canonical map `F'(D_j) ⟶ (Lan F')(D_j ×_X Y) ⟶ (Lan F')(T)`. -/
@[reassoc]
theorem ι_lanValueIso_inv (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) (j : J) :
    colimit.ι (P.D.op ⋙ F') (op j) ≫ (P.lanValueIso F').inv =
      ((etaleAffineBaseChange p).op.lanUnit.app F').app (op (P.D.obj j)) ≫
        (etaleLanPullback p F').map (P.toBaseChange j).op := by
  change colimit.ι (P.toCostructuredArrow ⋙
      CostructuredArrow.proj (etaleAffineBaseChange p).op (op T) ⋙ F') (op j) ≫
    (Functor.Final.colimitIso P.toCostructuredArrow
      (CostructuredArrow.proj (etaleAffineBaseChange p).op (op T) ⋙ F')).hom ≫
    ((etaleAffineBaseChange p).op.leftKanExtensionObjIsoColimit F' (op T)).inv ≫ 𝟙 _ = _
  rw [Functor.Final.ι_colimitIso_hom_assoc, Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the canonical maps with a morphism of presentations. -/
theorem toBaseChange_comp_τ {T' : Y.Etale} {P' : EtaleProPresentation p J T'} {f : T ⟶ T'}
    (h : P.Hom P' f) (j : J) :
    P.toBaseChange j ≫ (etaleAffineBaseChange p).map (h.τ.app j) = f ≫ P'.toBaseChange j := by
  apply etaleAffineBaseChange_hom_ext
  change (P.toBaseChange j).left ≫ ((etaleAffineBaseChange p).map (h.τ.app j)).left ≫ _ =
    f.left ≫ (P'.toBaseChange j).left ≫ _
  rw [etaleAffineBaseChange_map_left_fst, ← Category.assoc]
  erw [P.toBaseChange_left_fst j, P'.toBaseChange_left_fst j]
  exact h.w j

/-- Naturality of `lanValueIso` in the presented object. -/
theorem lanValueIso_naturality {T T' : Y.Etale} {P : EtaleProPresentation p J T}
    {P' : EtaleProPresentation p J T'}
    {f : T ⟶ T'} (h : P.Hom P' f) (F' : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (etaleLanPullback p F').map f.op ≫ (P.lanValueIso F').hom =
      (P'.lanValueIso F').hom ≫ colim.map (Functor.whiskerRight (NatTrans.op h.τ) F') := by
  have H : (P'.lanValueIso F').inv ≫ (etaleLanPullback p F').map f.op =
      colim.map (Functor.whiskerRight (NatTrans.op h.τ) F') ≫ (P.lanValueIso F').inv := by
    apply colimit.hom_ext
    rintro ⟨j⟩
    rw [ι_lanValueIso_inv_assoc, colim_map, ι_colimMap_assoc, ι_lanValueIso_inv]
    have hn := ((etaleAffineBaseChange p).op.lanUnit.app F').naturality (h.τ.app j).op
    dsimp only [Functor.whiskerRight_app, NatTrans.op_app, Functor.comp_map] at hn ⊢
    rw [reassoc_of% hn]
    change _ ≫ (etaleLanPullback p F').map _ ≫ (etaleLanPullback p F').map _ = _ ≫
      (etaleLanPullback p F').map ((etaleAffineBaseChange p).op.map (h.τ.app j).op) ≫
        (etaleLanPullback p F').map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    exact congrArg Quiver.Hom.op (P.toBaseChange_comp_τ h j).symm
  calc (etaleLanPullback p F').map f.op ≫ (P.lanValueIso F').hom
      = (P'.lanValueIso F').hom ≫ ((P'.lanValueIso F').inv ≫ (etaleLanPullback p F').map f.op) ≫
          (P.lanValueIso F').hom := by simp
    _ = _ := by rw [H]; simp

/-- Naturality of `lanValueIso` in the presheaf. -/
theorem lanValueIso_naturality_right {F'₁ F'₂ : X.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : F'₁ ⟶ F'₂) :
    ((etaleAffineBaseChange p).op.lan.map α).app (op T) ≫ (P.lanValueIso F'₂).hom =
      (P.lanValueIso F'₁).hom ≫ colim.map (Functor.whiskerLeft P.D.op α) := by
  have H : (P.lanValueIso F'₁).inv ≫ ((etaleAffineBaseChange p).op.lan.map α).app (op T) =
      colim.map (Functor.whiskerLeft P.D.op α) ≫ (P.lanValueIso F'₂).inv := by
    apply colimit.hom_ext
    rintro ⟨j⟩
    rw [ι_lanValueIso_inv_assoc, colim_map, ι_colimMap_assoc, ι_lanValueIso_inv]
    have hn := NatTrans.congr_app ((etaleAffineBaseChange p).op.lanUnit.naturality α)
      (op (P.D.obj j))
    dsimp only [Functor.whiskerLeft_app, Functor.id_map, Functor.comp_map, NatTrans.comp_app]
      at hn ⊢
    rw [((etaleAffineBaseChange p).op.lan.map α).naturality]
    erw [← reassoc_of% hn]
    rfl
  calc ((etaleAffineBaseChange p).op.lan.map α).app (op T) ≫ (P.lanValueIso F'₂).hom
      = (P.lanValueIso F'₁).hom ≫ ((P.lanValueIso F'₁).inv ≫
          ((etaleAffineBaseChange p).op.lan.map α).app (op T)) ≫ (P.lanValueIso F'₂).hom := by
        simp
    _ = _ := by rw [H]; simp

end EtaleProPresentation

end ZInQ.Manuscript.RC.KatoSupport
