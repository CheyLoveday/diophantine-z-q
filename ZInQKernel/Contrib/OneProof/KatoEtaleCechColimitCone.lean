module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs

/-! Sections of the étale inverse image over the limit of a cofiltered system of affine étale
`X`-schemes (Stacks 03Q6, step (2)), in a form not requiring the stages to be spectra: for an
affine étale `Y`-scheme `T = lim Eₖ` with `Eₖ` affine étale over `X`, the canonical maps
`F(Eₖ) → (p^*F)(Eₖ ×_X Y) → (p^*F)(T)` exhibit `(p^*F)(T)` as the colimit of the `F(Eₖ)`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X}

/-- The map `T ⟶ A ×_X Y` induced by a map of underlying schemes `T ⟶ A` over `X`. -/
def cechColim_toBC {T : Y.Etale} {A : X.Etale} (π : T.left ⟶ A.left)
    (w : π ≫ A.hom = T.hom ≫ p) : T ⟶ (etaleBaseChange p).obj A :=
  MorphismProperty.Over.homMk (pullback.lift π T.hom w) (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem cechColim_toBC_left_fst {T : Y.Etale} {A : X.Etale} (π : T.left ⟶ A.left)
    (w : π ≫ A.hom = T.hom ≫ p) : (cechColim_toBC π w).left ≫ pullback.fst _ _ = π :=
  pullback.lift_fst _ _ _

theorem cechColim_toBC_congr {T : Y.Etale} {A : X.Etale} {π π' : T.left ⟶ A.left}
    (w : π ≫ A.hom = T.hom ≫ p) (w' : π' ≫ A.hom = T.hom ≫ p) (h : π = π') :
    cechColim_toBC π w = cechColim_toBC π' w' := by
  subst h; rfl

theorem cechColim_bc_hom_ext {T : Y.Etale} {A : X.Etale} {a b : T ⟶ (etaleBaseChange p).obj A}
    (h : a.left ≫ pullback.fst _ _ = b.left ≫ pullback.fst _ _) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext h
  exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm

@[reassoc (attr := simp)]
theorem cechColim_bc_map_left_fst {A B : X.Etale} (g : A ⟶ B) :
    ((etaleBaseChange p).map g).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g.left :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_toBC_comp {T : Y.Etale} {A B : X.Etale} (π : T.left ⟶ A.left)
    (w : π ≫ A.hom = T.hom ≫ p) (g : A ⟶ B) :
    cechColim_toBC π w ≫ (etaleBaseChange p).map g = cechColim_toBC (π ≫ g.left)
      (by rw [Category.assoc, MorphismProperty.Over.w g]; exact w) := by
  apply cechColim_bc_hom_ext
  change pullback.lift π T.hom w ≫ ((etaleBaseChange p).map g).left ≫ pullback.fst B.hom p =
    pullback.lift (π ≫ g.left) T.hom _ ≫ pullback.fst B.hom p
  exact (congrArg (pullback.lift π T.hom w ≫ ·) (cechColim_bc_map_left_fst g)).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm)

/-- The adjunction unit `F(A) ⟶ (p^*F)(A ×_X Y)`. -/
abbrev cechColim_unit (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (A : X.Etale) :
    F.obj.obj (op A) ⟶ ((etaleInverseImage p).obj F).obj.obj (op ((etaleBaseChange p).obj A)) :=
  ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).app (op A)

theorem cechColim_unit_naturality (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {A B : X.Etale} (g : B ⟶ A) :
    F.obj.map g.op ≫ cechColim_unit (p := p) F B =
      cechColim_unit F A ≫ ((etaleInverseImage p).obj F).obj.map ((etaleBaseChange p).map g).op :=
  ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).naturality g.op

set_option backward.isDefEq.respectTransparency false in
/-- The cocone of canonical maps `F(Eₖ) ⟶ (p^*F)(T)`. -/
def cechColim_cocone (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {K : Type*}
    [Category K] (E : K ⥤ X.Etale) (T : Y.Etale)
    (π : (Functor.const K).obj T.left ⟶ E ⋙ Scheme.Etale.forget X ⋙ Over.forget X)
    (w : ∀ k, π.app k ≫ (E.obj k).hom = T.hom ≫ p) : Cocone (E.op ⋙ F.obj) where
  pt := ((etaleInverseImage p).obj F).obj.obj (op T)
  ι :=
    { app k := cechColim_unit F (E.obj k.unop) ≫
        ((etaleInverseImage p).obj F).obj.map (cechColim_toBC (π.app k.unop) (w k.unop)).op
      naturality k k' f := by
        dsimp
        rw [Category.comp_id, ← Category.assoc, cechColim_unit_naturality, Category.assoc,
          ← Functor.map_comp, ← op_comp]
        erw [cechColim_toBC_comp]
        congr 3
        apply cechColim_toBC_congr
        have := π.naturality f.unop
        simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map,
          Category.id_comp, Functor.comp_map] at this
        exact this.symm }

/-- Lift a diagram of affine étale `X`-schemes to the affine étale site. -/
def cechColim_liftD {K : Type*} [Category K] (E : K ⥤ X.Etale) [∀ k, IsAffine (E.obj k).left] :
    K ⥤ X.AffineEtale where
  obj k := etaleAffineModel (E.obj k)
  map {k k'} f := (Scheme.AffineEtale.Spec X).preimage
    ((etaleAffineModelIso (E.obj k)).hom ≫ E.map f ≫ (etaleAffineModelIso (E.obj k')).inv)
  map_id k := (Scheme.AffineEtale.Spec X).map_injective (by simp)
  map_comp f g := (Scheme.AffineEtale.Spec X).map_injective (by simp)

/-- The lift is isomorphic to the original diagram. -/
def cechColim_liftIso {K : Type*} [Category K] (E : K ⥤ X.Etale) [∀ k, IsAffine (E.obj k).left] :
    cechColim_liftD E ⋙ Scheme.AffineEtale.Spec X ≅ E :=
  NatIso.ofComponents (fun k => etaleAffineModelIso (E.obj k)) (by
    intro k k' f
    simp [cechColim_liftD])

/-- A limit cone of affine étale `X`-schemes gives a presentation. -/
def cechColim_presentation {K : Type u} [SmallCategory K] [IsCofiltered K] (E : K ⥤ X.Etale)
    [∀ k, IsAffine (E.obj k).left] (T : Y.Etale)
    (π : (Functor.const K).obj T.left ⟶ E ⋙ Scheme.Etale.forget X ⋙ Over.forget X)
    (hπ : IsLimit (Cone.mk _ π)) (w : ∀ k, π.app k ≫ (E.obj k).hom = T.hom ≫ p) :
    EtaleProPresentation p K T where
  D := cechColim_liftD E
  π := π ≫ Functor.whiskerRight (cechColim_liftIso E).inv (Scheme.Etale.forget X ⋙ Over.forget X)
  isLimit := (IsLimit.postcomposeHomEquiv
    (Functor.isoWhiskerRight (cechColim_liftIso E).symm (Scheme.Etale.forget X ⋙ Over.forget X))
      (Cone.mk _ π)).symm hπ
  w k := by
    have h := MorphismProperty.Over.w ((cechColim_liftIso E).inv.app k)
    exact (Category.assoc _ _ _).trans ((congrArg (π.app k ≫ ·) h).trans (w k))

/-- Stacks 03Q6 (2) for limits of affine étale `X`-schemes: the canonical cocone is a colimit. -/
def cechColim_isColimit {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {K : Type u} [SmallCategory K] [IsCofiltered K] (E : K ⥤ X.Etale)
    [∀ k, IsAffine (E.obj k).left] (T : Y.Etale) [IsAffine T.left]
    (π : (Functor.const K).obj T.left ⟶ E ⋙ Scheme.Etale.forget X ⋙ Over.forget X)
    (hπ : IsLimit (Cone.mk _ π)) (w : ∀ k, π.app k ≫ (E.obj k).hom = T.hom ≫ p) :
    IsColimit (cechColim_cocone F E T π w) := by
  let P := cechColim_presentation E T π hπ w
  let e := cechColim_liftIso E
  let α : P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj ≅ E.op ⋙ F.obj :=
    Functor.isoWhiskerRight (NatIso.op e.symm) F.obj
  let c1 : Cocone (P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj) :=
    Cocone.mk (((etaleInverseImage p).obj F).obj.obj (op T))
      ((colimit.cocone _).ι ≫ (Functor.const _).map (etaleInverseImageSectionsIso PY F T P).inv)
  let h1 : IsColimit c1 := (colimit.isColimit (P.D.op ⋙ ((etaleAffineRestrict X).obj F).obj)).ofIsoColimit
    (Cocone.ext (etaleInverseImageSectionsIso PY F T P).symm (fun _ => rfl))
  refine (IsColimit.precomposeHomEquiv α _).1 (h1.ofIsoColimit (Cocone.ext (Iso.refl _) ?_))
  intro k
  dsimp [c1, α, cechColim_cocone]
  rw [Category.comp_id, ι_etaleInverseImageSectionsIso_inv]
  change _ = F.obj.map (e.inv.app k.unop).op ≫ cechColim_unit F (E.obj k.unop) ≫
      ((etaleInverseImage p).obj F).obj.map (cechColim_toBC (π.app k.unop) (w k.unop)).op
  rw [← Category.assoc, cechColim_unit_naturality, Category.assoc, ← Functor.map_comp, ← op_comp]
  erw [cechColim_toBC_comp]
  rfl

end ZInQ.Manuscript.RC.KatoSupport
