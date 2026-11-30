import ZInQKernel.Contrib.OneProof.KatoEtaleFiniteBaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisEquivariance
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisUncond
import ZInQKernel.Contrib.OneProof.KatoEtaleCycGalois

/-! # Galois equivariance of local restriction

For a finite étale Galois cover `C : EtaleGaloisCover π Γ` and a cartesian square
`IsPullback g' π' π g` with `g` arbitrary:

* `etaleLGCover` (L1): the base-changed Galois cover of `π'` with the same group, acting by
  `act' γ = (g' ≫ act γ, π')`; its graph map is an isomorphism because it is the base change of
  the graph map of `C` along `T' ×_T T' ⟶ X ×_Y X` (`etaleLG_graph_isPullback`) and coproducts of
  schemes are universal.
* `etaleLG_restriction_equivariant` (L2): the local restriction
  `etaleLGRes : RΓ(X, π^{-1} F) ⟶ RΓ(T', g'^* π^{-1} F) ⟶ RΓ(T', π'^{-1} g^* F)` intertwines
  `etaleGEqAct C γ` with `etaleGEqAct (etaleLGCover C hsq) γ` (no finiteness needed). Ingredients:
  the sheaf-level identity `etaleLG_unit_star` (sections), its transpose `etaleLG_unit_inverseImage`
  through `g'^* ⊣ g'_*`, derived base change in degree zero for the square
  `act' γ ≫ g' = g' ≫ act γ` (`etaleLG_derived_unit`), and Leray–restriction compatibility.
* `etaleLG_shapiroRes_equivariant` (L2, finite étale `π`, `π'`): under the Shapiro isomorphisms,
  `etaleLGShapiroRes : RΓ(Y, π_* π^{-1} F) ⟶ RΓ(T, π'_* π'^{-1} g^* F)` intertwines
  `RΓ(etaleGalSheafAct C γ F)` with `RΓ(etaleGalSheafAct (etaleLGCover C hsq) γ (g^* F))`;
  `etaleLG_shapiroRes_eq`: it is restriction along `g` followed by finite base change.
* `etaleLG_trace_augmentation` (L3): for surjective `π`, the trace of `π'` is the augmentation
  under `etaleGalDecompApp` of the base-changed cover.
* `etaleLGPadicCover`, `etaleLGPadic_restriction_equivariant`,
  `etaleLGPadic_shapiroRes_equivariant`, `etaleLGPadic_trace_augmentation` (L3): the instance at
  `g : Spec ℚ₂ ⟶ Spec ℤ[1/2]` for `katoTowCover n`, with `T'_n = Spec (ℚ₂ ⊗ 𝓞_{K_n}[1/2])`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Cover

variable {X Y T T' : Scheme.{u}} {π : X ⟶ Y} {g : T ⟶ Y} {π' : T' ⟶ T} {g' : T' ⟶ X}
  {Γ : Type} [Group Γ] [Finite Γ]

/-- The base-changed action `act' γ : T' ⟶ T'`, determined by `act' γ ≫ g' = g' ≫ act γ` and
`act' γ ≫ π' = π'`. -/
def etaleLGAct (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) : T' ⟶ T' :=
  hsq.lift (g' ≫ C.act γ) π' (by rw [Category.assoc, C.act_comp, hsq.w])

theorem etaleLGAct_fst (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) :
    etaleLGAct C hsq γ ≫ g' = g' ≫ C.act γ :=
  hsq.lift_fst _ _ _

theorem etaleLGAct_snd (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) :
    etaleLGAct C hsq γ ≫ π' = π' :=
  hsq.lift_snd _ _ _

/-- The map `T' ×_T T' ⟶ X ×_Y X` induced by the square. -/
def etaleLGPairMap (hsq : IsPullback g' π' π g) : pullback π' π' ⟶ pullback π π :=
  pullback.map π' π' π π g' g' g hsq.w.symm hsq.w.symm

/-- `T' ×_T T'` is the pullback of `X ×_Y X ⟶ X` (first projection) along `g'`. -/
theorem etaleLG_pair_isPullback (hsq : IsPullback g' π' π g) :
    IsPullback (etaleLGPairMap hsq) (pullback.fst π' π') (pullback.fst π π) g' := by
  have s := (IsPullback.of_hasPullback π' π').flip.paste_horiz hsq
  have e1 : pullback.snd π' π' ≫ g' = etaleLGPairMap hsq ≫ pullback.snd π π :=
    (pullback.lift_snd _ _ _).symm
  rw [e1, ← hsq.w] at s
  exact IsPullback.of_right s (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback π π).flip

/-- The graph `x ↦ (x, act γ x)` of `π`. -/
abbrev etaleLGGraph (C : EtaleGaloisCover π Γ) (γ : Γ) : X ⟶ pullback π π :=
  pullback.lift (𝟙 X) (C.act γ) (by rw [Category.id_comp, C.act_comp])

/-- The graph of the base-changed action. -/
abbrev etaleLGGraph' (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) :
    T' ⟶ pullback π' π' :=
  pullback.lift (𝟙 T') (etaleLGAct C hsq γ) (by rw [Category.id_comp, etaleLGAct_snd])

/-- The graph of `act' γ` is the base change of the graph of `act γ`. -/
theorem etaleLG_graph_isPullback (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g)
    (γ : Γ) : IsPullback (etaleLGGraph' C hsq γ) g' (etaleLGPairMap hsq) (etaleLGGraph C γ) := by
  have s := IsPullback.id_horiz g'
  have e1 : (𝟙 T' : T' ⟶ T') = etaleLGGraph' C hsq γ ≫ pullback.fst π' π' :=
    (pullback.lift_fst _ _ _).symm
  have e2 : (𝟙 X : X ⟶ X) = etaleLGGraph C γ ≫ pullback.fst π π := (pullback.lift_fst _ _ _).symm
  rw [e1, e2] at s
  refine IsPullback.of_right s ?_ (etaleLG_pair_isPullback hsq).flip
  apply pullback.hom_ext
  · simp only [Category.assoc, etaleLGPairMap, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, etaleLGPairMap, pullback.lift_snd, pullback.lift_snd_assoc,
      etaleLGAct_fst]

/-- **(L1) Base change of a Galois cover.** -/
def etaleLGCover (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) :
    EtaleGaloisCover π' Γ where
  act := etaleLGAct C hsq
  act_comp := etaleLGAct_snd C hsq
  act_one := hsq.hom_ext (by rw [etaleLGAct_fst, C.act_one]; simp) (by rw [etaleLGAct_snd]; simp)
  act_mul γ δ := hsq.hom_ext
    (by
      rw [etaleLGAct_fst, C.act_mul, Category.assoc, etaleLGAct_fst]
      exact ((reassoc_of% (etaleLGAct_fst C hsq δ)) (C.act γ)).symm)
    (by rw [etaleLGAct_snd, Category.assoc, etaleLGAct_snd, etaleLGAct_snd])
  graph_isIso := by
    have h := FinitaryPreExtensive.isIso_sigmaDesc_fst (fun γ => etaleLGGraph C γ)
      (etaleLGPairMap hsq) C.graph_isIso
    have key : (Sigma.desc fun γ : Γ => etaleLGGraph' C hsq γ) =
        (Sigma.mapIso fun γ => (etaleLG_graph_isPullback C hsq γ).isoPullback).hom ≫
          Sigma.desc (fun γ => pullback.fst (etaleLGPairMap hsq) (etaleLGGraph C γ)) := by
      refine Sigma.hom_ext _ _ (fun γ => ?_)
      simp
    change IsIso (Sigma.desc fun γ : Γ => etaleLGGraph' C hsq γ)
    rw [key]
    infer_instance

theorem etaleLGCover_act (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) :
    (etaleLGCover C hsq).act γ = etaleLGAct C hsq γ :=
  rfl

end Cover

section Equivariance

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- The composite `V ↦ V ×_{U'} U' ↦ (V ×_{U'} U' ⟶ U)` is continuous (local instance). -/
local instance etaleLGComposite_isContinuous {U' U : Scheme.{u}} (p : U' ⟶ U) [Etale p]
    (a : U' ⟶ U') :
    Functor.IsContinuous (etaleBaseChange a ⋙ etalePostcompose p)
      U'.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U'.smallEtaleTopology _

variable {X Y T T' : Scheme.{u}} {π : X ⟶ Y} {g : T ⟶ Y} {π' : T' ⟶ T} {g' : T' ⟶ X}
  [Etale π] [Etale π'] {Γ : Type} [Group Γ] [Finite Γ]

omit [Etale π'] in
/-- Restriction maps of an ordinary restriction. -/
theorem etaleLG_restriction_obj_map {S S' : Scheme.{u}} (j : S' ⟶ S) [Etale j]
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) {V V' : S'.Etaleᵒᵖ} (h : V ⟶ V') :
    ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G).obj.map h =
      G.obj.map ((etalePostcompose j).map h.unop).op := rfl

/-- The restriction map `π^{-1} F ⟶ (act γ)_* π^{-1} F` is natural in `F`. -/
theorem etaleLG_unit_naturality (C : EtaleGaloisCover π Γ) (γ : Γ) {F F' : EtaleAb Y}
    (φ : F ⟶ F') :
    etaleGEqUnit C γ F ≫ (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ) =
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ ≫ etaleGEqUnit C γ F' :=
  ((Functor.sheafPushforwardContinuousNatTrans (etaleGEqFst C γ) AddCommGrpCat.{u}
    X.smallEtaleTopology Y.smallEtaleTopology).naturality φ).symm

/-- The scheme-level identity behind `etaleLG_unit_star`. -/
theorem etaleLG_fst_star (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ)
    (V : X.Etale) :
    (etalePostcompose π').map ((etaleBaseChangeSquareIso (C.act γ) g' (etaleLGAct C hsq γ) g'
        (etaleLGAct_fst C hsq γ)).hom.app V) ≫
      (etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app
        ((etaleBaseChange (C.act γ)).obj V) ≫
      (etaleBaseChange g).map (etaleGEqFstApp C γ V) =
    etaleGEqFstApp (etaleLGCover C hsq) γ ((etaleBaseChange g').obj V) ≫
      (etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V := by
  have e1 := etaleSquareIso_hom_fst_fst (C.act γ) g' (etaleLGAct C hsq γ) g'
    (etaleLGAct_fst C hsq γ) V
  dsimp only [etaleSquareIso] at e1
  simp only [Iso.app_hom] at e1
  have h3 : ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app
        ((etaleBaseChange (C.act γ)).obj V)).left ≫
      pullback.fst ((etalePostcompose π).obj ((etaleBaseChange (C.act γ)).obj V)).hom g =
      pullback.fst ((etaleBaseChange (C.act γ)).obj V).hom g' :=
    IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste g π π' g' hsq.flip _)
  have h3' : ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V).left ≫
      pullback.fst ((etalePostcompose π).obj V).hom g = pullback.fst V.hom g' :=
    IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste g π π' g' hsq.flip _)
  have h2 : ((etaleBaseChange g).map (etaleGEqFstApp C γ V)).left ≫
      pullback.fst ((etalePostcompose π).obj V).hom g =
      pullback.fst ((etalePostcompose π).obj ((etaleBaseChange (C.act γ)).obj V)).hom g ≫
        (etaleGEqFstApp C γ V).left :=
    etaleFBC_bc_map_fst g _
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (((etaleBaseChangeSquareIso (C.act γ) g' (etaleLGAct C hsq γ) g'
        (etaleLGAct_fst C hsq γ)).hom.app V).left ≫
      ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app
        ((etaleBaseChange (C.act γ)).obj V)).left ≫
      ((etaleBaseChange g).map (etaleGEqFstApp C γ V)).left) ≫
        pullback.fst ((etalePostcompose π).obj V).hom g =
      ((etaleGEqFstApp (etaleLGCover C hsq) γ ((etaleBaseChange g').obj V)).left ≫
        ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V).left) ≫
        pullback.fst ((etalePostcompose π).obj V).hom g
    exact ((Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ h2))).trans (whisker_eq _ ((reassoc_of% h3) _)))).trans
      (e1.trans ((Category.assoc _ _ _).trans (whisker_eq _ h3')).symm)
  · exact (etaleFBC_baseChange_w g (A := (etalePostcompose π').obj ((etaleBaseChange
      (etaleLGAct C hsq γ)).obj ((etaleBaseChange g').obj V))) (V := (etalePostcompose π).obj V)
      _).trans (etaleFBC_baseChange_w g _).symm

/-- **Sheaf-level compatibility on the `T`-side.** Under `etaleFBCStar` and the composition
square of direct images for `act' γ ≫ g' = g' ≫ act γ`, the restriction `π^{-1} ⟶ (act γ)_* π^{-1}`
on `g_* M` corresponds to the restriction `π'^{-1} ⟶ (act' γ)_* π'^{-1}` on `M`. -/
theorem etaleLG_unit_star (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ)
    (M : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleGEqUnit C γ ((etaleDirectImage g AddCommGrpCat.{u}).obj M) ≫
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map ((etaleFBCStar π g π' g' hsq).hom.app M) ≫
      (etaleDirectImageSquare (C.act γ) g' (etaleLGAct C hsq γ) g' (etaleLGAct_fst C hsq γ)).app
        ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj M) =
    (etaleFBCStar π g π' g' hsq).hom.app M ≫
      (etaleDirectImage g' AddCommGrpCat.{u}).map (etaleGEqUnit (etaleLGCover C hsq) γ M) := by
  ext V x
  obtain ⟨V⟩ := V
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, etaleGEqUnit_app,
    etaleFBC_directImage_map_app, etaleFBC_directImage_obj_map, etaleFBCStar_hom_app,
    etaleDirectImageSquare_app_hom_app, etaleLG_restriction_obj_map, Quiver.Hom.unop_op]
  refine Eq.trans ?_ (Eq.trans (congrArg (fun f => (ConcreteCategory.hom (M.obj.map f.op)) x)
    (etaleLG_fst_star C hsq γ V)) ?_)
  · simp only [op_comp, Functor.map_comp]
    rfl
  · exact congrArg (fun φ => (ConcreteCategory.hom φ) x) (M.obj.map_comp
      ((etaleR1BaseChangePostcomposeIso g π π' g' hsq.flip).hom.app V).op
      (etaleGEqFstApp (etaleLGCover C hsq) γ ((etaleBaseChange g').obj V)).op)

/-- **Sheaf-level compatibility on `T'`.** Under the base-change map for the square
`act' γ ≫ g' = g' ≫ act γ` and `g'^* π^{-1} F ⟶ π'^{-1} g^* F`, the inverse image along `g'` of the
restriction `π^{-1} F ⟶ (act γ)_* π^{-1} F` is the restriction
`π'^{-1} g^* F ⟶ (act' γ)_* π'^{-1} g^* F`. -/
theorem etaleLG_unit_inverseImage (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g)
    (γ : Γ) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImage g').map (etaleGEqUnit C γ F) ≫
      (etaleBaseChangeMap (C.act γ) g' ((etaleLGCover C hsq).act γ) g' (etaleLGAct_fst C hsq γ)).app
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
      (etaleDirectImage ((etaleLGCover C hsq).act γ) AddCommGrpCat.{u}).map
        ((etaleFBCInverseImageMap π g π' g' hsq).app F) =
    (etaleFBCInverseImageMap π g π' g' hsq).app F ≫
      etaleGEqUnit (etaleLGCover C hsq) γ ((etaleInverseImage g).obj F) := by
  let A := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let b := etaleInverseImageAdjunction g
  let b' := etaleInverseImageAdjunction g'
  let e := etaleFBCInverseImageMap π g π' g' hsq
  let β := etaleFBCStar π g π' g' hsq
  let sq := etaleDirectImageSquare (C.act γ) g' ((etaleLGCover C hsq).act γ) g' (etaleLGAct_fst C hsq γ)
  have hη : etaleGEqUnit C γ F ≫ b'.unit.app ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).obj A) =
      b'.unit.app A ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map
        ((etaleInverseImage g').map (etaleGEqUnit C γ F)) :=
    b'.unit.naturality (etaleGEqUnit C γ F)
  have hBC : (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map (b'.unit.app A) ≫
      sq.app ((etaleInverseImage g').obj A) =
      b'.unit.app ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).obj A) ≫
        (etaleDirectImage g' AddCommGrpCat.{u}).map
          ((etaleBaseChangeMap (C.act γ) g' ((etaleLGCover C hsq).act γ) g'
            (etaleLGAct_fst C hsq γ)).app A) :=
    unit_mateEquiv_symm b' b' sq A
  have hsqn : (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map
        ((etaleDirectImage g' AddCommGrpCat.{u}).map (e.app F)) ≫
      sq.app ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)) =
      sq.app ((etaleInverseImage g').obj A) ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map
        ((etaleDirectImage ((etaleLGCover C hsq).act γ) AddCommGrpCat.{u}).map (e.app F)) :=
    sq.naturality (e.app F)
  have hmate : (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (b.unit.app F) ≫
      β.hom.app ((etaleInverseImage g).obj F) =
      b'.unit.app A ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map (e.app F) :=
    unit_mateEquiv_symm b b' β.hom F
  have hun := etaleLG_unit_naturality C γ (b.unit.app F)
  have hst : etaleGEqUnit C γ ((etaleDirectImage g AddCommGrpCat.{u}).obj
        ((etaleInverseImage g).obj F)) ≫
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).map (β.hom.app ((etaleInverseImage g).obj F)) ≫
      sq.app ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)) =
      β.hom.app ((etaleInverseImage g).obj F) ≫ (etaleDirectImage g' AddCommGrpCat.{u}).map
        (etaleGEqUnit (etaleLGCover C hsq) γ ((etaleInverseImage g).obj F)) :=
    etaleLG_unit_star C hsq γ ((etaleInverseImage g).obj F)
  apply (b'.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit]
  erw [Adjunction.homEquiv_unit]
  rw [Functor.map_comp, Functor.map_comp,
    Functor.map_comp, ← reassoc_of% hη, ← reassoc_of% hBC, ← hsqn, ← Functor.map_comp_assoc,
    ← hmate, Functor.map_comp, Category.assoc, reassoc_of% hun, hst, reassoc_of% hmate]

omit [Etale π] [Etale π'] in
/-- The square `act' γ ≫ g' = g' ≫ act γ` is cartesian (its vertical maps are isomorphisms). -/
theorem etaleLG_act_isPullback (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ) :
    IsPullback g' ((etaleLGCover C hsq).act γ) (C.act γ) g' := by
  have := etaleGEqAct_isIso C γ
  have := etaleGEqAct_isIso (etaleLGCover C hsq) γ
  exact IsPullback.of_vert_isIso ⟨(etaleLGAct_fst C hsq γ).symm⟩

/-- **Derived compatibility on `T'`.** The derived inverse image along `g'` of the map
`π^{-1} F[0] ⟶ R(act γ)_* π^{-1} F[0]`, followed by derived base change and `g'^* π^{-1} ⟶ π'^{-1} g^*`,
is `g'^* π^{-1} ⟶ π'^{-1} g^*` followed by the same map for the base-changed cover. -/
theorem etaleLG_derived_unit (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g) (γ : Γ)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImage g').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F)) ≫
      (etaleInverseImage g').rightDerivedFunctorPlus.map
        ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleDerivedBaseChange (C.act γ) g' ((etaleLGCover C hsq).act γ) g'
        (etaleLGAct_fst C hsq γ)).app (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleDirectImage ((etaleLGCover C hsq).act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T'
            ((etaleFBCInverseImageMap π g π' g' hsq).app F))) =
    ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T'
          ((etaleFBCInverseImageMap π g π' g' hsq).app F))) ≫
      DerivedCategory.Plus.Q.map (etaleGEqUnitComplex (etaleLGCover C hsq) γ
        ((etaleInverseImage g).obj F)) ≫
      (etaleDirectImage ((etaleLGCover C hsq).act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero T' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj
          ((etaleInverseImage g).obj F))) := by
  let A := (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F
  let A' := (etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)
  let e := (etaleFBCInverseImageMap π g π' g' hsq).app F
  let act' := (etaleLGCover C hsq).act γ
  have hD := etaleFBC_derivedBaseChange_degreeZero (C.act γ) g' act' g'
    (etaleLG_act_isPullback C hsq γ) A
  have hφ := etaleFBCInverseImageDegreeZero_naturality g' (etaleGEqUnit C γ F)
  have hu : DerivedCategory.Plus.Q.map ((etaleDirectImage act' AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap T' e)) ≫
      (etaleDirectImage act' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero T' A') =
      (etaleDirectImage act' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero T' ((etaleInverseImage g').obj A)) ≫
      (etaleDirectImage act' AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T' e)) :=
    (etaleDirectImage act' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
      (etaleSheafInDegreeZeroMap T' e)
  have hz : (etaleDirectImageDegreeZeroIso act' ((etaleInverseImage g').obj A)).inv ≫
      (etaleDirectImage act' AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap T' e) =
      etaleSheafInDegreeZeroMap T' ((etaleDirectImage act' AddCommGrpCat.{u}).map e) ≫
        (etaleDirectImageDegreeZeroIso act' A').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← etaleFBC_directImageDegreeZero_naturality,
      Category.assoc]
    erw [Iso.hom_inv_id, Category.comp_id]
  have hL := congrArg (fun t => DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T' t))
    (etaleLG_unit_inverseImage C hsq γ F)
  simp only [etaleFBC_sheafInDegreeZeroMap_comp, Functor.map_comp] at hL
  have hzQ := congrArg DerivedCategory.Plus.Q.map hz
  simp only [Functor.map_comp] at hzQ
  dsimp only [etaleGEqUnitComplex]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hD, reassoc_of% hφ, ← hu, reassoc_of% hzQ, reassoc_of% hL]

/-- Local restriction with Galois coefficients: `RΓ(X, π^{-1} F) ⟶ RΓ(T', g'^* π^{-1} F) ≅
RΓ(T', π'^{-1} g^* F)`, restriction along `g'` followed by `g'^* π^{-1} ⟶ π'^{-1} g^*`. -/
def etaleLGRes (hsq : IsPullback g' π' π g)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGamma X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ⟶
      (etaleGamma T').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero T' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj
          ((etaleInverseImage g).obj F)))) :=
  (etaleDerivedPullbackSections g').app (DerivedCategory.Plus.Q.obj
      (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
    (etaleGamma T').rightDerivedFunctorPlus.map
      ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T'
          ((etaleFBCInverseImageMap π g π' g' hsq).app F)))

/-- **(L2) Local restriction is Galois-equivariant.** For a Galois cover `C` of the étale `π` and
a cartesian square with `g` arbitrary, the restriction `RΓ(X, π^{-1} F) ⟶ RΓ(T', π'^{-1} g^* F)`
intertwines the action of `γ` for `C` with the action of `γ` for the base-changed cover. -/
theorem etaleLG_restriction_equivariant (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g)
    (γ : Γ) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleGEqAct C γ F ≫ etaleLGRes hsq F =
      etaleLGRes hsq F ≫ etaleGEqAct (etaleLGCover C hsq) γ ((etaleInverseImage g).obj F) := by
  let act' := (etaleLGCover C hsq).act γ
  have hLR := etaleLerayRestriction_app (C.act γ) g' act' g' (etaleLGAct_fst C hsq γ)
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
  have hLR' : (etaleLeray (C.act γ)).hom.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleDerivedPullbackSections g').app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) =
      (etaleDerivedPullbackSections g').app
          ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) ≫
        (etaleGamma T').rightDerivedFunctorPlus.map
          ((etaleDerivedBaseChange (C.act γ) g' act' g' (etaleLGAct_fst C hsq γ)).app
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) ≫
        (etaleLeray act').hom.app
          ((etaleInverseImage g').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) := by
    rw [← hLR, Iso.hom_inv_id_app_assoc]
  have hpb := etaleDerivedPullbackSections_naturality g'
    (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F) ≫
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
  have hL' := (etaleLeray act').hom.naturality
    ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
      DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T'
        ((etaleFBCInverseImageMap π g π' g' hsq).app F)))
  have hD := etaleLG_derived_unit C hsq γ F
  dsimp only [Functor.comp_map] at hL'
  show ((etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleGEqUnitComplex C γ F)) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleLeray (C.act γ)).hom.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) ≫
      ((etaleDerivedPullbackSections g').app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫ DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T' ((etaleFBCInverseImageMap π g π' g' hsq).app F)))) =
    ((etaleDerivedPullbackSections g').app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫ DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T' ((etaleFBCInverseImageMap π g π' g' hsq).app F)))) ≫
      ((etaleGamma T').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleGEqUnitComplex (etaleLGCover C hsq) γ ((etaleInverseImage g).obj F))) ≫
      (etaleGamma T').rightDerivedFunctorPlus.map
        ((etaleDirectImage act' AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero T' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)))) ≫
      (etaleLeray act').hom.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero T' ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F)))))
  have key1 := (eq_whisker hLR' ((etaleGamma T').rightDerivedFunctorPlus.map ((etaleFBCInverseImageDegreeZero g' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫ DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T' ((etaleFBCInverseImageMap π g π' g' hsq).app F))))).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ hL'.symm))))
  have key2 := (Category.assoc _ _ _).symm.trans
    ((eq_whisker ((etaleGamma X).rightDerivedFunctorPlus.map_comp _ _).symm _).trans hpb)
  have hD' := (eq_whisker ((etaleInverseImage g').rightDerivedFunctorPlus.map_comp _ _) _).trans
    ((Category.assoc _ _ _).trans hD)
  have key3 := (whisker_eq _ ((etaleGamma T').rightDerivedFunctorPlus.map_comp _ _).symm).trans
    (((etaleGamma T').rightDerivedFunctorPlus.map_comp _ _).symm.trans
      ((congrArg (etaleGamma T').rightDerivedFunctorPlus.map hD').trans
        (((etaleGamma T').rightDerivedFunctorPlus.map_comp _ _).trans
          (whisker_eq _ ((etaleGamma T').rightDerivedFunctorPlus.map_comp _ _)))))
  exact ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ (Category.assoc _ _ _).symm)))).trans
    ((whisker_eq _ (whisker_eq _ key1)).trans
    (((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    ((eq_whisker key2 _).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ (((whisker_eq _ (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans ((eq_whisker key3 _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))))).trans
    (Category.assoc _ _ _).symm)))))

variable [IsSeparated π] [IsSeparated π']

/-- The local Shapiro restriction `RΓ(Y, π_* π^{-1} F) ≅ RΓ(X, π^{-1} F) ⟶ RΓ(T', π'^{-1} g^* F) ≅
RΓ(T, π'_* π'^{-1} g^* F)` for finite étale `π`, `π'`. -/
def etaleLGShapiroRes (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage π AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) ⟶
      (etaleGamma T).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero T ((etaleDirectImage π' AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F))))) :=
  (etaleR1Shapiro π (etaleFBC_preservesEpi π hπ)
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv ≫
    etaleLGRes hsq F ≫
    (etaleR1Shapiro π' (etaleFBC_preservesEpi π' hπ')
      ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj ((etaleInverseImage g).obj F))).hom

/-- **(L2) The local Shapiro square is `Γ`-equivariant.** Under the Shapiro isomorphisms for
`π` and `π'`, local restriction intertwines the action of `γ` on `π_* π^{-1} F`
(`etaleGalSheafAct C γ F`) with the action of `γ` on `π'_* π'^{-1} g^* F` for the base-changed
cover. -/
theorem etaleLG_shapiroRes_equivariant (C : EtaleGaloisCover π Γ) (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π')) (γ : Γ)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y (etaleGalSheafAct C γ F))) ≫
      etaleLGShapiroRes hsq hπ hπ' F =
    etaleLGShapiroRes hsq hπ hπ' F ≫
      (etaleGamma T).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap T (etaleGalSheafAct (etaleLGCover C hsq) γ
          ((etaleInverseImage g).obj F)))) := by
  have hS1 : (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y (etaleGalSheafAct C γ F))) ≫
      (etaleR1Shapiro π (etaleFBC_preservesEpi π hπ)
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv =
      (etaleR1Shapiro π (etaleFBC_preservesEpi π hπ)
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv ≫ etaleGEqAct C γ F := by
    rw [etaleGEqAct_eq C (etaleFBC_preservesEpi π hπ) γ F, Iso.inv_hom_id_assoc]
  have hS' := etaleGEqAct_shapiro (etaleLGCover C hsq) (etaleFBC_preservesEpi π' hπ') γ
    ((etaleInverseImage g).obj F)
  have hL := etaleLG_restriction_equivariant C hsq γ F
  dsimp only [etaleLGShapiroRes]
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker hS1 _).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker hL _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ hS'))))).trans
    ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))))

/-- **Local Shapiro restriction via finite base change.** The map `etaleLGShapiroRes` is
restriction along `g` on `π_* π^{-1} F` followed by finite base change
`g^* π_* π^{-1} F ≅ π'_* g'^* π^{-1} F ⟶ π'_* π'^{-1} g^* F`. -/
theorem etaleLG_shapiroRes_eq (hsq : IsPullback g' π' π g) (hπ : IsIso (etaleR1ShriekToStar π))
    (hπ' : IsIso (etaleR1ShriekToStar π')) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLGShapiroRes hsq hπ hπ' F =
      (etaleDerivedPullbackSections g).app (DerivedCategory.Plus.Q.obj
          (etaleSheafInDegreeZero Y ((etaleDirectImage π AddCommGrpCat.{u}).obj
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) ≫
        (etaleGamma T).rightDerivedFunctorPlus.map
          ((etaleFBCInverseImageDegreeZero g ((etaleDirectImage π AddCommGrpCat.{u}).obj
              ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).hom ≫
            DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
              ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
                  ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
                (etaleDirectImage π' AddCommGrpCat.{u}).map
                  ((etaleFBCInverseImageMap π g π' g' hsq).app F)))) := by
  have hB5 := etaleFBC_localShapiro π g π' g' hsq hπ hπ'
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)
  have hN := etaleFBC_shapiro_naturality π' (etaleFBC_preservesEpi π' hπ')
    ((etaleFBCInverseImageMap π g π' g' hsq).app F)
  refine Eq.trans ?_ (Eq.trans (eq_whisker hB5 ((etaleGamma T).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T ((etaleDirectImage π' AddCommGrpCat.{u}).map
      ((etaleFBCInverseImageMap π g π' g' hsq).app F)))))) ?_)
  · dsimp only [etaleLGShapiroRes, etaleLGRes]
    exact (whisker_eq _ ((eq_whisker (whisker_eq _ ((etaleGamma T').rightDerivedFunctorPlus.map_comp
      _ _)) _).trans ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
        (whisker_eq _ hN.symm)))))).trans
      ((whisker_eq _ ((whisker_eq _ (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm)
  · simp only [etaleFBC_sheafInDegreeZeroMap_comp, Functor.map_comp, Category.assoc]

end Equivariance

section Augmentation

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleLGHasFiniteBiproducts (S : Scheme.{u}) :
    HasFiniteBiproducts (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {X Y T T' : Scheme.{u}} {π : X ⟶ Y} {g : T ⟶ Y} {π' : T' ⟶ T} {g' : T' ⟶ X}
  [Etale π'] [IsSeparated π'] {Γ : Type} [Group Γ] [Finite Γ]

/-- **(L3) Corestriction is the augmentation for the base-changed cover.** If `π` is surjective,
under the decomposition `π'^{-1} π'_* π'^{-1} F ≅ ⨁_Γ π'^{-1} F` of the base-changed cover, the
trace of `π'` (the sheaf map underlying corestriction) is the sum map. -/
theorem etaleLG_trace_augmentation [Surjective π] (C : EtaleGaloisCover π Γ)
    (hsq : IsPullback g' π' π g) (hπ' : IsIso (etaleR1ShriekToStar π'))
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleGalDecompApp (etaleLGCover C hsq) F).hom ≫
        biproduct.desc (fun _ : Γ => 𝟙 ((etaleOrdinaryRestriction π' AddCommGrpCat.{u}).obj F)) =
      (etaleOrdinaryRestriction π' AddCommGrpCat.{u}).map ((etaleR1Trace π' hπ').app F) := by
  have : Surjective π' := MorphismProperty.of_isPullback (P := @Surjective) hsq ‹_›
  exact etaleGU_trace_augmentation (etaleLGCover C hsq) F

section Padic

open NumberField TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra etaleInverseImageDerivedCategory
  etaleInverseImageDerivedAb

/-- `Spec` of an étale algebra map is étale (local instance). -/
local instance etaleLGSpecMapEtale {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `ℤ[1/2] ⟶ ℚ_[2]`, as an algebra (local instance). -/
local instance etaleLGPadicAlgebra : Algebra (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2] :=
  (IsLocalization.Away.lift (2 : 𝓞 ℚ) etaleFBCPadic_isUnit_two).toAlgebra

variable (n : ℕ)

/-- `T'_n = Spec (ℚ₂ ⊗ 𝓞_{K_n}[1/2])`. -/
abbrev etaleLGPadicT : Scheme :=
  Spec (CommRingCat.of (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))

/-- `π'_n : T'_n ⟶ Spec ℚ₂`. -/
abbrev etaleLGPadicPi : etaleLGPadicT n ⟶ Spec (CommRingCat.of ℚ_[2]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ_[2]
    (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n)))))

/-- The cartesian square over `g : Spec ℚ₂ ⟶ Spec ℤ[1/2]` for the cyclotomic layer `n`. -/
theorem etaleLGPadic_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 (Kn n)))
        (ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))))
      (etaleLGPadicPi n) (katoTowPi n)
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2]))) :=
  etaleFBC_affine_isPullback _ _ _

/-- **(L3) The local Galois cover at `2`**: `π'_n` with the action of `Gal(K_n/ℚ)` base-changed
from `katoTowCover n`. -/
def etaleLGPadicCover : EtaleGaloisCover (etaleLGPadicPi n) (katoTowG n) :=
  etaleLGCover (katoTowCover n) (etaleLGPadic_isPullback n)

/-- **(L3) Local restriction at `2` is Galois-equivariant.** -/
theorem etaleLGPadic_restriction_equivariant (γ : katoTowG n)
    (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    etaleGEqAct (katoTowCover n) γ F ≫ etaleLGRes (etaleLGPadic_isPullback n) F =
      etaleLGRes (etaleLGPadic_isPullback n) F ≫
        etaleGEqAct (etaleLGPadicCover n) γ ((etaleInverseImage (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F) :=
  etaleLG_restriction_equivariant _ _ γ F

/-- **(L3) The local Shapiro square at `2` is `Gal(K_n/ℚ)`-equivariant.** -/
theorem etaleLGPadic_shapiroRes_equivariant (γ : katoTowG n)
    (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY (etaleGalSheafAct (katoTowCover n) γ F))) ≫
      etaleLGShapiroRes (etaleLGPadic_isPullback n)
        (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
          (S := Localization.Away (2 : 𝓞 (Kn n))))
        (katoC2ShriekToStar_isIso (R := ℚ_[2])
          (S := ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n)))) F =
    etaleLGShapiroRes (etaleLGPadic_isPullback n)
        (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
          (S := Localization.Away (2 : 𝓞 (Kn n))))
        (katoC2ShriekToStar_isIso (R := ℚ_[2])
          (S := ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n)))) F ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          (etaleGalSheafAct (etaleLGPadicCover n) γ ((etaleInverseImage (Spec.map
            (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)))) :=
  etaleLG_shapiroRes_equivariant _ _ _ _ γ F

/-- **(L3) At `2`, corestriction is the augmentation**: under the decomposition for the local
cover, the trace of `π'_n` is the sum map. -/
theorem etaleLGPadic_trace_augmentation
    (F : Sheaf (Spec (CommRingCat.of ℚ_[2])).smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleGalDecompApp (etaleLGPadicCover n) F).hom ≫
        biproduct.desc (fun _ : katoTowG n =>
          𝟙 ((etaleOrdinaryRestriction (etaleLGPadicPi n) AddCommGrpCat.{0}).obj F)) =
      (etaleOrdinaryRestriction (etaleLGPadicPi n) AddCommGrpCat.{0}).map
        ((etaleR1Trace (etaleLGPadicPi n) (katoC2ShriekToStar_isIso (R := ℚ_[2])
          (S := ℚ_[2] ⊗[Localization.Away (2 : 𝓞 ℚ)] Localization.Away (2 : 𝓞 (Kn n))))).app F) :=
  etaleLG_trace_augmentation (katoTowCover n) (etaleLGPadic_isPullback n) _ F

end Padic

end Augmentation

end ZInQ.Manuscript.RC.KatoSupport
