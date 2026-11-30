import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisCover

/-! # The induced sheaf of a finite étale Galois cover

For a Galois cover `π : U' ⟶ U` with group `Γ` (`EtaleGaloisCover π Γ`):

* `etaleGalDecomp`: `π^{-1} π_* π^{-1} F ≅ ⨁_{γ ∈ Γ} π^{-1} F`, naturally in `F`.
* `etaleGalSheafAct`: the action of `Γ` on `π_* π^{-1} F` through `1 ×_U act γ`; it is a right
  action on sections (`etaleGalSheafAct_mul`).
* `etaleGalDecomp_equivariant`: under the decomposition, `π^{-1}` of the action of `δ` is the
  permutation of summands whose `γ`-th component is the `(δ * γ)`-th projection.
* `etaleGal_restriction_faithful`: for surjective `π`, `π^{-1}` is faithful.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleR1HasPullbacksAlong etaleR1IsStableUnderBaseChangeAlong
  etaleR1IsStableUnderComposition etaleR1HasFiniteBiproducts

section Restriction

/-- Postcomposition along a composite is the composite of postcompositions. -/
def etaleGalPostcomposeComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g] :
    etalePostcompose (f ≫ g) ≅ etalePostcompose f ⋙ etalePostcompose g :=
  MorphismProperty.Over.mapComp ⊤ ‹Etale f› ‹Etale g›

theorem etaleGalPostcomposeComp_hom_app_left {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale f] [Etale g] (V : X.Etale) :
    ((etaleGalPostcomposeComp f g).hom.app V).left = 𝟙 V.left :=
  rfl

/-- Ordinary restriction along a composite of étale maps is the composite of the
restrictions. -/
def etaleGalRestrictionComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Etale g] :
    etaleOrdinaryRestriction g AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction f AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction (f ≫ g) AddCommGrpCat.{u} :=
  Functor.sheafPushforwardContinuousComp' (etaleGalPostcomposeComp f g).symm _ _ _ _

/-- Sections of a restriction: restriction maps are those of the original sheaf. -/
theorem etaleGalRestriction_obj_map {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] (G : EtaleAb Y)
    {V W : X.Etale} (a : V ⟶ W) :
    ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).obj G).obj.map a.op =
      G.obj.map ((etalePostcompose j).map a).op :=
  rfl

/-- Sections of the restriction of a map of sheaves. -/
theorem etaleGalRestriction_map_app {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] {G G' : EtaleAb Y}
    (θ : G ⟶ G') (V : X.Etale) :
    ((etaleOrdinaryRestriction j AddCommGrpCat.{u}).map θ).hom.app (op V) =
      θ.hom.app (op ((etalePostcompose j).obj V)) :=
  rfl

theorem etaleGalRestrictionComp_hom_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f]
    [Etale g] (G : EtaleAb Z) (V : X.Etale) :
    ((etaleGalRestrictionComp f g).hom.app G).hom.app (op V) =
      G.obj.map ((etaleGalPostcomposeComp f g).hom.app V).op :=
  rfl

/-- Equal étale maps give isomorphic postcomposition functors (identity on schemes). -/
def etaleGalPostcomposeCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g) :
    etalePostcompose f ≅ etalePostcompose g :=
  NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl V.left) (by
    change 𝟙 V.left ≫ V.hom ≫ g = V.hom ≫ f
    rw [h, Category.id_comp])) (by
    intro V W a
    apply MorphismProperty.Over.Hom.ext
    change a.left ≫ 𝟙 W.left = 𝟙 V.left ≫ a.left
    rw [Category.comp_id, Category.id_comp])

/-- Equal étale maps give isomorphic ordinary restrictions. -/
def etaleGalRestrictionCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g) :
    etaleOrdinaryRestriction f AddCommGrpCat.{u} ≅ etaleOrdinaryRestriction g AddCommGrpCat.{u} :=
  Functor.sheafPushforwardContinuousIso (etaleGalPostcomposeCongr h) _ _ _

theorem etaleGalPostcomposeCongr_inv_app_left {X Y : Scheme.{u}} {f g : X ⟶ Y} [Etale f]
    [Etale g] (h : f = g) (V : X.Etale) :
    ((etaleGalPostcomposeCongr h).inv.app V).left = 𝟙 V.left :=
  rfl

theorem etaleGalRestrictionCongr_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} [Etale f] [Etale g]
    (h : f = g) (G : EtaleAb Y) (V : X.Etale) :
    ((etaleGalRestrictionCongr h).hom.app G).hom.app (op V) =
      G.obj.map ((etaleGalPostcomposeCongr h).inv.app V).op :=
  rfl

end Restriction

/-- The biproduct of `|Γ|` copies of a sheaf, as a functor. -/
def etaleGalBiprodFunctor (Γ : Type) [Finite Γ] (X : Scheme.{u}) : EtaleAb X ⥤ EtaleAb X where
  obj H := ⨁ fun _ : Γ => H
  map φ := biproduct.map fun _ => φ
  map_id H := by
    apply biproduct.hom_ext
    intro i
    simp
  map_comp φ ψ := by
    apply biproduct.hom_ext
    intro i
    simp

/-- Sections of the restriction of a direct image along a section. -/
theorem etaleGalSection_restriction_app {V' V : Scheme.{u}} (p : V' ⟶ V) (s : V ⟶ V') [Etale s]
    (hs : s ≫ p = 𝟙 V) (H : EtaleAb V') (W : V.Etale) :
    ((etaleR1SectionRestriction p s hs).app H).hom.app (op W) =
      H.obj.map (etaleR1SectionArrow p s hs W).op :=
  rfl

section Galois

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]
  (C : EtaleGaloisCover π Γ)

variable (π) in
/-- The composite `W ↦ W ×_U U'` is continuous (local instance). -/
local instance etaleGalComposite_isContinuous :
    Functor.IsContinuous (etaleBaseChange π ⋙ etalePostcompose π)
      U.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U'.smallEtaleTopology _

variable (π) in
/-- The composite `V ↦ V ×_U U'` on étale `U'`-schemes is continuous (local instance). -/
local instance etaleGalTriple_isContinuous :
    Functor.IsContinuous (etalePostcompose π ⋙ etaleBaseChange π ⋙ etalePostcompose π)
      U'.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U.smallEtaleTopology _

/-- The graph section `x ↦ (x, γ x)` of the first projection `U' ×_U U' ⟶ U'`. -/
def etaleGalSection (γ : Γ) : U' ⟶ pullback π π :=
  pullback.lift (𝟙 U') (C.act γ) (by rw [Category.id_comp, C.act_comp])

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalSection_fst (γ : Γ) : etaleGalSection C γ ≫ pullback.fst π π = 𝟙 U' :=
  pullback.lift_fst _ _ _

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalSection_snd (γ : Γ) : etaleGalSection C γ ≫ pullback.snd π π = C.act γ :=
  pullback.lift_snd _ _ _

omit [Etale π] in
theorem etaleGalSection_isIso : IsIso (Sigma.desc (etaleGalSection C)) :=
  C.graph_isIso

/-- The graph sections are open immersions: they are the coproduct inclusions. -/
instance etaleGalSection_isOpenImmersion (γ : Γ) : IsOpenImmersion (etaleGalSection C γ) := by
  have etaleGalGraphIso := etaleGalSection_isIso C
  rw [← Sigma.ι_comp_desc (etaleGalSection C) γ]
  infer_instance

/-- The graph sections are étale. -/
instance etaleGalSection_etale (γ : Γ) : Etale (etaleGalSection C γ) := by
  infer_instance

omit [Etale π] in
theorem etaleGalSection_cover (x : (pullback π π : Scheme.{u})) :
    ∃ γ y, etaleGalSection C γ y = x := by
  have etaleGalGraphIso := etaleGalSection_isIso C
  obtain ⟨i, y, hy⟩ :=
    (sigmaOpenCover (fun _ : Γ => U')).exists_eq ((inv (Sigma.desc (etaleGalSection C))) x)
  change Γ at i
  change U' at y
  change (Sigma.ι (fun _ : Γ => U') i) y = (inv (Sigma.desc (etaleGalSection C))) x at hy
  refine ⟨i, y, ?_⟩
  rw [← Sigma.ι_comp_desc (etaleGalSection C) i, Scheme.Hom.comp_apply, hy,
    ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

omit [Etale π] in
theorem etaleGalSection_disjoint (i j : Γ) (a b : U')
    (h : etaleGalSection C i a = etaleGalSection C j b) : i = j := by
  have etaleGalGraphIso := etaleGalSection_isIso C
  have hinj := congrArg (inv (Sigma.desc (etaleGalSection C))) h
  rw [← Sigma.ι_comp_desc (etaleGalSection C) i, ← Sigma.ι_comp_desc (etaleGalSection C) j]
    at hinj
  simp only [← Scheme.Hom.comp_apply, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id] at hinj
  exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : Γ => U') i j a b).mp hinj)

omit [Etale π] in
variable (π) in
/-- The cartesian square `U' ×_U U' ⟶ U'` (second projection), `U' ×_U U' ⟶ U'` (first
projection), `π`, `π`. -/
theorem etaleGal_isPullback :
    IsPullback (pullback.snd π π) (pullback.fst π π) π π :=
  (IsPullback.of_hasPullback π π).flip

variable (π) in
/-- Base change for the square of `etaleGal_isPullback`: `π^{-1} π_* ≅ snd^{-1} fst_*`. -/
def etaleGalBaseChange :
    etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction (pullback.snd π π) AddCommGrpCat.{u} ⋙
        etaleDirectImage (pullback.fst π π) AddCommGrpCat.{u} :=
  etaleR1DirectImageBaseChange π π (pullback.snd π π) (pullback.fst π π) (etaleGal_isPullback π)

theorem etaleGalBaseChange_hom_app (G : EtaleAb U') (V : U'.Etale) :
    ((etaleGalBaseChange π).hom.app G).hom.app (op V) =
      G.obj.map ((etaleR1BaseChangePostcomposeIso π π (pullback.snd π π) (pullback.fst π π)
          (etaleGal_isPullback π)).hom.app V).op ≫
        G.obj.map ((Iso.refl (etaleBaseChange (pullback.fst π π) ⋙
          etalePostcompose (pullback.snd π π))).hom.app V).op :=
  rfl

theorem etaleGalBaseChange_iso_app_left (V : U'.Etale) :
    ((etaleR1BaseChangePostcomposeIso π π (pullback.snd π π) (pullback.fst π π)
        (etaleGal_isPullback π)).hom.app V).left =
      (etaleR1_isPullback_paste π π (pullback.snd π π) (pullback.fst π π)
        (etaleGal_isPullback π) V.hom).isoPullback.hom :=
  rfl

/-- The restriction of `snd^{-1} π^{-1} F` along the graph section `γ` is `π^{-1} F`, since
`etaleGalSection C γ ≫ snd ≫ π = act γ ≫ π = π`. -/
def etaleGalSheetIso (γ : Γ) :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙
        etaleOrdinaryRestriction (pullback.snd π π) AddCommGrpCat.{u} ⋙
          etaleOrdinaryRestriction (etaleGalSection C γ) AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction π AddCommGrpCat.{u} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleGalRestrictionComp (pullback.snd π π) π)
      (etaleOrdinaryRestriction (etaleGalSection C γ) AddCommGrpCat.{u}) ≪≫
    etaleGalRestrictionComp (etaleGalSection C γ) (pullback.snd π π ≫ π) ≪≫
    etaleGalRestrictionCongr (by rw [etaleGalSection_snd_assoc, C.act_comp])

/-- The identity of `V` viewed as a map `V ⟶ V` over `U` from the structure map `h ≫ π` to
`((h ≫ σ γ) ≫ snd) ≫ π`. -/
def etaleGalSheetHom (γ : Γ) (V : U'.Etale) :
    (etalePostcompose π).obj V ⟶ (etalePostcompose π).obj ((etalePostcompose (pullback.snd π π)).obj
      ((etalePostcompose (etaleGalSection C γ)).obj V)) :=
  MorphismProperty.Over.homMk (𝟙 V.left) (by
    change 𝟙 V.left ≫ ((V.hom ≫ etaleGalSection C γ) ≫ pullback.snd π π) ≫ π = V.hom ≫ π
    rw [Category.id_comp, Category.assoc, Category.assoc, etaleGalSection_snd_assoc, C.act_comp])
    trivial

theorem etaleGalSheetIso_hom_app (γ : Γ) (F : EtaleAb U) (V : U'.Etale) :
    ((etaleGalSheetIso C γ).hom.app F).hom.app (op V) = F.obj.map (etaleGalSheetHom C γ V).op := by
  simp only [etaleGalSheetIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, etaleGalRestriction_map_app,
    etaleGalRestrictionComp_hom_app, etaleGalRestrictionCongr_hom_app, Category.id_comp]
  have key : etaleGalSheetHom C γ V =
      (etaleGalPostcomposeCongr (f := etaleGalSection C γ ≫ pullback.snd π π ≫ π) (g := π)
          (by rw [etaleGalSection_snd_assoc, C.act_comp])).inv.app V ≫
        (etaleGalPostcomposeComp (etaleGalSection C γ) (pullback.snd π π ≫ π)).hom.app V ≫
          (etaleGalPostcomposeComp (pullback.snd π π) π).hom.app
            ((etalePostcompose (etaleGalSection C γ)).obj V) := by
    apply MorphismProperty.Over.Hom.ext
    change 𝟙 V.left = 𝟙 V.left ≫ 𝟙 V.left ≫ 𝟙 V.left
    rw [Category.id_comp, Category.id_comp]
  rw [key, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact (Category.assoc _ _ _).symm

/-- The component of the decomposition `π^{-1} π_* π^{-1} F ≅ ⨁_{γ ∈ Γ} π^{-1} F`. -/
def etaleGalDecompApp (F : EtaleAb U) :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj
        ((etaleDirectImage π AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≅
      ⨁ fun _ : Γ => (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F :=
  (etaleGalBaseChange π).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≪≫
    @asIso _ _ _ _ (etaleR1Comparison (pullback.fst π π) (etaleGalSection C)
        (etaleGalSection_fst C) ((etaleOrdinaryRestriction (pullback.snd π π)
          AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
      (etaleR1Comparison_isIso _ _ _ (etaleGalSection_cover C) (etaleGalSection_disjoint C) _) ≪≫
    biproduct.mapIso (fun γ => (etaleGalSheetIso C γ).app F)

theorem etaleGalDecompApp_hom (F : EtaleAb U) :
    (etaleGalDecompApp C F).hom =
      (etaleGalBaseChange π).hom.app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
        etaleR1Comparison (pullback.fst π π) (etaleGalSection C) (etaleGalSection_fst C)
          ((etaleOrdinaryRestriction (pullback.snd π π) AddCommGrpCat.{u}).obj
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        biproduct.map (fun γ => (etaleGalSheetIso C γ).hom.app F) :=
  rfl

/-- The decomposition is natural in the coefficient sheaf. -/
theorem etaleGalDecompApp_naturality {F F' : EtaleAb U} (φ : F ⟶ F') :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map
        ((etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)) ≫
        (etaleGalDecompApp C F').hom =
      (etaleGalDecompApp C F).hom ≫
        biproduct.map (fun _ : Γ => (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ) := by
  apply biproduct.hom_ext
  intro γ
  have h1 := (etaleGalBaseChange π).hom.naturality
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ)
  have h2 := (etaleR1SectionRestriction (pullback.fst π π) (etaleGalSection C γ)
    (etaleGalSection_fst C γ)).naturality ((etaleOrdinaryRestriction (pullback.snd π π)
      AddCommGrpCat.{u}).map ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ))
  have h3 := (etaleGalSheetIso C γ).hom.naturality φ
  simp only [Functor.comp_obj, Functor.comp_map] at h1 h2 h3
  simp only [etaleGalDecompApp, etaleR1Comparison, Iso.trans_hom,
    asIso_hom, biproduct.mapIso_hom, Functor.comp_obj, Iso.app_hom,
    Category.assoc, biproduct.map_π, biproduct.map_π_assoc, biproduct.lift_π_assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

/-- The induced-sheaf decomposition `π^{-1} π_* π^{-1} F ≅ ⨁_{γ ∈ Γ} π^{-1} F`, natural in `F`. -/
def etaleGalDecomp :
    etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleDirectImage π AddCommGrpCat.{u} ⋙
        etaleOrdinaryRestriction π AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction π AddCommGrpCat.{u} ⋙ etaleGalBiprodFunctor Γ U' :=
  NatIso.ofComponents (etaleGalDecompApp C) (etaleGalDecompApp_naturality C)

theorem etaleGalDecomp_app (F : EtaleAb U) : (etaleGalDecomp C).app F = etaleGalDecompApp C F :=
  rfl

section Action

/-- The map `1 ×_U act γ : W ×_U U' ⟶ W ×_U U'` of schemes. -/
def etaleGalActLeft (γ : Γ) (W : U.Etale) : pullback W.hom π ⟶ pullback W.hom π :=
  pullback.lift (pullback.fst W.hom π) (pullback.snd W.hom π ≫ C.act γ)
    (by rw [Category.assoc, C.act_comp, pullback.condition])

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalActLeft_fst (γ : Γ) (W : U.Etale) :
    etaleGalActLeft C γ W ≫ pullback.fst W.hom π = pullback.fst W.hom π :=
  pullback.lift_fst _ _ _

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalActLeft_snd (γ : Γ) (W : U.Etale) :
    etaleGalActLeft C γ W ≫ pullback.snd W.hom π = pullback.snd W.hom π ≫ C.act γ :=
  pullback.lift_snd _ _ _

omit [Etale π] in
/-- `1 ×_U act γ` commutes with maps of fibre products induced by maps over `U`. -/
theorem etaleGalActLeft_comm (γ : Γ) (W₁ W₂ : U.Etale) (gl : W₁.left ⟶ W₂.left)
    (m : pullback W₁.hom π ⟶ pullback W₂.hom π)
    (hm1 : m ≫ pullback.fst W₂.hom π = pullback.fst W₁.hom π ≫ gl)
    (hm2 : m ≫ pullback.snd W₂.hom π = pullback.snd W₁.hom π) :
    m ≫ etaleGalActLeft C γ W₂ = etaleGalActLeft C γ W₁ ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, etaleGalActLeft_fst, hm1, etaleGalActLeft_fst_assoc]
  · rw [Category.assoc, Category.assoc, etaleGalActLeft_snd, reassoc_of% hm2, hm2,
      etaleGalActLeft_snd]

/-- `1 ×_U act γ` as an endomorphism of `W ×_U U'` in `U.Etale`. -/
def etaleGalActApp (γ : Γ) (W : U.Etale) :
    (etaleBaseChange π ⋙ etalePostcompose π).obj W ⟶
      (etaleBaseChange π ⋙ etalePostcompose π).obj W :=
  MorphismProperty.Over.homMk (etaleGalActLeft C γ W) (by
    change etaleGalActLeft C γ W ≫ pullback.snd W.hom π ≫ π = pullback.snd W.hom π ≫ π
    rw [etaleGalActLeft_snd_assoc, C.act_comp]) trivial

/-- The action of `γ` on the functor `W ↦ W ×_U U'` of étale `U`-schemes. -/
def etaleGalAct (γ : Γ) :
    etaleBaseChange π ⋙ etalePostcompose π ⟶ etaleBaseChange π ⋙ etalePostcompose π where
  app W := etaleGalActApp C γ W
  naturality W₁ W₂ g := by
    apply MorphismProperty.Over.Hom.ext
    have hm1 : ((etaleBaseChange π).map g).left ≫ pullback.fst W₂.hom π =
        pullback.fst W₁.hom π ≫ g.left := (etaleBaseChange_isPullback_fst π g).w
    have hm2 : ((etaleBaseChange π).map g).left ≫ pullback.snd W₂.hom π =
        pullback.snd W₁.hom π := MorphismProperty.Over.w ((etaleBaseChange π).map g)
    exact etaleGalActLeft_comm C γ W₁ W₂ g.left _ hm1 hm2

theorem etaleGalAct_app_left (γ : Γ) (W : U.Etale) :
    ((etaleGalAct C γ).app W).left = etaleGalActLeft C γ W :=
  rfl

theorem etaleGalAct_one : etaleGalAct C 1 = 𝟙 _ := by
  refine NatTrans.ext (funext fun W => MorphismProperty.Over.Hom.ext ?_)
  change etaleGalActLeft C 1 W = 𝟙 _
  apply pullback.hom_ext
  · simp
  · simp [C.act_one]

/-- `1 ×_U act (γ δ) = (1 ×_U act δ) ≫ (1 ×_U act γ)`, from `act (γ δ) = act δ ≫ act γ`. -/
theorem etaleGalAct_mul (γ δ : Γ) : etaleGalAct C (γ * δ) = etaleGalAct C δ ≫ etaleGalAct C γ := by
  refine NatTrans.ext (funext fun W => MorphismProperty.Over.Hom.ext ?_)
  change etaleGalActLeft C (γ * δ) W = etaleGalActLeft C δ W ≫ etaleGalActLeft C γ W
  apply pullback.hom_ext
  · simp
  · simp [C.act_mul]

/-- The action of `γ` on `π_* π^{-1} F`: on sections over `W` it is the restriction along
`1 ×_U act γ : W ×_U U' ⟶ W ×_U U'`. -/
def etaleGalSheafAct (γ : Γ) (F : EtaleAb U) :
    (etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ⟶
      (etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) :=
  (Functor.sheafPushforwardContinuousNatTrans (etaleGalAct C γ) AddCommGrpCat.{u}
    U.smallEtaleTopology U.smallEtaleTopology).app F

/-- The action is natural in the coefficient sheaf. -/
theorem etaleGalSheafAct_naturality (γ : Γ) {F F' : EtaleAb U} (φ : F ⟶ F') :
    (etaleDirectImage π AddCommGrpCat.{u}).map
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ) ≫
        etaleGalSheafAct C γ F' =
      etaleGalSheafAct C γ F ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).map φ) :=
  (Functor.sheafPushforwardContinuousNatTrans (etaleGalAct C γ) AddCommGrpCat.{u}
    U.smallEtaleTopology U.smallEtaleTopology).naturality φ

/-- The unit acts trivially. -/
theorem etaleGalSheafAct_one (F : EtaleAb U) : etaleGalSheafAct C 1 F = 𝟙 _ := by
  ext W x
  simp [etaleGalSheafAct, etaleGalAct_one]
  rfl

/-- Right action on sections: acting by `γ * δ` is acting by `γ` and then by `δ`. -/
theorem etaleGalSheafAct_mul (γ δ : Γ) (F : EtaleAb U) :
    etaleGalSheafAct C (γ * δ) F = etaleGalSheafAct C γ F ≫ etaleGalSheafAct C δ F := by
  ext W x
  simp [etaleGalSheafAct, etaleGalAct_mul]
  rfl

end Action

section Equivariance

/-- The graph map `(1, h ≫ act γ) : V ⟶ V ×_U U'` for `h : V ⟶ U'`. -/
def etaleGalGraphLeft (γ : Γ) (V : U'.Etale) : V.left ⟶ pullback (V.hom ≫ π) π :=
  pullback.lift (𝟙 V.left) (V.hom ≫ C.act γ)
    (by rw [Category.id_comp, Category.assoc, C.act_comp])

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalGraphLeft_fst (γ : Γ) (V : U'.Etale) :
    etaleGalGraphLeft C γ V ≫ pullback.fst (V.hom ≫ π) π = 𝟙 V.left :=
  pullback.lift_fst _ _ _

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalGraphLeft_snd (γ : Γ) (V : U'.Etale) :
    etaleGalGraphLeft C γ V ≫ pullback.snd (V.hom ≫ π) π = V.hom ≫ C.act γ :=
  pullback.lift_snd _ _ _

/-- The graph map as a morphism of étale `U`-schemes `V ⟶ V ×_U U'`. -/
def etaleGalGraphApp (γ : Γ) (V : U'.Etale) :
    (etalePostcompose π).obj V ⟶
      (etalePostcompose π ⋙ etaleBaseChange π ⋙ etalePostcompose π).obj V :=
  MorphismProperty.Over.homMk (etaleGalGraphLeft C γ V) (by
    change etaleGalGraphLeft C γ V ≫ pullback.snd (V.hom ≫ π) π ≫ π = V.hom ≫ π
    rw [etaleGalGraphLeft_snd_assoc, C.act_comp]) trivial

omit [Etale π] in
theorem etaleGalGraphLeft_comm (γ : Γ) (V₁ V₂ : U'.Etale) (gl : V₁.left ⟶ V₂.left)
    (hg : gl ≫ V₂.hom = V₁.hom)
    (m : pullback (V₁.hom ≫ π) π ⟶ pullback (V₂.hom ≫ π) π)
    (hm1 : m ≫ pullback.fst (V₂.hom ≫ π) π = pullback.fst (V₁.hom ≫ π) π ≫ gl)
    (hm2 : m ≫ pullback.snd (V₂.hom ≫ π) π = pullback.snd (V₁.hom ≫ π) π) :
    gl ≫ etaleGalGraphLeft C γ V₂ = etaleGalGraphLeft C γ V₁ ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, etaleGalGraphLeft_fst, hm1, etaleGalGraphLeft_fst_assoc,
      Category.comp_id]
  · rw [Category.assoc, Category.assoc, etaleGalGraphLeft_snd, hm2, etaleGalGraphLeft_snd,
      reassoc_of% hg]

/-- The graph maps are natural in `V`. -/
def etaleGalGraph (γ : Γ) :
    etalePostcompose π ⟶ etalePostcompose π ⋙ etaleBaseChange π ⋙ etalePostcompose π where
  app V := etaleGalGraphApp C γ V
  naturality V₁ V₂ g := by
    apply MorphismProperty.Over.Hom.ext
    have hm1 : ((etaleBaseChange π).map ((etalePostcompose π).map g)).left ≫
        pullback.fst (V₂.hom ≫ π) π = pullback.fst (V₁.hom ≫ π) π ≫ g.left :=
      (etaleBaseChange_isPullback_fst π ((etalePostcompose π).map g)).w
    have hm2 : ((etaleBaseChange π).map ((etalePostcompose π).map g)).left ≫
        pullback.snd (V₂.hom ≫ π) π = pullback.snd (V₁.hom ≫ π) π :=
      MorphismProperty.Over.w ((etaleBaseChange π).map ((etalePostcompose π).map g))
    exact etaleGalGraphLeft_comm C γ V₁ V₂ g.left (MorphismProperty.Over.w g) _ hm1 hm2

/-- The `γ`-th component `π^{-1} π_* π^{-1} F ⟶ π^{-1} F`: restriction along the graph maps. -/
def etaleGalComponent (γ : Γ) (F : EtaleAb U) :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj
        ((etaleDirectImage π AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ⟶
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F :=
  (Functor.sheafPushforwardContinuousNatTrans (etaleGalGraph C γ) AddCommGrpCat.{u}
    U'.smallEtaleTopology U.smallEtaleTopology).app F

theorem etaleGalComponent_hom_app (γ : Γ) (F : EtaleAb U) (V : U'.Etale) :
    (etaleGalComponent C γ F).hom.app (op V) = F.obj.map ((etaleGalGraph C γ).app V).op :=
  rfl

theorem etaleGalDecompApp_hom_π (γ : Γ) (F : EtaleAb U) :
    (etaleGalDecompApp C F).hom ≫ biproduct.π _ γ = etaleGalComponent C γ F := by
  rw [etaleGalDecompApp_hom, Category.assoc, Category.assoc, biproduct.map_π, etaleR1Comparison,
    biproduct.lift_π_assoc]
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, etaleGalBaseChange_hom_app,
    etaleGalSection_restriction_app,
    etaleGalSheetIso_hom_app, etaleGalComponent_hom_app]
  simp only [etaleGalRestriction_obj_map]
  have key : (etaleGalGraph C γ).app V = etaleGalSheetHom C γ V ≫
      (etalePostcompose π).map ((etalePostcompose (pullback.snd π π)).map
        (etaleR1SectionArrow (pullback.fst π π) (etaleGalSection C γ) (etaleGalSection_fst C γ)
          V)) ≫
      (etalePostcompose π).map ((Iso.refl (etaleBaseChange (pullback.fst π π) ⋙
        etalePostcompose (pullback.snd π π))).hom.app V) ≫
      (etalePostcompose π).map ((etaleR1BaseChangePostcomposeIso π π (pullback.snd π π)
        (pullback.fst π π) (etaleGal_isPullback π)).hom.app V) := by
    apply MorphismProperty.Over.Hom.ext
    change etaleGalGraphLeft C γ V = 𝟙 V.left ≫
      etaleR1Lift (pullback.fst π π) (etaleGalSection C γ) (etaleGalSection_fst C γ) V.hom ≫
        𝟙 _ ≫ (etaleR1_isPullback_paste π π (pullback.snd π π) (pullback.fst π π)
          (etaleGal_isPullback π) V.hom).isoPullback.hom
    apply pullback.hom_ext
    · simp [IsPullback.isoPullback_hom_fst, etaleR1Lift_fst]
    · simp only [Category.id_comp, Category.assoc, IsPullback.isoPullback_hom_snd,
        etaleGalGraphLeft_snd]
      rw [← Category.assoc, etaleR1Lift_snd, Category.assoc, etaleGalSection_snd]
  rw [key, op_comp, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact Category.assoc _ _ _

theorem etaleGalSheafAct_hom_app (δ : Γ) (F : EtaleAb U) (W : U.Etale) :
    (etaleGalSheafAct C δ F).hom.app (op W) = F.obj.map ((etaleGalAct C δ).app W).op :=
  rfl

omit [Etale π] in
/-- `(1 ×_U act δ) ∘ (1, act γ) = (1, act (δ * γ))` on schemes. -/
theorem etaleGalGraphLeft_act (δ γ : Γ) (V : U'.Etale)
    (m : pullback (V.hom ≫ π) π ⟶ pullback (V.hom ≫ π) π)
    (hm1 : m ≫ pullback.fst (V.hom ≫ π) π = pullback.fst (V.hom ≫ π) π)
    (hm2 : m ≫ pullback.snd (V.hom ≫ π) π = pullback.snd (V.hom ≫ π) π ≫ C.act δ) :
    etaleGalGraphLeft C γ V ≫ m = etaleGalGraphLeft C (δ * γ) V := by
  apply pullback.hom_ext
  · rw [Category.assoc, hm1, etaleGalGraphLeft_fst, etaleGalGraphLeft_fst]
  · rw [Category.assoc, hm2, etaleGalGraphLeft_snd_assoc, etaleGalGraphLeft_snd, C.act_mul]

/-- Acting by `δ` and then taking the `γ`-th component is the `(δ * γ)`-th component: on the
graph maps, `(1 ×_U act δ) ∘ (1, act γ) = (1, act (δ * γ))`. -/
theorem etaleGalSheafAct_component (δ γ : Γ) (F : EtaleAb U) :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (etaleGalSheafAct C δ F) ≫
        etaleGalComponent C γ F = etaleGalComponent C (δ * γ) F := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, etaleGalRestriction_map_app,
    etaleGalComponent_hom_app, etaleGalComponent_hom_app, etaleGalSheafAct_hom_app]
  have key : (etaleGalGraph C (δ * γ)).app V =
      (etaleGalGraph C γ).app V ≫ (etaleGalAct C δ).app ((etalePostcompose π).obj V) := by
    apply MorphismProperty.Over.Hom.ext
    exact (etaleGalGraphLeft_act C δ γ V _ (etaleGalActLeft_fst C δ ((etalePostcompose π).obj V))
      (etaleGalActLeft_snd C δ ((etalePostcompose π).obj V))).symm
  rw [key, op_comp, Functor.map_comp]
  rfl

/-- The permutation of the summands of `⨁_{γ ∈ Γ} H` whose `γ`-th component is the
`(δ * γ)`-th projection. -/
def etaleGalPerm {X : Scheme.{u}} (H : EtaleAb X) (δ : Γ) :
    (⨁ fun _ : Γ => H) ⟶ ⨁ fun _ : Γ => H :=
  biproduct.lift fun γ => biproduct.π (fun _ : Γ => H) (δ * γ)

omit [Etale π] in
@[reassoc (attr := simp)]
theorem etaleGalPerm_π {X : Scheme.{u}} (H : EtaleAb X) (δ γ : Γ) :
    etaleGalPerm H δ ≫ biproduct.π (fun _ : Γ => H) γ = biproduct.π (fun _ : Γ => H) (δ * γ) :=
  biproduct.lift_π _ _

/-- Equivariance of the decomposition: `π^{-1}` of the action of `δ` on `π_* π^{-1} F` is the
permutation of summands `x ↦ (γ ↦ x_{δ γ})`. -/
theorem etaleGalDecomp_equivariant (δ : Γ) (F : EtaleAb U) :
    (etaleGalDecompApp C F).inv ≫
        (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map (etaleGalSheafAct C δ F) ≫
          (etaleGalDecompApp C F).hom =
      etaleGalPerm ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) δ := by
  rw [Iso.inv_comp_eq]
  apply biproduct.hom_ext
  intro γ
  rw [Category.assoc, Category.assoc, etaleGalDecompApp_hom_π, etaleGalSheafAct_component,
    etaleGalPerm_π, etaleGalDecompApp_hom_π]

end Equivariance

end Galois

section Faithful

/-- Ordinary restriction along a surjective étale map is faithful: the stalk of `π^{-1} φ` at
`Spec Ω_x ⟶ U'` is the stalk of `φ` at its image, and these geometric points of `U` form a
conservative family. -/
theorem etaleGal_restriction_faithful {U' U : Scheme.{u}} (π : U' ⟶ U) [Etale π] [Surjective π]
    {F F' : EtaleAb U} (f g : F ⟶ F')
    (h : (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map f =
      (etaleOrdinaryRestriction π AddCommGrpCat.{u}).map g) : f = g := by
  have h' : (etaleInverseImage π).map f = (etaleInverseImage π).map g := by
    rw [← cancel_epi ((etaleK16RestrictionIso π).hom.app F),
      ← (etaleK16RestrictionIso π).hom.naturality, ← (etaleK16RestrictionIso π).hom.naturality, h]
  let s : ∀ x : U', Spec (.of (SeparableClosure (U'.residueField x))) ⟶ U :=
    fun x => etaleResiduePoint U' x ≫ π
  have hs : ⋃ x, Set.range (s x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := π.surjective y
    refine Set.mem_iUnion.mpr ⟨x, default, ?_⟩
    change π (etaleResiduePoint U' x default) = π x
    rw [etaleResiduePoint_apply]
  apply ((Scheme.isConservative_pointSmallEtale s hs).jointlyFaithful
    AddCommGrpCat.{u}).map_injective
  rintro ⟨Φ, ⟨x⟩⟩
  change (Scheme.pointSmallEtale (etaleResiduePoint U' x ≫ π)).sheafFiber.map f =
    (Scheme.pointSmallEtale (etaleResiduePoint U' x ≫ π)).sheafFiber.map g
  let e := etaleInverseImageStalkIso π (etaleResiduePoint U' x)
  let Φx := (Scheme.pointSmallEtale (etaleResiduePoint U' x)).sheafFiber (A := AddCommGrpCat.{u})
  have hk : ∀ k : F ⟶ F', (Scheme.pointSmallEtale (etaleResiduePoint U' x ≫ π)).sheafFiber.map k =
      e.inv.app F ≫ Φx.map ((etaleInverseImage π).map k) ≫ e.hom.app F' := by
    intro k
    change _ = e.inv.app F ≫ (etaleInverseImage π ⋙ Φx).map k ≫ e.hom.app F'
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [hk f, hk g, h']

end Faithful

end ZInQ.Manuscript.RC.KatoSupport
