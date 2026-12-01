import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisEquivariance
import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChange
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp

/-! # Base change at the `ℚ₂`-point against the counits (generic)

Over `T → K₀ → U → Y` (`ε`, `η`, `j`), with `g = ε ≫ η_Y` and `η_Y = η ≫ j`:

* `betaR`: around the square `𝟙 ≫ g = (ε ≫ η) ≫ j`, the composition isomorphisms of direct images and
  the base-change square agree on sections (maps into iterated pull-backs are determined by their
  components, `betaIterExt`).
* `betaT1a`: the transposed form of the unit of `(ε ≫ η)^*` against `(ε ≫ η)^* ≅ ε^* η^*` and the
  counit of `η`.
* **`betaS`** (`betaS0` for `g = ε ≫ η ≫ j`): the base change `β` for the square, followed by
  `(ε ≫ η)^* ≅ ε^* η^*` and the counit of `η`, equals `g^*(j_* η_* ≅ η_{Y*})` followed by
  `g^* ≅ ε^* η_Y^*` and the counit of `η_Y` — by transposition along `g^* ⊣ g_*`
  (`unit_mateEquiv_symm`, `etaleInverseImageComp_unit_sheaf`, triangle identities).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport

universe u

section GenericBeta

attribute [local instance] etaleInverseImageHasPullbacksAlong etaleInverseImageStableAlong

variable {T K₀ U Y : Scheme.{u}} (ε : T ⟶ K₀) (η : K₀ ⟶ U) (j : U ⟶ Y)

/-- Maps into the iterated pull-back `((W ×_Y U) ×_U K₀) ×_{K₀} T` are determined by their
components in `W` and in `T`. -/
theorem betaIterExt {P W' : Scheme.{u}} (w : W' ⟶ Y)
    (f₁ f₂ : P ⟶ pullback (pullback.snd (pullback.snd w j) η) ε)
    (h1 : f₁ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      f₂ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (h2 : f₁ ≫ pullback.snd _ _ = f₂ ≫ pullback.snd _ _) : f₁ = f₂ := by
  have hK : f₁ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = f₂ ≫ pullback.fst _ _ ≫ pullback.snd _ _ := by
    rw [pullback.condition, reassoc_of% h2]
  apply pullback.hom_ext _ h2
  apply pullback.hom_ext _ (by simpa only [Category.assoc] using hK)
  apply pullback.hom_ext (by simpa only [Category.assoc] using h1)
  have hU := congrArg (· ≫ η) hK
  simp only [Category.assoc] at hU ⊢
  rw [pullback.condition]
  exact hU

theorem etaleOverW {X : Scheme.{u}} {A B : X.Etale} (f : A ⟶ B) : f.left ≫ B.hom = A.hom :=
  MorphismProperty.Over.w f

theorem etaleOverW₂ {X : Scheme.{u}} {A B : X.Etale} (f₁ f₂ : A ⟶ B) :
    f₁.left ≫ B.hom = f₂.left ≫ B.hom :=
  (etaleOverW f₁).trans (etaleOverW f₂).symm

theorem etaleComp_left {X : Scheme.{u}} {A B C : X.Etale} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).left = f.left ≫ g.left :=
  rfl

theorem bcComp_hom_fst {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (W : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app W).left ≫ pullback.fst (pullback.snd W.hom g) f ≫
      pullback.fst W.hom g = pullback.fst W.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g W

theorem bcComp_inv_fst {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (W : Z.Etale) :
    ((etaleBaseChangeComp f g).inv.app W).left ≫ pullback.fst W.hom (f ≫ g) =
      pullback.fst (pullback.snd W.hom g) f ≫ pullback.fst W.hom g := by
  refine (whisker_eq _ (bcComp_hom_fst f g W).symm).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker (etaleComp_left _ _).symm _).trans ?_))
  rw [Iso.inv_hom_id_app]
  exact Category.id_comp _

theorem bc_eq_fst {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (W : Y.Etale) :
    ((eqToIso (congrArg etaleBaseChange h)).hom.app W).left ≫ pullback.fst W.hom f₂ =
      pullback.fst W.hom f₁ := by
  subst h
  exact Category.id_comp _

theorem geqId_fst {X : Scheme.{u}} (V : X.Etale) :
    ((etaleGEqIdBaseChange X).app V).left ≫ pullback.fst V.hom (𝟙 X) = 𝟙 _ :=
  pullback.lift_fst _ _ _

theorem bcMap_fst {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : Y.Etale} (h : A ⟶ B) :
    ((etaleBaseChange f).map h).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ h.left :=
  (etaleBaseChange_isPullback_fst f h).w

theorem catH1 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) (h : X₇ ⟶ X₈) :
    (a ≫ b ≫ c ≫ d ≫ e) ≫ f ≫ g ≫ h = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g ≫ h := by simp

theorem catH2 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ : C} (e : X₀ ⟶ X₁) (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₄) : e ≫ f ≫ g ≫ h = (e ≫ f ≫ g) ≫ h := by simp

theorem catH3 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) :
    (a ≫ b) ≫ c ≫ d ≫ e = a ≫ (b ≫ c) ≫ d ≫ e := by simp

theorem catH4 {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : X₄ ⟶ X₅) :
    a ≫ (b ≫ c) ≫ d ≫ e = a ≫ b ≫ c ≫ d ≫ e := by simp

theorem betaSq : 𝟙 T ≫ (ε ≫ η ≫ j) = (ε ≫ η) ≫ j := by simp

/-- **(R)** The restriction maps around `T → K₀ → U → Y` agree. -/
theorem betaR (H : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleDirectImage j AddCommGrpCat.{u}).map ((etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.app H) ≫
        (etaleDirectImageSquare j (ε ≫ η ≫ j) (𝟙 T) (ε ≫ η) (betaSq ε η j)).app H ≫
        (etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map ((etaleGEqIdDirectImage T).app H) =
      (etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app ((etaleDirectImage ε AddCommGrpCat.{u}).obj H) ≫
        (etaleDirectImageComp ε (η ≫ j) AddCommGrpCat.{u}).hom.app H := by
  apply Sheaf.hom_ext
  ext W : 2
  change H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _ = H.obj.map _ ≫ H.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  simp only [NatTrans.op_app, unop_comp, Quiver.Hom.unop_op, Functor.op_map, Iso.symm_inv,
    etaleBaseChangeSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  apply MorphismProperty.Over.Hom.ext
  refine betaIterExt ε η j (unop W).hom _ _ ?_ ?_
  rotate_left
  · exact etaleOverW₂ _ _
  rw [etaleComp_left, etaleComp_left, etaleComp_left, etaleComp_left, etaleComp_left]
  have l5 := bcComp_hom_fst ε η ((etaleBaseChange j).obj (unop W))
  have l4 := bcComp_hom_fst (ε ≫ η) j (unop W)
  have l3 := bc_eq_fst (betaSq ε η j) (unop W)
  have l2 := bcComp_inv_fst (𝟙 T) (ε ≫ η ≫ j) (unop W)
  have l1 := geqId_fst ((etaleBaseChange (ε ≫ η ≫ j)).obj (unop W))
  have r2 := bcMap_fst ε ((etaleBaseChangeComp η j).hom.app (unop W))
  have r2' := bcComp_hom_fst η j (unop W)
  have r1 := bcComp_hom_fst ε (η ≫ j) (unop W)
  refine ((catH1 _ _ _ _ _ _ _ _).trans ?_).trans
    ((catH3 _ _ _ _ _).trans ((whisker_eq _ (eq_whisker r2 _)).trans
      ((catH4 _ _ _ _ _).trans ((whisker_eq _ (whisker_eq _ r2')).trans r1)))).symm
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    ((catH2 _ _ _ _).trans (eq_whisker l5 _)))))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ l4))).trans ?_
  refine (whisker_eq _ (whisker_eq _ l3)).trans ?_
  refine (whisker_eq _ l2).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker l1 _).trans (Category.id_comp _))

theorem adj_transpose_ext {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {X : C} {Y : D} (φ₁ φ₂ : F.obj X ⟶ Y)
    (h : adj.unit.app X ≫ G.map φ₁ = adj.unit.app X ≫ G.map φ₂) : φ₁ = φ₂ :=
  (adj.homEquiv _ _).injective (by simpa [Adjunction.homEquiv_unit] using h)

/-- The transposed form of `η`-counit followed by `ε`-restriction. -/
theorem betaT1a (B : Sheaf K₀.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction (ε ≫ η)).unit.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
        (etaleDirectImage (ε ≫ η) AddCommGrpCat.{u}).map
          ((etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
            (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B)) =
      (etaleDirectImage η AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction ε).unit.app B) ≫
        (etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.app ((etaleInverseImage ε).obj B) := by
  have h1 := etaleInverseImageComp_unit_sheaf ε η ((etaleDirectImage η AddCommGrpCat.{u}).obj B)
  have h2 := (etaleDirectImageComp ε η AddCommGrpCat.{u}).hom.naturality
    ((etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B))
  have h3 := (etaleInverseImageAdjunction ε).unit.naturality ((etaleInverseImageAdjunction η).counit.app B)
  have h4 := (etaleInverseImageAdjunction η).right_triangle_components B
  refine (whisker_eq _ ((etaleDirectImage (ε ≫ η) AddCommGrpCat.{u}).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ h2.symm))) |>.trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker
    ((etaleDirectImage η AddCommGrpCat.{u}).map_comp _ _).symm _))).trans ?_
  refine (whisker_eq _ (eq_whisker (congrArg (etaleDirectImage η AddCommGrpCat.{u}).map h3.symm) _)).trans ?_
  refine (whisker_eq _ (eq_whisker ((etaleDirectImage η AddCommGrpCat.{u}).map_comp _ _) _)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (eq_whisker h4 _).trans (Category.id_comp _)

theorem betaTL (B : Sheaf K₀.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction (ε ≫ η ≫ j)).unit.app ((etaleDirectImage j AddCommGrpCat.{u}).obj ((etaleDirectImage η AddCommGrpCat.{u}).obj B)) ≫
        (etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map
          ((etaleBaseChangeMap j (ε ≫ η ≫ j) (𝟙 T) (ε ≫ η) (betaSq ε η j)).app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
            (etaleGEqIdDirectImage T).app ((etaleInverseImage (ε ≫ η)).obj ((etaleDirectImage η AddCommGrpCat.{u}).obj B)) ≫
            (etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
            (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B)) =
      (etaleDirectImage j AddCommGrpCat.{u}).map ((etaleDirectImage η AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction ε).unit.app B)) ≫
        (etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app ((etaleDirectImage ε AddCommGrpCat.{u}).obj ((etaleInverseImage ε).obj B)) ≫
        (etaleDirectImageComp ε (η ≫ j) AddCommGrpCat.{u}).hom.app ((etaleInverseImage ε).obj B) := by
  have hmate := unit_mateEquiv_symm (etaleInverseImageAdjunction (ε ≫ η))
    (etaleInverseImageAdjunction (ε ≫ η ≫ j))
    (etaleDirectImageSquare j (ε ≫ η ≫ j) (𝟙 T) (ε ≫ η) (betaSq ε η j)) ((etaleDirectImage η AddCommGrpCat.{u}).obj B)
  have hSq := (etaleDirectImageSquare j (ε ≫ η ≫ j) (𝟙 T) (ε ≫ η) (betaSq ε η j)).naturality
    ((etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫ (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B))
  have hGE := congrArg (etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map ((etaleGEqIdDirectImage T).naturality
    ((etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫ (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B)))
  have hT1a := betaT1a ε η B
  have hR := betaR ε η j ((etaleInverseImage ε).obj B)
  have hGE' := (((etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map_comp _ _).symm.trans
    (hGE.trans ((etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map_comp _ _))).symm
  -- s1
  refine (whisker_eq _ (((etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map_comp _ _).trans
    (whisker_eq _ ((etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map_comp _ _)))).trans ?_
  -- s2
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker hmate.symm _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  -- s3, s4
  refine (whisker_eq _ (whisker_eq _ hGE')).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker hSq.symm _).trans
    (Category.assoc _ _ _)))).trans ?_
  -- s5, s6
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker (((etaleDirectImage j AddCommGrpCat.{u}).map_comp _ _).symm.trans
    ((congrArg (etaleDirectImage j AddCommGrpCat.{u}).map hT1a).trans ((etaleDirectImage j AddCommGrpCat.{u}).map_comp _ _))) _).trans ?_
  exact (Category.assoc _ _ _).trans (whisker_eq _ hR)

theorem betaTR (B : Sheaf K₀.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleInverseImageAdjunction (ε ≫ η ≫ j)).unit.app ((etaleDirectImage j AddCommGrpCat.{u}).obj ((etaleDirectImage η AddCommGrpCat.{u}).obj B)) ≫
        (etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map
          ((etaleInverseImage (ε ≫ η ≫ j)).map ((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app B) ≫
            (etaleInverseImageComp ε (η ≫ j)).inv.app ((etaleDirectImage (η ≫ j) AddCommGrpCat.{u}).obj B) ≫
            (etaleInverseImage ε).map ((etaleInverseImageAdjunction (η ≫ j)).counit.app B)) =
      (etaleDirectImage j AddCommGrpCat.{u}).map ((etaleDirectImage η AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction ε).unit.app B)) ≫
        (etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app ((etaleDirectImage ε AddCommGrpCat.{u}).obj ((etaleInverseImage ε).obj B)) ≫
        (etaleDirectImageComp ε (η ≫ j) AddCommGrpCat.{u}).hom.app ((etaleInverseImage ε).obj B) := by
  have hu := (etaleInverseImageAdjunction (ε ≫ η ≫ j)).unit.naturality
    ((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app B)
  have hT := betaT1a ε (η ≫ j) B
  have hD := (etaleDirectImageComp η j AddCommGrpCat.{u}).hom.naturality ((etaleInverseImageAdjunction ε).unit.app B)
  refine (whisker_eq _ ((etaleDirectImage (ε ≫ η ≫ j) AddCommGrpCat.{u}).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker hu.symm _).trans ?_)
  refine (Category.assoc _ _ _).trans ((whisker_eq _ hT).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker hD.symm _).trans ?_)
  exact Category.assoc _ _ _

/-- **(S′) generic.** Along `T → K₀ → U → Y`: the base change `β` for the square
`𝟙 ≫ (ε ≫ η ≫ j) = (ε ≫ η) ≫ j`, followed by `(ε ≫ η)^* ≅ ε^* η^*` and the counit of `η`, is
`j_* η_* ≅ (η ≫ j)_*`, `(ε ≫ (η ≫ j))^* ≅ ε^* (η ≫ j)^*` and the counit of `η ≫ j`. -/
theorem betaS0 (B : Sheaf K₀.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleBaseChangeMap j (ε ≫ η ≫ j) (𝟙 T) (ε ≫ η) (betaSq ε η j)).app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
        (etaleGEqIdDirectImage T).app ((etaleInverseImage (ε ≫ η)).obj ((etaleDirectImage η AddCommGrpCat.{u}).obj B)) ≫
        (etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
        (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B) =
      (etaleInverseImage (ε ≫ η ≫ j)).map ((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app B) ≫
        (etaleInverseImageComp ε (η ≫ j)).inv.app ((etaleDirectImage (η ≫ j) AddCommGrpCat.{u}).obj B) ≫
        (etaleInverseImage ε).map ((etaleInverseImageAdjunction (η ≫ j)).counit.app B) :=
  adj_transpose_ext (etaleInverseImageAdjunction (ε ≫ η ≫ j)) _ _
    ((betaTL ε η j B).trans (betaTR ε η j B).symm)

/-- **(S′)** with the identifications `η ≫ j = η_Y` and `g = ε ≫ η_Y` as hypotheses. -/
theorem betaS (g : T ⟶ Y) (ηY : K₀ ⟶ Y) (hY : η ≫ j = ηY) (hg : g = ε ≫ ηY)
    (hsq : 𝟙 T ≫ g = (ε ≫ η) ≫ j) (B : Sheaf K₀.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleBaseChangeMap j g (𝟙 T) (ε ≫ η) hsq).app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
        (etaleGEqIdDirectImage T).app ((etaleInverseImage (ε ≫ η)).obj ((etaleDirectImage η AddCommGrpCat.{u}).obj B)) ≫
        (etaleInverseImageComp ε η).inv.app ((etaleDirectImage η AddCommGrpCat.{u}).obj B) ≫
        (etaleInverseImage ε).map ((etaleInverseImageAdjunction η).counit.app B) =
      (etaleInverseImage g).map ((etaleDirectImageComp η j AddCommGrpCat.{u}).hom.app B ≫
          (eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{u}) hY)).hom.app B) ≫
        (eqToIso (congrArg etaleInverseImage hg)).hom.app ((etaleDirectImage ηY AddCommGrpCat.{u}).obj B) ≫
        (etaleInverseImageComp ε ηY).inv.app ((etaleDirectImage ηY AddCommGrpCat.{u}).obj B) ≫
        (etaleInverseImage ε).map ((etaleInverseImageAdjunction ηY).counit.app B) := by
  subst hY
  subst hg
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_hom, NatTrans.id_app, NatTrans.id_app,
    Category.comp_id, Category.id_comp]
  exact betaS0 ε η j B

end GenericBeta



end ZInQ.Contrib.EtaleGaloisComparison
