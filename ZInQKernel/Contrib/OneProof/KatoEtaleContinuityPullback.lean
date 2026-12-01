module

public import ZInQKernel.Contrib.OneProof.KatoEtaleContinuityBase
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Fibre products of étale pro-presentations and descent of joint surjectivity to a finite
stage, for the continuity of étale cohomology along cofiltered limits (Stacks 03Q6, 09YQ).

* `EtaleProPresentation.pullback`: if `P₁`, `P₂` present `W₁`, `W₂` over a presentation `P` of
  `V`, the stagewise pullbacks in the affine étale site present the fibre product
  `W₁ ×_V W₂` (cofiltered limits commute with fibre products).
* `EtaleProPresentation.exists_jointlySurjective`: a jointly surjective family of étale maps
  whose stage squares are compatible with the presentations is jointly surjective at some stage.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} (p : Y ⟶ X)

variable {p}

set_option backward.isDefEq.respectTransparency.types false in
/-- `Spec : X.AffineEtale ⥤ X.Etale` preserves fibre products. -/
scoped instance etaleContinuity_affineEtaleSpec_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (Scheme.AffineEtale.Spec X) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (MorphismProperty.CostructuredArrow.toOver @Etale Scheme.Spec X))

/-- The underlying-scheme functor of the affine étale site preserves fibre products. -/
instance etaleContinuity_affineEtaleToScheme_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (affineEtaleToScheme X) := by
  have : PreservesLimitsOfShape WalkingCospan (Scheme.Etale.forget X ⋙ Over.forget X) :=
    inferInstance
  exact comp_preservesLimitsOfShape (Scheme.AffineEtale.Spec X)
    (Scheme.Etale.forget X ⋙ Over.forget X)

/-- The underlying square of schemes of a pullback in the small étale site is cartesian. -/
theorem etaleContinuity_isPullback_left {A B C : Y.Etale} (f : A ⟶ C)
    (g : B ⟶ C) :
    IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
  (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget Y ⋙ Over.forget Y)

/-- The underlying square of schemes of a pullback in the affine étale site is cartesian. -/
theorem etaleContinuity_isPullback_affineEtaleToScheme {A B C : X.AffineEtale}
    (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback ((affineEtaleToScheme X).map (pullback.fst f g))
      ((affineEtaleToScheme X).map (pullback.snd f g)) ((affineEtaleToScheme X).map f)
      ((affineEtaleToScheme X).map g) :=
  (IsPullback.of_hasPullback f g).map (affineEtaleToScheme X)

/-- Objects of the affine étale site are affine schemes. -/
instance etaleContinuity_isAffine_affineEtaleToScheme_obj (A : X.AffineEtale) :
    IsAffine ((affineEtaleToScheme X).obj A) :=
  inferInstanceAs (IsAffine (Scheme.Spec.obj A.left))

/-- Morphisms of the affine étale site are étale. -/
instance etaleContinuity_etale_affineEtaleToScheme_map {A B : X.AffineEtale} (f : A ⟶ B) :
    Etale ((affineEtaleToScheme X).map f) :=
  inferInstanceAs (Etale ((Scheme.AffineEtale.Spec X).map f).left)

section
variable {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V}

/-- The diagram of stagewise pullbacks. -/
@[simps]
def EtaleProPresentation.pullbackDiagram (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    J ⥤ X.AffineEtale where
  obj j := Limits.pullback (h₁.τ.app j) (h₂.τ.app j)
  map f := pullback.map _ _ _ _ (P₁.D.map f) (P₂.D.map f) (P.D.map f)
    (h₁.τ.naturality f).symm (h₂.τ.naturality f).symm
  map_id j := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The cone maps of the presented fibre product. -/
def EtaleProPresentation.pullbackπ (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    (Limits.pullback g₁ g₂).left ⟶
      (affineEtaleToScheme X).obj (Limits.pullback (h₁.τ.app j) (h₂.τ.app j)) :=
  (etaleContinuity_isPullback_affineEtaleToScheme (h₁.τ.app j) (h₂.τ.app j)).lift
    ((pullback.fst g₁ g₂).left ≫ P₁.π.app j) ((pullback.snd g₁ g₂).left ≫ P₂.π.app j) (by
      simp only [Category.assoc, h₁.w, h₂.w]
      rw [(etaleContinuity_isPullback_left g₁ g₂).w_assoc])

theorem EtaleProPresentation.pullbackπ_fst (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    EtaleProPresentation.pullbackπ h₁ h₂ j ≫ (affineEtaleToScheme X).map (pullback.fst _ _) =
      (pullback.fst g₁ g₂).left ≫ P₁.π.app j :=
  IsPullback.lift_fst _ _ _ _

theorem EtaleProPresentation.pullbackπ_snd (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    EtaleProPresentation.pullbackπ h₁ h₂ j ≫ (affineEtaleToScheme X).map (pullback.snd _ _) =
      (pullback.snd g₁ g₂).left ≫ P₂.π.app j :=
  IsPullback.lift_snd _ _ _ _

/-- Naturality of the cone maps of a presentation, in a rewriting-friendly form. -/
theorem EtaleProPresentation.π_naturality {T : Y.Etale} (Q : EtaleProPresentation p J T)
    {j j' : J} (f : j ⟶ j') :
    Q.π.app j' = Q.π.app j ≫ (affineEtaleToScheme X).map (Q.D.map f) := by
  exact (Category.id_comp _).symm.trans (Q.π.naturality f)

@[reassoc]
theorem EtaleProPresentation.pullbackDiagram_map_fst (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂)
    {j j' : J} (f : j ⟶ j') :
    (EtaleProPresentation.pullbackDiagram h₁ h₂).map f ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ P₁.D.map f :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem EtaleProPresentation.pullbackDiagram_map_snd (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂)
    {j j' : J} (f : j ⟶ j') :
    (EtaleProPresentation.pullbackDiagram h₁ h₂).map f ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ P₂.D.map f :=
  pullback.lift_snd _ _ _

/-- Naturality of a cone over a composite diagram, in a rewriting-friendly form. -/
theorem etaleContinuity_cone_naturality {K : Type u} [SmallCategory K] {C : Type*} [Category C]
    {G : K ⥤ C} {F : C ⥤ Scheme.{u}} (s : Cone (G ⋙ F)) {j j' : K} (f : j ⟶ j') :
    s.π.app j' = s.π.app j ≫ F.map (G.map f) :=
  (s.w f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The cone maps of the presented fibre product, as a natural transformation. -/
def EtaleProPresentation.pullbackπNat (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    (Functor.const J).obj (Limits.pullback g₁ g₂).left ⟶
      EtaleProPresentation.pullbackDiagram h₁ h₂ ⋙ affineEtaleToScheme X where
  app j := EtaleProPresentation.pullbackπ h₁ h₂ j
  naturality {j j'} f := by
    apply (etaleContinuity_isPullback_affineEtaleToScheme (h₁.τ.app j')
      (h₂.τ.app j')).hom_ext
    · change EtaleProPresentation.pullbackπ h₁ h₂ j' ≫ _ =
        (EtaleProPresentation.pullbackπ h₁ h₂ j ≫
          (affineEtaleToScheme X).map ((EtaleProPresentation.pullbackDiagram h₁ h₂).map f)) ≫
          (affineEtaleToScheme X).map (pullback.fst _ _)
      rw [Category.assoc, ← Functor.map_comp,
        EtaleProPresentation.pullbackDiagram_map_fst, Functor.map_comp,
        EtaleProPresentation.pullbackπ_fst, ← Category.assoc,
        EtaleProPresentation.pullbackπ_fst, Category.assoc, ← P₁.π_naturality]
    · change EtaleProPresentation.pullbackπ h₁ h₂ j' ≫ _ =
        (EtaleProPresentation.pullbackπ h₁ h₂ j ≫
          (affineEtaleToScheme X).map ((EtaleProPresentation.pullbackDiagram h₁ h₂).map f)) ≫
          (affineEtaleToScheme X).map (pullback.snd _ _)
      rw [Category.assoc, ← Functor.map_comp,
        EtaleProPresentation.pullbackDiagram_map_snd, Functor.map_comp,
        EtaleProPresentation.pullbackπ_snd, ← Category.assoc,
        EtaleProPresentation.pullbackπ_snd, Category.assoc, ← P₂.π_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- A cone over the stagewise pullbacks induces a cone over the first factor. -/
def EtaleProPresentation.pullbackConeFst (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂)
    (s : Cone (EtaleProPresentation.pullbackDiagram h₁ h₂ ⋙ affineEtaleToScheme X)) :
    Cone (P₁.D ⋙ affineEtaleToScheme X) where
  pt := s.pt
  π :=
    { app j := s.π.app j ≫ (affineEtaleToScheme X).map (pullback.fst _ _)
      naturality {j j'} f := by
        change 𝟙 _ ≫ _ = _ ≫ (affineEtaleToScheme X).map (P₁.D.map f)
        rw [Category.id_comp, etaleContinuity_cone_naturality s f, Category.assoc,
          Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          EtaleProPresentation.pullbackDiagram_map_fst] }

set_option backward.isDefEq.respectTransparency false in
/-- A cone over the stagewise pullbacks induces a cone over the second factor. -/
def EtaleProPresentation.pullbackConeSnd (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂)
    (s : Cone (EtaleProPresentation.pullbackDiagram h₁ h₂ ⋙ affineEtaleToScheme X)) :
    Cone (P₂.D ⋙ affineEtaleToScheme X) where
  pt := s.pt
  π :=
    { app j := s.π.app j ≫ (affineEtaleToScheme X).map (pullback.snd _ _)
      naturality {j j'} f := by
        change 𝟙 _ ≫ _ = _ ≫ (affineEtaleToScheme X).map (P₂.D.map f)
        rw [Category.id_comp, etaleContinuity_cone_naturality s f, Category.assoc,
          Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          EtaleProPresentation.pullbackDiagram_map_snd] }

set_option backward.isDefEq.respectTransparency false in
/-- Cofiltered limits commute with fibre products: the fibre product is the limit of the
stagewise pullbacks. -/
def EtaleProPresentation.pullbackIsLimit (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    IsLimit (Cone.mk _ (EtaleProPresentation.pullbackπNat h₁ h₂)) where
  lift s := (etaleContinuity_isPullback_left g₁ g₂).lift
    (P₁.isLimit.lift (EtaleProPresentation.pullbackConeFst h₁ h₂ s))
    (P₂.isLimit.lift (EtaleProPresentation.pullbackConeSnd h₁ h₂ s)) (by
      apply P.isLimit.hom_ext
      intro j
      change _ ≫ P.π.app j = _ ≫ P.π.app j
      rw [Category.assoc, Category.assoc, ← h₁.w, ← h₂.w, ← Category.assoc, ← Category.assoc]
      erw [P₁.isLimit.fac, P₂.isLimit.fac]
      change (s.π.app j ≫ _) ≫ _ = (s.π.app j ≫ _) ≫ _
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        pullback.condition])
  fac s j := by
    apply (etaleContinuity_isPullback_affineEtaleToScheme (h₁.τ.app j) (h₂.τ.app j)).hom_ext
    · change (_ ≫ EtaleProPresentation.pullbackπ h₁ h₂ j) ≫ _ = _
      rw [Category.assoc, EtaleProPresentation.pullbackπ_fst, ← Category.assoc,
        IsPullback.lift_fst]
      exact P₁.isLimit.fac (EtaleProPresentation.pullbackConeFst h₁ h₂ s) j
    · change (_ ≫ EtaleProPresentation.pullbackπ h₁ h₂ j) ≫ _ = _
      rw [Category.assoc, EtaleProPresentation.pullbackπ_snd, ← Category.assoc,
        IsPullback.lift_snd]
      exact P₂.isLimit.fac (EtaleProPresentation.pullbackConeSnd h₁ h₂ s) j
  uniq s m hm := by
    apply (etaleContinuity_isPullback_left g₁ g₂).hom_ext
    · rw [IsPullback.lift_fst]
      apply P₁.isLimit.uniq (EtaleProPresentation.pullbackConeFst h₁ h₂ s)
      intro j
      change (m ≫ _) ≫ P₁.π.app j = s.π.app j ≫ _
      rw [← hm j, Category.assoc, ← EtaleProPresentation.pullbackπ_fst h₁ h₂ j]
      rfl
    · rw [IsPullback.lift_snd]
      apply P₂.isLimit.uniq (EtaleProPresentation.pullbackConeSnd h₁ h₂ s)
      intro j
      change (m ≫ _) ≫ P₂.π.app j = s.π.app j ≫ _
      rw [← hm j, Category.assoc, ← EtaleProPresentation.pullbackπ_snd h₁ h₂ j]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The structure-map condition for the presented fibre product. -/
theorem EtaleProPresentation.pullback_w (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    EtaleProPresentation.pullbackπ h₁ h₂ j ≫
      ((Scheme.AffineEtale.Spec X).obj (Limits.pullback (h₁.τ.app j) (h₂.τ.app j))).hom =
      (Limits.pullback g₁ g₂).hom ≫ p := by
  have e₁ := MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map
    (pullback.fst (h₁.τ.app j) (h₂.τ.app j)))
  have e₂ := MorphismProperty.Over.w (pullback.fst g₁ g₂)
  have e₃ := EtaleProPresentation.pullbackπ_fst h₁ h₂ j
  rw [← e₁, ← e₂, ← Category.assoc]
  erw [e₃]
  rw [Category.assoc, P₁.w j, Category.assoc]

end


/-! ## Fibre products of presentations -/

set_option backward.isDefEq.respectTransparency false in
/-- C2: stagewise pullbacks in `X.AffineEtale` present the fibre product: the fibre product
`W₁ ×_V W₂` is the cofiltered limit of the stagewise pullbacks `D₁ⱼ ×_{Dⱼ} D₂ⱼ`. -/
def EtaleProPresentation.pullback {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    EtaleProPresentation p J (Limits.pullback g₁ g₂) where
  D := EtaleProPresentation.pullbackDiagram h₁ h₂
  π := EtaleProPresentation.pullbackπNat h₁ h₂
  isLimit := EtaleProPresentation.pullbackIsLimit h₁ h₂
  w j := EtaleProPresentation.pullback_w h₁ h₂ j

theorem EtaleProPresentation.pullback_D_obj {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    (EtaleProPresentation.pullback h₁ h₂).D.obj j = Limits.pullback (h₁.τ.app j) (h₂.τ.app j) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The projections of the presented fibre product. -/
def EtaleProPresentation.pullbackFst {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    (EtaleProPresentation.pullback h₁ h₂).Hom P₁ (Limits.pullback.fst g₁ g₂) where
  τ :=
    { app j := pullback.fst (h₁.τ.app j) (h₂.τ.app j)
      naturality _ _ f := EtaleProPresentation.pullbackDiagram_map_fst h₁ h₂ f }
  w j := EtaleProPresentation.pullbackπ_fst h₁ h₂ j

set_option backward.isDefEq.respectTransparency false in
/-- The second projection of the presented fibre product. -/
def EtaleProPresentation.pullbackSnd {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) :
    (EtaleProPresentation.pullback h₁ h₂).Hom P₂ (Limits.pullback.snd g₁ g₂) where
  τ :=
    { app j := pullback.snd (h₁.τ.app j) (h₂.τ.app j)
      naturality _ _ f := EtaleProPresentation.pullbackDiagram_map_snd h₁ h₂ f }
  w j := EtaleProPresentation.pullbackπ_snd h₁ h₂ j

theorem EtaleProPresentation.pullbackFst_τ_app {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    (EtaleProPresentation.pullbackFst h₁ h₂).τ.app j =
      eqToHom (EtaleProPresentation.pullback_D_obj h₁ h₂ j) ≫ Limits.pullback.fst _ _ :=
  (Category.id_comp _).symm

theorem EtaleProPresentation.pullbackSnd_τ_app {J : Type u} [SmallCategory J] [IsCofiltered J]
    {V W₁ W₂ : Y.Etale} {P : EtaleProPresentation p J V}
    {P₁ : EtaleProPresentation p J W₁} {P₂ : EtaleProPresentation p J W₂}
    {g₁ : W₁ ⟶ V} {g₂ : W₂ ⟶ V} (h₁ : P₁.Hom P g₁) (h₂ : P₂.Hom P g₂) (j : J) :
    (EtaleProPresentation.pullbackSnd h₁ h₂).τ.app j =
      eqToHom (EtaleProPresentation.pullback_D_obj h₁ h₂ j) ≫ Limits.pullback.snd _ _ :=
  (Category.id_comp _).symm

/-! ## Surjectivity descends -/

/-- C3: a jointly surjective finite family with cartesian stage and transition squares is
jointly surjective at some stage. -/
theorem EtaleProPresentation.exists_jointlySurjective {J : Type u} [SmallCategory J]
    [IsCofiltered J] {V : Y.Etale} (P : EtaleProPresentation p J V)
    {ι : Type u} [Finite ι] {W : ι → Y.Etale} (g : ∀ k, W k ⟶ V)
    (hg : ⋃ k, Set.range (g k).left = Set.univ)
    (PW : ∀ k, EtaleProPresentation p J (W k)) (h : ∀ k, (PW k).Hom P (g k))
    (hst : ∀ k j, IsPullback ((PW k).π.app j) (g k).left
      ((affineEtaleToScheme X).map ((h k).τ.app j)) (P.π.app j))
    (htr : ∀ k {j j' : J} (f : j' ⟶ j), IsPullback ((affineEtaleToScheme X).map ((PW k).D.map f))
        ((affineEtaleToScheme X).map ((h k).τ.app j')) ((affineEtaleToScheme X).map ((h k).τ.app j))
        ((affineEtaleToScheme X).map (P.D.map f))) :
    ∃ j₀ : J, ∀ (j : J) (_ : j ⟶ j₀),
      ⋃ k, Set.range ((affineEtaleToScheme X).map ((h k).τ.app j)) = Set.univ := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := J)
  let U : ((affineEtaleToScheme X).obj (P.D.obj i)).Opens :=
    ⟨⋃ k, Set.range ((affineEtaleToScheme X).map ((h k).τ.app i)),
      isOpen_iUnion fun k => ((affineEtaleToScheme X).map ((h k).τ.app i)).isOpenMap.isOpen_range⟩
  have hU : (Cone.mk _ P.π).π.app i ⁻¹ᵁ U = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.map_coe, TopologicalSpace.Opens.coe_top, Set.mem_univ,
      iff_true]
    obtain ⟨k, y, rfl⟩ : ∃ k, x ∈ Set.range (g k).left := by
      simpa using hg.ge (Set.mem_univ x)
    refine Set.mem_iUnion.2 ⟨k, (PW k).π.app i y, ?_⟩
    change ((PW k).π.app i ≫ (affineEtaleToScheme X).map ((h k).τ.app i)) y =
      ((g k).left ≫ P.π.app i) y
    rw [(hst k i).w]
  have : ∀ {i j : J} (f : i ⟶ j), IsAffineHom ((P.D ⋙ affineEtaleToScheme X).map f) :=
    fun f => inferInstanceAs (IsAffineHom ((affineEtaleToScheme X).map (P.D.map f)))
  have : ∀ i, CompactSpace ((P.D ⋙ affineEtaleToScheme X).obj i) :=
    fun i => inferInstanceAs (CompactSpace ((affineEtaleToScheme X).obj (P.D.obj i)))
  obtain ⟨j₀, f₀, hf₀⟩ := exists_map_eq_top (P.D ⋙ affineEtaleToScheme X) _ P.isLimit U hU
  refine ⟨j₀, fun j f => ?_⟩
  refine Set.eq_univ_of_forall fun z => ?_
  have hz : (affineEtaleToScheme X).map (P.D.map (f ≫ f₀)) z ∈ U := by
    have : (affineEtaleToScheme X).map (P.D.map f) z ∈
        (P.D ⋙ affineEtaleToScheme X).map f₀ ⁻¹ᵁ U := by
      rw [hf₀]; trivial
    simpa [Functor.map_comp, Scheme.Hom.comp_apply] using this
  obtain ⟨k, w, hw⟩ := Set.mem_iUnion.1 hz
  obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback (htr k (f ≫ f₀)) w z hw
  exact Set.mem_iUnion.2 ⟨k, q, hq⟩



end ZInQ.Manuscript.RC.KatoSupport
