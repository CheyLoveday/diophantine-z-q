module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechColimitCone

/-! Stage presheaves for the continuity of Čech complexes (Stacks 03Q6): for a presentation
`W = lim W_k` of an étale `Y`-scheme by affine étale `X`-schemes and a stage `j`, the presheaves
`V ↦ F(W_k ×_{W_j} V)` on the small étale site of `W_j` (`k ⟶ j`), their transition maps, and the
canonical maps to `V ↦ (p^*F)(W ×_{W_j} V)`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {L : Type u} [SmallCategory L] [IsCofiltered L]
  {W : Y.Etale} (PW : EtaleProPresentation p L W) (j : L)

/-- The stage `W_j`. -/
abbrev cechColim_Wj : Scheme.{u} := (affineEtaleToScheme X).obj (PW.D.obj j)

/-- The projection `W ⟶ W_j`. -/
abbrev cechColim_πj : W.left ⟶ cechColim_Wj PW j := PW.π.app j

/-- Base change from `W_j` to `W`. -/
abbrev cechColim_b : (cechColim_Wj PW j).Etale ⥤ W.left.Etale :=
  etaleBaseChange (cechColim_πj PW j)

/-- The stage map `W_k ⟶ W_j`. -/
abbrev cechColim_f (k : Over j) :
    (affineEtaleToScheme X).obj (PW.D.obj k.left) ⟶ cechColim_Wj PW j :=
  (affineEtaleToScheme X).map (PW.D.map k.hom)

/-- The structure map `W_k ⟶ X`. -/
abbrev cechColim_g (k : Over j) : (affineEtaleToScheme X).obj (PW.D.obj k.left) ⟶ X :=
  ((Scheme.AffineEtale.Spec X).obj (PW.D.obj k.left)).hom

instance cechColim_g_etale (k : Over j) : Etale (cechColim_g PW j k) :=
  ((Scheme.AffineEtale.Spec X).obj (PW.D.obj k.left)).prop

/-- `V ↦ W_k ×_{W_j} V`, as an étale `X`-scheme. -/
abbrev cechColim_E (k : Over j) : (cechColim_Wj PW j).Etale ⥤ X.Etale :=
  etaleBaseChange (cechColim_f PW j k) ⋙ etalePostcompose (cechColim_g PW j k)

theorem cechColim_f_comp {k k' : Over j} (φ : k ⟶ k') :
    (affineEtaleToScheme X).map (PW.D.map φ.left) ≫ cechColim_f PW j k' = cechColim_f PW j k := by
  rw [cechColim_f, cechColim_f, ← Functor.map_comp, ← Functor.map_comp, Over.w φ]

theorem cechColim_g_comp {k k' : Over j} (φ : k ⟶ k') :
    (affineEtaleToScheme X).map (PW.D.map φ.left) ≫ cechColim_g PW j k' = cechColim_g PW j k :=
  MorphismProperty.Over.w ((Scheme.AffineEtale.Spec X).map (PW.D.map φ.left))

/-- The transition map `W_k ×_{W_j} V ⟶ W_{k'} ×_{W_j} V` of underlying schemes. -/
def cechColim_Emap_left {k k' : Over j} (φ : k ⟶ k') (V : (cechColim_Wj PW j).Etale) :
    ((cechColim_E PW j k).obj V).left ⟶ ((cechColim_E PW j k').obj V).left :=
  pullback.map V.hom (cechColim_f PW j k) V.hom (cechColim_f PW j k') (𝟙 _)
    ((affineEtaleToScheme X).map (PW.D.map φ.left)) (𝟙 _) (by simp)
    (by rw [Category.comp_id, cechColim_f_comp])

set_option backward.isDefEq.respectTransparency false in
/-- The transition maps as a natural transformation. -/
def cechColim_Emap {k k' : Over j} (φ : k ⟶ k') : cechColim_E PW j k ⟶ cechColim_E PW j k' where
  app V := MorphismProperty.Over.homMk (cechColim_Emap_left PW j φ V) (by
    change cechColim_Emap_left PW j φ V ≫ pullback.snd _ _ ≫ cechColim_g PW j k' =
      pullback.snd _ _ ≫ cechColim_g PW j k
    rw [cechColim_Emap_left, pullback.lift_snd_assoc, Category.assoc, cechColim_g_comp])
  naturality V V' ψ := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift (pullback.fst _ _ ≫ ψ.left) (pullback.snd _ _) _ ≫
        cechColim_Emap_left PW j φ V' =
      cechColim_Emap_left PW j φ V ≫ pullback.lift (pullback.fst _ _ ≫ ψ.left) (pullback.snd _ _) _
    apply pullback.hom_ext
    · simp [cechColim_Emap_left]
    · simp [cechColim_Emap_left]

set_option backward.isDefEq.respectTransparency false in
/-- The stage diagram `k ↦ (V ↦ W_k ×_{W_j} V)`. -/
def cechColim_EF : Over j ⥤ ((cechColim_Wj PW j).Etale ⥤ X.Etale) where
  obj := cechColim_E PW j
  map := cechColim_Emap PW j
  map_id k := by
    ext V : 2
    apply MorphismProperty.Over.Hom.ext
    change cechColim_Emap_left PW j (𝟙 k) V = 𝟙 _
    apply pullback.hom_ext
    · simp [cechColim_Emap_left]
    · rw [cechColim_Emap_left, pullback.lift_snd, Category.id_comp, Over.id_left, PW.D.map_id,
        (affineEtaleToScheme X).map_id, Category.comp_id]
  map_comp f g := by
    ext V : 2
    apply MorphismProperty.Over.Hom.ext
    change cechColim_Emap_left PW j (f ≫ g) V =
      cechColim_Emap_left PW j f V ≫ cechColim_Emap_left PW j g V
    apply pullback.hom_ext
    · simp [cechColim_Emap_left]
    · simp only [cechColim_Emap_left, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
      rw [Over.comp_left, PW.D.map_comp, (affineEtaleToScheme X).map_comp]


/-- The stage presheaves `V ↦ F(W_k ×_{W_j} V)` on the small étale site of `W_j`. -/
def cechColim_Q (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Over j)ᵒᵖ ⥤ ((cechColim_Wj PW j).Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (cechColim_EF PW j).op ⋙ Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj F.obj

/-- Each stage presheaf is the presheaf underlying a direct image of a restriction. -/
theorem cechColim_Q_obj (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (k : (Over j)ᵒᵖ) :
    (cechColim_Q PW j F).obj k =
      ((etaleDirectImage (cechColim_f PW j k.unop) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction (cechColim_g PW j k.unop) AddCommGrpCat.{u}).obj F)).obj :=
  rfl

/-- The map `W ×_{W_j} V ⟶ W_k ×_{W_j} V`. -/
def cechColim_πV (k : Over j) (V : (cechColim_Wj PW j).Etale) :
    ((cechColim_b PW j).obj V).left ⟶ ((cechColim_E PW j k).obj V).left :=
  pullback.map V.hom (cechColim_πj PW j) V.hom (cechColim_f PW j k) (𝟙 _) (PW.π.app k.left) (𝟙 _)
    (by simp) (by rw [Category.comp_id]; exact PW.π_naturality k.hom)

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_wV (k : Over j) (V : (cechColim_Wj PW j).Etale) :
    cechColim_πV PW j k V ≫ ((cechColim_E PW j k).obj V).hom =
      ((etalePostcompose W.hom).obj ((cechColim_b PW j).obj V)).hom ≫ p := by
  change cechColim_πV PW j k V ≫ pullback.snd _ _ ≫ cechColim_g PW j k =
    (pullback.snd _ _ ≫ W.hom) ≫ p
  rw [cechColim_πV]
  erw [pullback.lift_snd_assoc]
  rw [Category.assoc, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (PW.w k.left)

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_πV_nat (k : Over j) {V' V : (cechColim_Wj PW j).Etale} (ψ : V' ⟶ V) :
    cechColim_πV PW j k V' ≫ ((cechColim_E PW j k).map ψ).left =
      ((cechColim_b PW j).map ψ).left ≫ cechColim_πV PW j k V := by
  change cechColim_πV PW j k V' ≫ pullback.lift (pullback.fst _ _ ≫ ψ.left) (pullback.snd _ _) _ =
    pullback.lift (pullback.fst _ _ ≫ ψ.left) (pullback.snd _ _) _ ≫ cechColim_πV PW j k V
  apply pullback.hom_ext <;> simp [cechColim_πV]

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_πV_trans {k' k : Over j} (φ : k' ⟶ k) (V : (cechColim_Wj PW j).Etale) :
    cechColim_πV PW j k' V ≫ (((cechColim_EF PW j).map φ).app V).left = cechColim_πV PW j k V := by
  change cechColim_πV PW j k' V ≫ cechColim_Emap_left PW j φ V = _
  apply pullback.hom_ext
  · simp [cechColim_πV, cechColim_Emap_left]
  · simp only [cechColim_πV, cechColim_Emap_left, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.assoc]
    rw [← PW.π_naturality φ.left]

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_toBC_precomp {T₁ T₂ : Y.Etale} {A : X.Etale} (t : T₁ ⟶ T₂)
    (π : T₂.left ⟶ A.left) (w : π ≫ A.hom = T₂.hom ≫ p) :
    t ≫ cechColim_toBC π w = cechColim_toBC (t.left ≫ π)
      (by rw [Category.assoc, w, ← Category.assoc, MorphismProperty.Over.w t]) := by
  apply cechColim_bc_hom_ext
  change (t.left ≫ pullback.lift π T₂.hom w) ≫ pullback.fst A.hom p =
    pullback.lift (t.left ≫ π) T₁.hom _ ≫ pullback.fst A.hom p
  rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_unit_toBC (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {T : Y.Etale}
    {A A' : X.Etale} (e : A' ⟶ A) (π' : T.left ⟶ A'.left) (w' : π' ≫ A'.hom = T.hom ≫ p)
    (π : T.left ⟶ A.left) (w : π ≫ A.hom = T.hom ≫ p) (h : π' ≫ e.left = π) :
    F.obj.map e.op ≫ cechColim_unit F A' ≫
        ((etaleInverseImage p).obj F).obj.map (cechColim_toBC π' w').op =
      cechColim_unit F A ≫ ((etaleInverseImage p).obj F).obj.map (cechColim_toBC π w).op := by
  rw [← Category.assoc, cechColim_unit_naturality, Category.assoc, ← Functor.map_comp, ← op_comp]
  erw [cechColim_toBC_comp]
  rw [cechColim_toBC_congr _ w h]

/-- The target presheaf `V ↦ (p^*F)(W ×_{W_j} V)`. -/
abbrev cechColim_P (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (cechColim_Wj PW j).Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (cechColim_b PW j).op ⋙
    ((etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}).obj ((etaleInverseImage p).obj F)).obj

/-- The canonical map `F(W_k ×_{W_j} V) ⟶ (p^*F)(W ×_{W_j} V)`. -/
abbrev cechColim_legApp (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (k : Over j)
    (V : (cechColim_Wj PW j).Etale) :
    F.obj.obj (op ((cechColim_E PW j k).obj V)) ⟶ (cechColim_P PW j F).obj (op V) :=
  cechColim_unit F ((cechColim_E PW j k).obj V) ≫
    ((etaleInverseImage p).obj F).obj.map
      (cechColim_toBC (T := (etalePostcompose W.hom).obj ((cechColim_b PW j).obj V)) (p := p)
        (cechColim_πV PW j k V) (cechColim_wV PW j k V)).op

set_option backward.isDefEq.respectTransparency false in
/-- The canonical maps `F(W_k ×_{W_j} V) ⟶ (p^*F)(W ×_{W_j} V)`. -/
def cechColim_leg (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (k : Over j) :
    (cechColim_E PW j k).op ⋙ F.obj ⟶ cechColim_P PW j F where
  app V := cechColim_legApp PW j F k V.unop
  naturality V V' ψ := by
    change F.obj.map ((cechColim_E PW j k).map ψ.unop).op ≫
        cechColim_unit F ((cechColim_E PW j k).obj V'.unop) ≫
        ((etaleInverseImage p).obj F).obj.map
          (cechColim_toBC (T := (etalePostcompose W.hom).obj ((cechColim_b PW j).obj V'.unop))
            (cechColim_πV PW j k V'.unop) (cechColim_wV PW j k V'.unop)).op =
      (cechColim_unit F ((cechColim_E PW j k).obj V.unop) ≫
        ((etaleInverseImage p).obj F).obj.map
          (cechColim_toBC (T := (etalePostcompose W.hom).obj ((cechColim_b PW j).obj V.unop))
            (cechColim_πV PW j k V.unop) (cechColim_wV PW j k V.unop)).op) ≫
        ((etaleInverseImage p).obj F).obj.map
          ((etalePostcompose W.hom).map ((cechColim_b PW j).map ψ.unop)).op
    rw [cechColim_unit_toBC (p := p)
      (T := (etalePostcompose W.hom).obj ((cechColim_b PW j).obj V'.unop)) F
      _ _ (cechColim_wV PW j k V'.unop) _ _ (cechColim_πV_nat PW j k ψ.unop), Category.assoc,
      ← Functor.map_comp, ← op_comp, cechColim_toBC_precomp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cocone of canonical maps. -/
def cechColim_coconeQ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Cocone (cechColim_Q PW j F) where
  pt := cechColim_P PW j F
  ι :=
    { app k := cechColim_leg PW j F k.unop
      naturality k k' φ := by
        ext V : 2
        change F.obj.map (((cechColim_EF PW j).map φ.unop).app V.unop).op ≫
            (cechColim_leg PW j F k'.unop).app V = (cechColim_leg PW j F k.unop).app V ≫ 𝟙 _
        rw [Category.comp_id]
        exact cechColim_unit_toBC (p := p)
          (T := (etalePostcompose W.hom).obj ((cechColim_b PW j).obj V.unop)) F (((cechColim_EF PW j).map φ.unop).app V.unop)
          (cechColim_πV PW j k'.unop V.unop) (cechColim_wV PW j k'.unop V.unop)
          (cechColim_πV PW j k.unop V.unop) (cechColim_wV PW j k.unop V.unop)
          (cechColim_πV_trans PW j φ.unop V.unop) }

theorem cechColim_isAffine_pullback {Z : Scheme.{u}} [hZ : IsAffine Z] (V : Z.Etale)
    [hV : IsAffine V.left] {A : Scheme.{u}} [hA : IsAffine A] (f : A ⟶ Z) :
    IsAffine (pullback V.hom f) :=
  @Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine _ _ _ V.hom f hV hA hZ

set_option backward.isDefEq.respectTransparency false in
/-- The cone of maps `W ×_{W_j} V ⟶ W_k ×_{W_j} V`. -/
def cechColim_πcone (V : (cechColim_Wj PW j).Etale) :
    (Functor.const (Over j)).obj ((etalePostcompose W.hom).obj ((cechColim_b PW j).obj V)).left ⟶
      (cechColim_EF PW j).flip.obj V ⋙ Scheme.Etale.forget X ⋙ Over.forget X where
  app k := cechColim_πV PW j k V
  naturality k k' φ := by
    change 𝟙 _ ≫ cechColim_πV PW j k' V =
      cechColim_πV PW j k V ≫ (((cechColim_EF PW j).map φ).app V).left
    rw [Category.id_comp, cechColim_πV_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The second projections `W_k ×_{W_j} V ⟶ W_k`. -/
def cechColim_τ (V : (cechColim_Wj PW j).Etale) :
    (cechColim_EF PW j).flip.obj V ⋙ Scheme.Etale.forget X ⋙ Over.forget X ⟶
      (PW.reindex j).D ⋙ affineEtaleToScheme X where
  app k := pullback.snd V.hom (cechColim_f PW j k)
  naturality k k' φ := by
    change cechColim_Emap_left PW j φ V ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (affineEtaleToScheme X).map (PW.D.map φ.left)
    simp [cechColim_Emap_left]

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_hsq₀ (V : (cechColim_Wj PW j).Etale) :
    IsPullback (cechColim_πV PW j (Over.mk (𝟙 j)) V) (pullback.snd V.hom (cechColim_πj PW j))
      (pullback.snd V.hom (cechColim_f PW j (Over.mk (𝟙 j)))) (PW.π.app j) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst V.hom (cechColim_f PW j (Over.mk (𝟙 j))))
    (h₂₂ := cechColim_f PW j (Over.mk (𝟙 j))) (v₁₃ := V.hom) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have e1 : cechColim_πV PW j (Over.mk (𝟙 j)) V ≫ pullback.fst _ _ =
        pullback.fst V.hom (cechColim_πj PW j) := by simp [cechColim_πV]
    have e2 : PW.π.app j ≫ cechColim_f PW j (Over.mk (𝟙 j)) = PW.π.app j := by
      simp [cechColim_f]
      rfl
    rw [e1, e2]
    exact IsPullback.of_hasPullback _ _
  · simp [cechColim_πV]

set_option backward.isDefEq.respectTransparency false in
theorem cechColim_htr (V : (cechColim_Wj PW j).Etale) {k k' : Over j} (φ : k' ⟶ k) :
    IsPullback (cechColim_Emap_left PW j φ V) (pullback.snd V.hom (cechColim_f PW j k'))
      (pullback.snd V.hom (cechColim_f PW j k)) ((affineEtaleToScheme X).map (PW.D.map φ.left)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst V.hom (cechColim_f PW j k))
    (h₂₂ := cechColim_f PW j k) (v₁₃ := V.hom) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have e1 : cechColim_Emap_left PW j φ V ≫ pullback.fst _ _ =
        pullback.fst V.hom (cechColim_f PW j k') := by simp [cechColim_Emap_left]
    rw [e1, cechColim_f_comp]
    exact IsPullback.of_hasPullback _ _
  · simp [cechColim_Emap_left]

set_option backward.isDefEq.respectTransparency false in
/-- `W ×_{W_j} V` is the limit of the `W_k ×_{W_j} V` (cofiltered limits commute with fibre
products). -/
def cechColim_isLimit (V : (cechColim_Wj PW j).Etale) :
    IsLimit (Cone.mk _ (cechColim_πcone PW j V)) :=
  isLimitOfIsPullbackOfIsTerminal (cechColim_τ PW j V) (PW.reindex j).isLimit
    (pullback.snd V.hom (cechColim_πj PW j)) (cechColim_πcone PW j V) Over.mkIdTerminal
    (cechColim_hsq₀ PW j V) (fun k => by
      change cechColim_πV PW j k V ≫ pullback.snd _ _ = pullback.snd _ _ ≫ PW.π.app k.left
      simp [cechColim_πV]) (fun φ => cechColim_htr PW j V φ)

set_option backward.isDefEq.respectTransparency false in
/-- At affine `V`, the canonical maps exhibit `(p^*F)(W ×_{W_j} V)` as the colimit of the
`F(W_k ×_{W_j} V)` (Stacks 03Q6 (2)). -/
theorem cechColim_isIso_app {I : Type u} [SmallCategory I] [IsCofiltered I]
    (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsAffine W.left]
    (V : (cechColim_Wj PW j).Etale) [IsAffine V.left] :
    IsIso ((colimit.desc (cechColim_Q PW j F) (cechColim_coconeQ PW j F)).app (op V)) := by
  let ev := (evaluation (cechColim_Wj PW j).Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V)
  have hc := isColimitOfPreserves ev (colimit.isColimit (cechColim_Q PW j F))
  have : ∀ k, IsAffine (((cechColim_EF PW j).flip.obj V).obj k).left := fun k => by
    exact cechColim_isAffine_pullback V _
  have : IsAffine ((etalePostcompose W.hom).obj ((cechColim_b PW j).obj V)).left := by
    exact cechColim_isAffine_pullback V _
  have hd : IsColimit (ev.mapCocone (cechColim_coconeQ PW j F)) :=
    cechColim_isColimit PY F ((cechColim_EF PW j).flip.obj V) _ (cechColim_πcone PW j V)
      (cechColim_isLimit PW j V) (fun k => cechColim_wV PW j k V)
  have : (colimit.desc (cechColim_Q PW j F) (cechColim_coconeQ PW j F)).app (op V) =
      (IsColimit.uniqueUpToIso hc hd).hom.hom := by
    apply hc.hom_ext
    intro k
    rw [(IsColimit.uniqueUpToIso hc hd).hom.w]
    change (colimit.ι (cechColim_Q PW j F) k ≫
      colimit.desc (cechColim_Q PW j F) (cechColim_coconeQ PW j F)).app (op V) = _
    rw [colimit.ι_desc]
    rfl
  rw [this]
  infer_instance

end ZInQ.Manuscript.RC.KatoSupport
