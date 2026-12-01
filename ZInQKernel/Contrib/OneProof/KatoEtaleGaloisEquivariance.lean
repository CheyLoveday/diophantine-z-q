import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisDecomp
import ZInQKernel.Contrib.OneProof.KatoEtaleTraceProps
import ZInQKernel.Contrib.OneProof.KatoEtaleR1ShapiroSquare

/-! # Galois equivariance of the Shapiro isomorphism and coefficient projection

Let `π : U' ⟶ U` be étale with a Galois cover structure `C : EtaleGaloisCover π Γ`, and let `F`
be an abelian étale sheaf on `U`.

**E1 (`etaleGEqAct_shapiro`).** The Galois action `etaleGEqAct C γ F` on `RΓ(U', π^{-1} F)` is
`RΓ` of the sheaf map `π^{-1} F ⟶ (act γ)_* π^{-1} F` (`etaleGEqUnit`: restriction along the first
projections `V ×_{U', act γ} U' ⟶ V`, maps over `U` since `act γ ≫ π = π`) followed by the Leray
isomorphism of the automorphism `act γ`. Under `etaleR1Shapiro`, it corresponds to
`RΓ(U, etaleGalSheafAct C γ F)`: the action of the same `γ` (not `γ⁻¹`) on `π_* π^{-1} F`. It is a
right action (`etaleGEqAct_mul`, `etaleGEqAct_one`). Ingredients:
* `etaleGEqIdLeray`: Leray for `𝟙 X` is `RΓ` of the identification `(𝟙 X)_* ⟶ 𝟭`;
* `etaleGEqUnit_pushforward`: the sheaf-level identity
  `π_* (etaleGEqUnit) ≫ (π_* (act γ)_* ≅ (𝟙 U)_* π_*) ≫ ((𝟙 U)_* ⟶ 𝟭) = etaleGalSheafAct`;
* `etaleR1UpperComposite_eq_lower` for the square `act γ ≫ π = π ≫ 𝟙 U`.

**E2 (`etaleGEqTower_component`, `etaleGEqTower_matrix`).** For a tower `ρ : U'' ⟶ U'`,
`π : U' ⟶ U` with Galois structures `C'' : EtaleGaloisCover (ρ ≫ π) Γ''`,
`C : EtaleGaloisCover π Γ` and a homomorphism `q : Γ'' →* Γ` with
`act'' δ ≫ ρ = ρ ≫ act (q δ)`, the restriction to `U''` of
`(ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ π_* ρ_* ρ^{-1} π^{-1} F ⟶ π_* π^{-1} F` (`π_*` of the trace of `ρ`),
composed with the `γ`-component of the decomposition of `C` pulled back along `ρ`, is the sum of
the `δ`-components of the decomposition of `C''` over the fibre `q δ = γ`. In matrix form, under
`etaleGalDecompApp C''` its `γ`-coordinate has `δ`-entry `1` if `q δ = γ` and `0` otherwise (the
coefficient map `ℤ[Γ''] → ℤ[Γ]`). Hypotheses: `ρ` separated with invertible `ρ_! ⟶ ρ_*`, and the
same for the second projection `U'' ×_{ρ, U', ρ ≫ act γ} U'' ⟶ U''`. The proof base-changes the
trace of `ρ` along `ρ ≫ act γ` (`etaleTrTrace_baseChange`) and splits it over the sections
`x ↦ (act'' δ x, x)`, `q δ = γ` (`etaleTrTrace_split_comp`), whose covering and disjointness
properties come from those of the graphs of `C''` and `C` (`etaleGEqSec_cover`,
`etaleGEqSec_disjoint`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section IdentityLeray

variable (X : Scheme.{u})

/-- The graph `W ⟶ W ×_X X` of the structure map, as a map of étale `X`-schemes. -/
def etaleGEqIdBaseChangeApp (W : X.Etale) : W ⟶ (etaleBaseChange (𝟙 X)).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 W.left) W.hom (by simp)) (by
    change pullback.lift (𝟙 W.left) W.hom _ ≫ pullback.snd W.hom (𝟙 X) = W.hom
    simp) trivial

theorem etaleGEqIdBaseChangeApp_left (W : X.Etale) :
    (etaleGEqIdBaseChangeApp X W).left = pullback.lift (𝟙 W.left) W.hom (by simp) :=
  rfl

theorem etaleGEqIdBaseChange_comm {W₁ W₂ : X.Etale} (gl : W₁.left ⟶ W₂.left)
    (hg : gl ≫ W₂.hom = W₁.hom) (m : pullback W₁.hom (𝟙 X) ⟶ pullback W₂.hom (𝟙 X))
    (h1 : m ≫ pullback.fst W₂.hom (𝟙 X) = pullback.fst W₁.hom (𝟙 X) ≫ gl)
    (h2 : m ≫ pullback.snd W₂.hom (𝟙 X) = pullback.snd W₁.hom (𝟙 X)) :
    gl ≫ pullback.lift (𝟙 W₂.left) W₂.hom (by simp) =
      pullback.lift (𝟙 W₁.left) W₁.hom (by simp) ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, h1, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, h2, pullback.lift_snd, pullback.lift_snd, hg]

/-- The comparison `𝟭 ⟶ (−) ×_X X` of functors on étale `X`-schemes. -/
def etaleGEqIdBaseChange : 𝟭 X.Etale ⟶ etaleBaseChange (𝟙 X) where
  app W := etaleGEqIdBaseChangeApp X W
  naturality W₁ W₂ g := by
    apply MorphismProperty.Over.Hom.ext
    have h1 := (etaleBaseChange_isPullback_fst (𝟙 X) g).w
    have h2 := MorphismProperty.Over.w ((etaleBaseChange (𝟙 X)).map g)
    exact etaleGEqIdBaseChange_comm X g.left (MorphismProperty.Over.w g) _ h1 h2

/-- The identification `(𝟙 X)_* G ⟶ G`. -/
def etaleGEqIdDirectImage : etaleDirectImage (𝟙 X) AddCommGrpCat.{u} ⟶ 𝟭 (EtaleAb X) :=
  Functor.sheafPushforwardContinuousNatTrans (etaleGEqIdBaseChange X) AddCommGrpCat.{u}
    X.smallEtaleTopology X.smallEtaleTopology ≫
    (Functor.sheafPushforwardContinuousId AddCommGrpCat.{u} X.smallEtaleTopology).hom

theorem etaleGEqIdDirectImage_app (G : EtaleAb X) (W : X.Etale) :
    ((etaleGEqIdDirectImage X).app G).hom.app (op W) =
      G.obj.map (etaleGEqIdBaseChangeApp X W).op :=
  rfl

/-- `(𝟙 X)_* M ⟶ M` on bounded-below complexes, degreewise `etaleGEqIdDirectImage`. -/
def etaleGEqIdComplex (M : CochainComplex.Plus (EtaleAb X)) :
    (etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.obj M ⟶ M :=
  ObjectProperty.homMk
    { f := fun n => (etaleGEqIdDirectImage X).app (M.obj.X n)
      comm' := fun i j _ => ((etaleGEqIdDirectImage X).naturality (M.obj.d i j)).symm }

theorem etaleGEqIdComplex_hom_f (M : CochainComplex.Plus (EtaleAb X)) (n : ℤ) :
    (etaleGEqIdComplex X M).hom.f n = (etaleGEqIdDirectImage X).app (M.obj.X n) :=
  rfl

theorem etaleGEqIdComplex_naturality {M M' : CochainComplex.Plus (EtaleAb X)} (a : M ⟶ M') :
    (etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.map a ≫
        etaleGEqIdComplex X M' = etaleGEqIdComplex X M ≫ a := by
  ext1
  ext n : 1
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    Functor.mapCochainComplexPlus_map_hom, Functor.mapHomologicalComplex_map_f,
    etaleGEqIdComplex_hom_f]
  exact (etaleGEqIdDirectImage X).naturality (a.hom.f n)

/-- On global sections, the identification `(𝟙 X)_* G ⟶ G` is the comparison
`Γ(X, (𝟙 X)_* G) ≅ Γ(X, G)` of the Leray isomorphism. -/
theorem etaleGEqIdGamma (G : EtaleAb X) :
    (etaleDirectImageGammaIso (𝟙 X)).hom.app G =
      (etaleGamma X).map ((etaleGEqIdDirectImage X).app G) := by
  have h : ∀ a b : (⊤_ X.Etale) ⟶ (etaleBaseChange (𝟙 X)).obj (⊤_ X.Etale),
      G.obj.map a.op = G.obj.map b.op := fun a b => by
    rw [(etaleR1BaseChangeTerminal (𝟙 X)).hom_ext a b]
  exact h _ _

theorem etaleGEqIdUnderived (M : CochainComplex.Plus (EtaleAb X)) :
    (etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage (𝟙 X) AddCommGrpCat.{u})
        (etaleGamma X)).hom.app M ≫
      (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso (𝟙 X)).hom).app M =
    (etaleGamma X).mapCochainComplexPlus.map (etaleGEqIdComplex X M) := by
  ext1
  ext n : 1
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapCochainComplexPlus_map_hom, Functor.mapHomologicalComplex_map_f,
    etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f, Category.id_comp,
    etaleGEqIdComplex_hom_f]
  exact etaleGEqIdGamma X (M.obj.X n)

theorem etaleGEqIdLeray_fac (M : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.obj M) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app M) ≫
      (etaleLeray (𝟙 X)).hom.app (DerivedCategory.Plus.Q.obj M) =
    DerivedCategory.Plus.Q.map ((etaleGamma X).mapCochainComplexPlus.map (etaleGEqIdComplex X M)) ≫
      (etaleGamma X).rightDerivedFunctorPlusUnit.app M := by
  have h1 := etaleLeray_hom_fac' (𝟙 X) M
  rw [etaleR1DerivedCompositionUnit_app] at h1
  simp only [Category.assoc] at h1
  rw [← etaleGEqIdUnderived, Functor.map_comp, Category.assoc, ← h1,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

theorem etaleGEqIdLeray_naturality {M M' : CochainComplex.Plus (EtaleAb X)} (a : M ⟶ M') :
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app M') ≫
      (etaleLeray (𝟙 X)).hom.app (DerivedCategory.Plus.Q.obj M') =
    ((etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app M) ≫
      (etaleLeray (𝟙 X)).hom.app (DerivedCategory.Plus.Q.obj M)) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) := by
  have h1 := (etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality a
  have h2 := (etaleLeray (𝟙 X)).hom.naturality (DerivedCategory.Plus.Q.map a)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2
  rw [← (etaleGamma X).rightDerivedFunctorPlus.map_comp_assoc, h1,
    (etaleGamma X).rightDerivedFunctorPlus.map_comp_assoc, h2, Category.assoc]

/-- **Leray for the identity.** `RΓ(X, (𝟙 X)_* M) → RΓ(X, R(𝟙 X)_* M) ≅ RΓ(X, M)` is `RΓ` of the
identification `(𝟙 X)_* M ⟶ M`. -/
theorem etaleGEqIdLeray (M : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app M) ≫
      (etaleLeray (𝟙 X)).hom.app (DerivedCategory.Plus.Q.obj M) =
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (etaleGEqIdComplex X M)) := by
  obtain ⟨n, hn⟩ := M.2
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective M n
  let L := (InjectiveObject.ι (EtaleAb X)).mapCochainComplexPlus.obj I
  have hI : IsIso ((etaleGamma X).rightDerivedFunctorPlusUnit.app
      ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.obj L)) := by
    let JI : InjectiveObject (EtaleAb X) ⥤ InjectiveObject (EtaleAb X) :=
      ObjectProperty.lift _ (InjectiveObject.ι _ ⋙ etaleDirectImage (𝟙 X) AddCommGrpCat.{u})
        (fun I => etaleDirectImage_injective (𝟙 X) I.obj I.property)
    change IsIso ((etaleGamma X).rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι (EtaleAb X)).mapCochainComplexPlus.obj (JI.mapCochainComplexPlus.obj I)))
    infer_instance
  have hL : (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app L) ≫
      (etaleLeray (𝟙 X)).hom.app (DerivedCategory.Plus.Q.obj L) =
      (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleGEqIdComplex X L)) := by
    rw [← cancel_epi ((etaleGamma X).rightDerivedFunctorPlusUnit.app
      ((etaleDirectImage (𝟙 X) AddCommGrpCat.{u}).mapCochainComplexPlus.obj L)),
      etaleGEqIdLeray_fac]
    have hn := (etaleGamma X).rightDerivedFunctorPlusUnit.naturality (etaleGEqIdComplex X L)
    dsimp only [Functor.comp_map] at hn
    exact hn
  have hT : IsIso ((etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a)) := by
    have : IsIso (DerivedCategory.Plus.Q.map a) := by
      apply Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb X))
      exact ha
    infer_instance
  rw [← cancel_mono ((etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a)),
    ← etaleGEqIdLeray_naturality, hL, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, etaleGEqIdComplex_naturality]

end IdentityLeray

section Galois

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]
  (C : EtaleGaloisCover π Γ)

variable (π) in
/-- The composite `V ↦ V ×_{U'} U' ↦ (V ×_{U'} U' ⟶ U)` is continuous (local instance). -/
local instance etaleGEqComposite_isContinuous (a : U' ⟶ U') :
    Functor.IsContinuous (etaleBaseChange a ⋙ etalePostcompose π)
      U'.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U'.smallEtaleTopology _

/-- The first projection `V ×_{U', act γ} U' ⟶ V`, a map over `U` since `act γ ≫ π = π`. -/
def etaleGEqFstApp (γ : Γ) (V : U'.Etale) :
    (etalePostcompose π).obj ((etaleBaseChange (C.act γ)).obj V) ⟶ (etalePostcompose π).obj V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom (C.act γ)) (by
    change pullback.fst V.hom (C.act γ) ≫ V.hom ≫ π = pullback.snd V.hom (C.act γ) ≫ π
    rw [pullback.condition_assoc, C.act_comp]) trivial

theorem etaleGEqFstApp_left (γ : Γ) (V : U'.Etale) :
    (etaleGEqFstApp C γ V).left = pullback.fst V.hom (C.act γ) :=
  rfl

/-- The first projections, as a natural transformation of functors `U'.Etale ⥤ U.Etale`. -/
def etaleGEqFst (γ : Γ) : etaleBaseChange (C.act γ) ⋙ etalePostcompose π ⟶ etalePostcompose π where
  app V := etaleGEqFstApp C γ V
  naturality V₁ V₂ g := by
    apply MorphismProperty.Over.Hom.ext
    exact (etaleBaseChange_isPullback_fst (C.act γ) g).w

/-- The map `π^{-1} F ⟶ (act γ)_* π^{-1} F`: on sections over `V` it is restriction along
`V ×_{U', act γ} U' ⟶ V`. -/
def etaleGEqUnit (γ : Γ) (F : EtaleAb U) :
    (etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F ⟶
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) :=
  (Functor.sheafPushforwardContinuousNatTrans (etaleGEqFst C γ) AddCommGrpCat.{u}
    U'.smallEtaleTopology U.smallEtaleTopology).app F

theorem etaleGEqUnit_app (γ : Γ) (F : EtaleAb U) (V : U'.Etale) :
    (etaleGEqUnit C γ F).hom.app (op V) = F.obj.map (etaleGEqFstApp C γ V).op :=
  rfl

omit [Etale π] in
theorem etaleGEq_sq (γ : Γ) : C.act γ ≫ π = π ≫ 𝟙 U := by
  rw [C.act_comp, Category.comp_id]

theorem etaleGEqCongr_left_fst {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    ((eqToIso (congrArg etaleBaseChange h)).inv.app W).left ≫ pullback.fst W.hom f =
      pullback.fst W.hom g := by
  subst h
  exact Category.id_comp _

theorem etaleGEqCongr_left_snd {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    ((eqToIso (congrArg etaleBaseChange h)).inv.app W).left ≫ pullback.snd W.hom f =
      pullback.snd W.hom g := by
  subst h
  exact Category.id_comp _

theorem etaleGEqBC_hom_inv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (B : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app B).left ≫ ((etaleBaseChangeComp f g).inv.app B).left =
      𝟙 _ :=
  congrArg (fun m => m.left) ((etaleBaseChangeComp f g).hom_inv_id_app B)

theorem etaleGEqBC_hom_fst {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (B : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app B).left ≫ pullback.fst (pullback.snd B.hom g) f ≫
      pullback.fst B.hom g = pullback.fst B.hom (f ≫ g) := by
  exact (congrArg (_ ≫ ·) (etaleTrBeta_fst f g B).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (etaleGEqBC_hom_inv f g B)).trans (Category.id_comp _)))

theorem etaleGEqBC_hom_snd {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (B : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app B).left ≫ pullback.snd (pullback.snd B.hom g) f =
      pullback.snd B.hom (f ≫ g) := by
  exact (congrArg (_ ≫ ·) (etaleTrBeta_snd f g B).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (etaleGEqBC_hom_inv f g B)).trans (Category.id_comp _)))

omit [Etale π] in
/-- The scheme-level identity behind `etaleGEqAct_scheme`, for abstract arrows with the
projection identities of the actual ones. -/
theorem etaleGEqAct_left (γ : Γ) (W : U.Etale)
    (A : pullback W.hom π ⟶ pullback (pullback.snd W.hom (𝟙 U)) π)
    (B : pullback (pullback.snd W.hom (𝟙 U)) π ⟶ pullback W.hom (π ≫ 𝟙 U))
    (Cm : pullback W.hom (π ≫ 𝟙 U) ⟶ pullback W.hom (C.act γ ≫ π))
    (D : pullback W.hom (C.act γ ≫ π) ⟶ pullback (pullback.snd W.hom π) (C.act γ))
    (hA1 : A ≫ pullback.fst (pullback.snd W.hom (𝟙 U)) π =
      pullback.fst W.hom π ≫ pullback.lift (𝟙 W.left) W.hom (by simp))
    (hA2 : A ≫ pullback.snd (pullback.snd W.hom (𝟙 U)) π = pullback.snd W.hom π)
    (hB1 : B ≫ pullback.fst W.hom (π ≫ 𝟙 U) =
      pullback.fst (pullback.snd W.hom (𝟙 U)) π ≫ pullback.fst W.hom (𝟙 U))
    (hB2 : B ≫ pullback.snd W.hom (π ≫ 𝟙 U) = pullback.snd (pullback.snd W.hom (𝟙 U)) π)
    (hC1 : Cm ≫ pullback.fst W.hom (C.act γ ≫ π) = pullback.fst W.hom (π ≫ 𝟙 U))
    (hC2 : Cm ≫ pullback.snd W.hom (C.act γ ≫ π) = pullback.snd W.hom (π ≫ 𝟙 U))
    (hD1 : D ≫ pullback.fst (pullback.snd W.hom π) (C.act γ) ≫ pullback.fst W.hom π =
      pullback.fst W.hom (C.act γ ≫ π))
    (hD2 : D ≫ pullback.snd (pullback.snd W.hom π) (C.act γ) = pullback.snd W.hom (C.act γ ≫ π)) :
    A ≫ B ≫ Cm ≫ D ≫ pullback.fst (pullback.snd W.hom π) (C.act γ) = etaleGalActLeft C γ W := by
  apply pullback.hom_ext
  · rw [etaleGalActLeft_fst]
    simp only [Category.assoc]
    rw [hD1, hC1, hB1, reassoc_of% hA1, pullback.lift_fst, Category.comp_id]
  · rw [etaleGalActLeft_snd]
    simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% hD2, reassoc_of% hC2, reassoc_of% hB2, reassoc_of% hA2]

/-- The scheme-level identity behind `etaleGEqUnit_pushforward`. -/
theorem etaleGEqAct_scheme (γ : Γ) (W : U.Etale) :
    (etalePostcompose π).map ((etaleBaseChange π).map (etaleGEqIdBaseChangeApp U W)) ≫
      (etalePostcompose π).map ((etaleBaseChangeComp π (𝟙 U)).inv.app W) ≫
      (etalePostcompose π).map ((eqToIso (congrArg etaleBaseChange (etaleGEq_sq C γ))).inv.app W) ≫
      (etalePostcompose π).map ((etaleBaseChangeComp (C.act γ) π).hom.app W) ≫
      etaleGEqFstApp C γ ((etaleBaseChange π).obj W) = (etaleGalAct C γ).app W := by
  apply MorphismProperty.Over.Hom.ext
  have hA1 := (etaleBaseChange_isPullback_fst π (etaleGEqIdBaseChangeApp U W)).w
  have hA2 := MorphismProperty.Over.w ((etaleBaseChange π).map (etaleGEqIdBaseChangeApp U W))
  exact etaleGEqAct_left C γ W _ _ _ _ hA1 hA2 (etaleTrBeta_fst π (𝟙 U) W)
    (etaleTrBeta_snd π (𝟙 U) W) (etaleGEqCongr_left_fst (etaleGEq_sq C γ) W)
    (etaleGEqCongr_left_snd (etaleGEq_sq C γ) W) (etaleGEqBC_hom_fst (C.act γ) π W)
    (etaleGEqBC_hom_snd (C.act γ) π W)

/-- **Sheaf-level equivariance.** Applying `π_*` to `π^{-1} F ⟶ (act γ)_* π^{-1} F` and
identifying `π_* (act γ)_* = (act γ ≫ π)_* = (π ≫ 𝟙)_* = (𝟙 U)_* π_* = π_*` gives the action of
`γ` on `π_* π^{-1} F` (restriction along `1 ×_U act γ`). -/
theorem etaleGEqUnit_pushforward (γ : Γ) (F : EtaleAb U) :
    (etaleDirectImage π AddCommGrpCat.{u}).map (etaleGEqUnit C γ F) ≫
      (etaleR1PushSquareIso (𝟙 U) (C.act γ) π π (etaleGEq_sq C γ)).hom.app
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ≫
      (etaleGEqIdDirectImage U).app ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) =
    etaleGalSheafAct C γ F := by
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app, etaleR1PushSquareIso_hom_app_app,
    etaleGEqIdDirectImage_app, etaleGalSheafAct_hom_app, ← etaleGEqAct_scheme C γ W]
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rfl

/-- A bookkeeping identity in an arbitrary pair of categories, used for one-term complexes. -/
theorem etaleGEq_abstract {A B : Type*} [Category A] [Category B] (Q : A ⥤ A) (P : A ⥤ B)
    (P' : B ⥤ B) (push : Q ⋙ P ⟶ P ⋙ P') (ι : P' ⟶ 𝟭 B) {X₀ G Y₁ : A} {Y' : B}
    (e : X₀ ≅ G) (e₁ : Y₁ ≅ Q.obj G) (e' : Y' ≅ P.obj G) (φ : G ⟶ Q.obj G) :
    P.map (e.hom ≫ φ ≫ e₁.inv) ≫ P.map (e₁.hom ≫ Q.map e.inv) ≫ (𝟙 _ ≫ push.app X₀) ≫
        ι.app (P.obj X₀) ≫ P.map e.hom ≫ e'.inv =
      (P.map e.hom ≫ e'.inv) ≫ e'.hom ≫ (P.map φ ≫ push.app G ≫ ι.app (P.obj G)) ≫ e'.inv := by
  have h1 := push.naturality e.inv
  have h2 := ι.naturality (P.map e.inv)
  dsimp only [Functor.comp_map, Functor.id_map] at h1 h2
  simp only [Functor.map_comp, Category.assoc, Category.id_comp, Iso.inv_hom_id_map_assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, reassoc_of% h2, Iso.inv_hom_id_map_assoc]

theorem etaleGEqDegZeroMap_f (X : Scheme.{u}) {A B : EtaleAb X} (a : A ⟶ B) :
    (etaleSheafInDegreeZeroMap X a).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ a ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv :=
  HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 a

theorem etaleGEqDegZeroIso_hom_f {X Y : Scheme.{u}} (f : X ⟶ Y) (A : EtaleAb X) :
    (etaleDirectImageDegreeZeroIso f A).hom.hom.f 0 =
      (etaleDirectImage f AddCommGrpCat.{u}).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((etaleDirectImage f AddCommGrpCat.{u}).obj A)).inv :=
  HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ 0 A

theorem etaleGEqDegZeroIso_inv_f {X Y : Scheme.{u}} (f : X ⟶ Y) (A : EtaleAb X) :
    (etaleDirectImageDegreeZeroIso f A).inv.hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((etaleDirectImage f AddCommGrpCat.{u}).obj A)).hom ≫
        (etaleDirectImage f AddCommGrpCat.{u}).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv :=
  HomologicalComplex.singleMapHomologicalComplex_inv_app_self _ _ 0 A

/-- The map `etaleGEqUnit` on one-term complexes, with target `(act γ)_*` of the one-term
complex. -/
def etaleGEqUnitComplex (γ : Γ) (F : EtaleAb U) :
    etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F) ⟶
      (etaleDirectImage (C.act γ) AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) :=
  etaleSheafInDegreeZeroMap U' (etaleGEqUnit C γ F) ≫
    (etaleDirectImageDegreeZeroIso (C.act γ)
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv

/-- The complex-level form of `etaleGEqUnit_pushforward` on one-term complexes. -/
theorem etaleGEqUnit_complex (γ : Γ) (F : EtaleAb U) :
    (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleGEqUnitComplex C γ F) ≫
      (etaleR1PushSquareComplexIso (𝟙 U) (C.act γ) π π (etaleGEq_sq C γ)).hom.app
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      etaleGEqIdComplex U ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleDirectImageDegreeZeroIso π ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
    (etaleDirectImageDegreeZeroIso π ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
      etaleSheafInDegreeZeroMap U (etaleGalSheafAct C γ F) := by
  dsimp only [etaleGEqUnitComplex]
  apply ObjectProperty.hom_ext
  refine HomologicalComplex.to_single_hom_ext (V := EtaleAb U) (j := 0) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    Functor.mapCochainComplexPlus_map_hom, Functor.mapHomologicalComplex_map_f,
    etaleR1PushSquareComplexIso, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
    etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f, Iso.symm_hom,
    etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f, etaleGEqIdComplex_hom_f,
    Category.comp_id, Functor.map_comp]
  rw [etaleGEqDegZeroMap_f, etaleGEqDegZeroMap_f, etaleGEqDegZeroIso_hom_f,
    etaleGEqDegZeroIso_inv_f, ← etaleGEqUnit_pushforward]
  exact etaleGEq_abstract (etaleDirectImage (C.act γ) AddCommGrpCat.{u})
    (etaleDirectImage π AddCommGrpCat.{u}) (etaleDirectImage (𝟙 U) AddCommGrpCat.{u})
    (etaleR1PushSquareIso (𝟙 U) (C.act γ) π π (etaleGEq_sq C γ)).hom (etaleGEqIdDirectImage U)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((etaleDirectImage π AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
    (etaleGEqUnit C γ F)

/-- **The Galois action on `RΓ(U', π^{-1} F)`.** For `γ : Γ`, the composite
`RΓ(U', π^{-1} F) → RΓ(U', (act γ)_* π^{-1} F) → RΓ(U', R(act γ)_* π^{-1} F) ≅ RΓ(U', π^{-1} F)`
of `RΓ` of `etaleGEqUnit` (restriction along the first projections
`V ×_{U', act γ} U' ⟶ V`) and the Leray isomorphism of the automorphism `act γ`. -/
def etaleGEqAct (γ : Γ) (F : EtaleAb U) :
    (etaleGamma U').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ⟶
      (etaleGamma U').rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) :=
  (etaleGamma U').rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F)) ≫
    (etaleGamma U').rightDerivedFunctorPlus.map
      ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
    (etaleLeray (C.act γ)).hom.app (DerivedCategory.Plus.Q.obj
      (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))

/-- **E1: the Shapiro isomorphism is `Γ`-equivariant.** Under
`etaleR1Shapiro : RΓ(U', π^{-1} F) ≅ RΓ(U, π_* π^{-1} F)`, the Galois action `etaleGEqAct C γ F`
on the left corresponds to `RΓ(U, −)` of `etaleGalSheafAct C γ F` (the action of the same `γ`,
not `γ⁻¹`, on `π_* π^{-1} F`: restriction along `1 ×_U act γ`). -/
theorem etaleGEqAct_shapiro (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (γ : Γ) (F : EtaleAb U) :
    etaleGEqAct C γ F ≫
        (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
      (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
        (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap U (etaleGalSheafAct C γ F))) := by
  have key := etaleR1UpperComposite_eq_lower (𝟙 U) (C.act γ) π π (etaleGEq_sq C γ) hπ hπ
    (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))
  have := etaleR1DirectImage_unit_isIso π hπ
    (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))
  have := etaleR1DirectImage_unit_isIso π hπ
    ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).mapCochainComplexPlus.obj
      (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
  have h3 := (etaleLeray π).inv.naturality (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F))
  have h4 := (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality
    (etaleGEqUnitComplex C γ F)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h3 h4
  have h4' : (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F)) ≫
        inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage (C.act γ) AddCommGrpCat.{u}).mapCochainComplexPlus.obj
            (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))) =
      inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
        DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map
          (etaleGEqUnitComplex C γ F)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h4, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hupper : etaleGEqAct C γ F ≫
      (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
      (etaleGamma U').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleGEqUnitComplex C γ F)) ≫
      etaleR1UpperComposite (C.act γ) π hπ
        (etaleSheafInDegreeZero U' ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleDirectImageDegreeZeroIso π ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom) := by
    dsimp only [etaleGEqAct, etaleR1Shapiro, etaleR1UpperComposite]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
      Category.assoc, Functor.map_comp]
  rw [hupper, key]
  dsimp only [etaleR1LowerComposite, etaleR1Shapiro]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
    Category.assoc, Functor.map_comp]
  rw [reassoc_of% (etaleGEqIdLeray U _), reassoc_of% h3, ← Functor.map_comp_assoc, h4']
  have hc := congrArg (fun t => (etaleGamma U).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map t)) (etaleGEqUnit_complex C γ F)
  simp only [Functor.map_comp] at hc
  simp only [Functor.map_comp, Category.assoc]
  rw [hc]

/-- E1 in conjugation form: `etaleGEqAct C γ F` is `RΓ(U, etaleGalSheafAct C γ F)` transported
along the Shapiro isomorphism. -/
theorem etaleGEqAct_eq (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (γ : Γ) (F : EtaleAb U) :
    etaleGEqAct C γ F =
      (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
        (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap U (etaleGalSheafAct C γ F))) ≫
        (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).inv := by
  rw [← Category.assoc, ← etaleGEqAct_shapiro C hπ γ F, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The unit acts trivially on `RΓ(U', π^{-1} F)`. -/
theorem etaleGEqAct_one (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (F : EtaleAb U) : etaleGEqAct C 1 F = 𝟙 _ := by
  rw [etaleGEqAct_eq C hπ, etaleGalSheafAct_one]
  erw [etaleSheafInDegreeZeroMap_id]
  simp

/-- **Right action.** On `RΓ(U', π^{-1} F)`, acting by `γ * δ` is acting by `γ` and then by
`δ`, as for `etaleGalSheafAct` (`etaleGalSheafAct_mul`). -/
theorem etaleGEqAct_mul (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (γ δ : Γ) (F : EtaleAb U) :
    etaleGEqAct C (γ * δ) F = etaleGEqAct C γ F ≫ etaleGEqAct C δ F := by
  rw [etaleGEqAct_eq C hπ, etaleGEqAct_eq C hπ, etaleGEqAct_eq C hπ, etaleGalSheafAct_mul,
    etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Galois

section ActIso

variable {U' U : Scheme.{u}} {π : U' ⟶ U} {Γ : Type} [Group Γ] [Finite Γ]

/-- `act γ` is an automorphism, with inverse `act γ⁻¹`. -/
theorem etaleGEqAct_isIso (C : EtaleGaloisCover π Γ) (γ : Γ) : IsIso (C.act γ) :=
  ⟨⟨C.act γ⁻¹, by rw [← C.act_mul, inv_mul_cancel, C.act_one],
    by rw [← C.act_mul, mul_inv_cancel, C.act_one]⟩⟩

/-- `act γ` is étale, being an isomorphism. -/
instance etaleGEqAct_etale (C : EtaleGaloisCover π Γ) (γ : Γ) : Etale (C.act γ) := by
  have := etaleGEqAct_isIso C γ
  infer_instance

end ActIso

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance etaleGEqHasFiniteBiproducts (X : Scheme.{u}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem etaleGEq_comp_left {X : Scheme.{u}} {A B C : X.Etale} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).left = f.left ≫ g.left :=
  rfl

theorem etaleGEq_postcompose_map_left {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] {A B : X.Etale}
    (f : A ⟶ B) : ((etalePostcompose j).map f).left = f.left :=
  rfl

section Tower

variable {U'' U' U : Scheme.{u}} {ρ : U'' ⟶ U'} {π : U' ⟶ U} [Etale ρ] [Etale π]
  {Γ'' Γ : Type} [Group Γ''] [Group Γ] [Finite Γ''] [Finite Γ]
  (C'' : EtaleGaloisCover (ρ ≫ π) Γ'') (C : EtaleGaloisCover π Γ) (q : Γ'' →* Γ)
  (hq : ∀ δ, C''.act δ ≫ ρ = ρ ≫ C.act (q δ))

/-- The section `x ↦ (act'' δ x, x)` of the second projection
`U'' ×_{ρ, U', ρ ≫ act γ} U'' ⟶ U''`, for `q δ = γ`. -/
def etaleGEqSec (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) : U'' ⟶ pullback ρ (ρ ≫ C.act γ) :=
  pullback.lift (C''.act δ.1) (𝟙 U'') (by rw [Category.id_comp, hq, δ.2])

omit [Etale ρ] [Etale π] in
@[reassoc]
theorem etaleGEqSec_fst (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) :
    etaleGEqSec C'' C q hq γ δ ≫ pullback.fst ρ (ρ ≫ C.act γ) = C''.act δ.1 :=
  pullback.lift_fst _ _ _

omit [Etale ρ] [Etale π] in
@[reassoc]
theorem etaleGEqSec_snd (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) :
    etaleGEqSec C'' C q hq γ δ ≫ pullback.snd ρ (ρ ≫ C.act γ) = 𝟙 U'' :=
  pullback.lift_snd _ _ _

/-- The sections are étale (sections of an étale map). -/
instance etaleGEqSec_etale (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) :
    Etale (etaleGEqSec C'' C q hq γ δ) := by
  have : Etale (etaleGEqSec C'' C q hq γ δ ≫ pullback.snd ρ (ρ ≫ C.act γ)) := by
    rw [etaleGEqSec_snd]
    infer_instance
  exact Etale.of_comp _ (pullback.snd ρ (ρ ≫ C.act γ))

omit [Etale ρ] [Etale π] in
theorem etaleGEqSwap_w (γ : Γ) :
    pullback.snd ρ (ρ ≫ C.act γ) ≫ ρ ≫ π = pullback.fst ρ (ρ ≫ C.act γ) ≫ ρ ≫ π := by
  rw [pullback.condition_assoc, Category.assoc, C.act_comp]

/-- `U'' ×_{ρ, U', ρ ≫ act γ} U'' ⟶ U'' ×_U U''`, `(x₁, x₂) ↦ (x₂, x₁)`. -/
def etaleGEqSwap (γ : Γ) : pullback ρ (ρ ≫ C.act γ) ⟶ pullback (ρ ≫ π) (ρ ≫ π) :=
  pullback.lift (pullback.snd ρ (ρ ≫ C.act γ)) (pullback.fst ρ (ρ ≫ C.act γ))
    (etaleGEqSwap_w C γ)

omit [Etale ρ] [Etale π] in
theorem etaleGEqSec_swap (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) :
    etaleGEqSec C'' C q hq γ δ ≫ etaleGEqSwap C γ = etaleGalSection C'' δ.1 := by
  apply pullback.hom_ext
  · rw [Category.assoc, etaleGEqSwap, pullback.lift_fst, etaleGEqSec_snd, etaleGalSection_fst]
  · rw [Category.assoc, etaleGEqSwap, pullback.lift_snd, etaleGEqSec_fst, etaleGalSection_snd]

omit [Etale ρ] [Etale π] in
/-- The sections have disjoint images. -/
theorem etaleGEqSec_disjoint (γ : Γ) (i j : {δ : Γ'' // q δ = γ}) (a b : U'')
    (h : etaleGEqSec C'' C q hq γ i a = etaleGEqSec C'' C q hq γ j b) : i = j := by
  apply Subtype.ext
  apply etaleGalSection_disjoint C'' i.1 j.1 a b
  rw [← etaleGEqSec_swap C'' C q hq γ i, ← etaleGEqSec_swap C'' C q hq γ j,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]

omit [Etale ρ] [Etale π] in
/-- The sections cover. -/
theorem etaleGEqSec_cover (γ : Γ) (x : (pullback ρ (ρ ≫ C.act γ) : Scheme.{u})) :
    ∃ δ y, etaleGEqSec C'' C q hq γ δ y = x := by
  obtain ⟨δ, y, hy⟩ := etaleGalSection_cover C'' (etaleGEqSwap C γ x)
  obtain ⟨z, hz1, hz2⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (etaleGEqSwap C γ) (etaleGalSection C'' δ)) x y hy.symm
  have h1 : pullback.fst (etaleGEqSwap C γ) (etaleGalSection C'' δ) ≫
      pullback.snd ρ (ρ ≫ C.act γ) = pullback.snd (etaleGEqSwap C γ) (etaleGalSection C'' δ) := by
    have := congrArg (· ≫ pullback.fst (ρ ≫ π) (ρ ≫ π))
      (pullback.condition (f := etaleGEqSwap C γ) (g := etaleGalSection C'' δ))
    simpa [etaleGEqSwap] using this
  have h2 : pullback.fst (etaleGEqSwap C γ) (etaleGalSection C'' δ) ≫
      pullback.fst ρ (ρ ≫ C.act γ) =
        pullback.snd (etaleGEqSwap C γ) (etaleGalSection C'' δ) ≫ C''.act δ := by
    have := congrArg (· ≫ pullback.snd (ρ ≫ π) (ρ ≫ π))
      (pullback.condition (f := etaleGEqSwap C γ) (g := etaleGalSection C'' δ))
    simpa [etaleGEqSwap] using this
  have hqδ : q δ = γ := by
    let t := pullback.snd (etaleGEqSwap C γ) (etaleGalSection C'' δ) ≫ ρ
    have ht : t ≫ etaleGalSection C (q δ) = t ≫ etaleGalSection C γ := by
      apply pullback.hom_ext
      · simp
      · simp only [t, Category.assoc, etaleGalSection_snd]
        rw [← hq, ← reassoc_of% h2, pullback.condition, ← reassoc_of% h1]
    apply etaleGalSection_disjoint C (q δ) γ (t z) (t z)
    rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]
  refine ⟨⟨δ, hqδ⟩, y, ?_⟩
  have hfac : pullback.fst (etaleGEqSwap C γ) (etaleGalSection C'' δ) =
      pullback.snd (etaleGEqSwap C γ) (etaleGalSection C'' δ) ≫ etaleGEqSec C'' C q hq γ ⟨δ, hqδ⟩ := by
    apply pullback.hom_ext
    · rw [Category.assoc, etaleGEqSec_fst, h2]
    · rw [Category.assoc, etaleGEqSec_snd, Category.comp_id, h1]
  rw [← hz1, ← hz2, ← Scheme.Hom.comp_apply, ← hfac]

omit [Etale π] in
/-- **Base change and splitting of the trace of `ρ`.** Restricted along `ρ ≫ act γ`, the trace
`ρ_* ρ^{-1} G ⟶ G` is, after base change to `U'' ×_{ρ, U', ρ ≫ act γ} U'' ⟶ U''`, the sum over
the sections `x ↦ (act'' δ x, x)`, `q δ = γ`. -/
theorem etaleGEqTowerTrace [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (γ : Γ)
    (h₂ : IsIso (etaleR1ShriekToStar (pullback.snd ρ (ρ ≫ C.act γ)))) (G : EtaleAb U') :
    (etaleOrdinaryRestriction (ρ ≫ C.act γ) AddCommGrpCat.{u}).map ((etaleR1Trace ρ hρ).app G) =
      (etaleR1DirectImageBaseChange ρ (ρ ≫ C.act γ) (pullback.fst ρ (ρ ≫ C.act γ))
          (pullback.snd ρ (ρ ≫ C.act γ)) (IsPullback.of_hasPullback _ _)).hom.app
          ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj G) ≫
        (etaleDirectImage (pullback.snd ρ (ρ ≫ C.act γ)) AddCommGrpCat.{u}).map
          (etaleTrSquareRestrictionIso ρ (ρ ≫ C.act γ) (pullback.fst ρ (ρ ≫ C.act γ))
            (pullback.snd ρ (ρ ≫ C.act γ)) (IsPullback.of_hasPullback _ _) G).hom ≫
        etaleR1Comparison (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGEqSec C'' C q hq γ)
          (etaleGEqSec_snd C'' C q hq γ) _ ≫
        biproduct.desc (fun δ => (etaleTrSectionIso (pullback.snd ρ (ρ ≫ C.act γ))
          (etaleGEqSec C'' C q hq γ) (etaleGEqSec_snd C'' C q hq γ) δ
          ((etaleOrdinaryRestriction (ρ ≫ C.act γ) AddCommGrpCat.{u}).obj G)).hom) := by
  rw [← etaleTrTrace_baseChange ρ (ρ ≫ C.act γ) (pullback.fst _ _) (pullback.snd _ _)
    (IsPullback.of_hasPullback _ _) hρ h₂ G,
    etaleTrTrace_split_comp (pullback.snd _ _) (etaleGEqSec C'' C q hq γ)
      (etaleGEqSec_snd C'' C q hq γ) h₂ (etaleGEqSec_cover C'' C q hq γ)
      (etaleGEqSec_disjoint C'' C q hq γ)]

theorem etaleGEqDirectImage_map_app {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : EtaleAb X} (φ : A ⟶ B)
    (W : Y.Etale) :
    ((etaleDirectImage f AddCommGrpCat.{u}).map φ).hom.app (op W) =
      φ.hom.app (op ((etaleBaseChange f).obj W)) :=
  rfl

/-- `(ρ ≫ π)_♯ V ⟶ π_♯ (ρ ≫ act γ)_♯ V`, the identity on `V`. -/
def etaleGEqTwist (γ : Γ) (V : U''.Etale) :
    (etalePostcompose (ρ ≫ π)).obj V ⟶
      (etalePostcompose π).obj ((etalePostcompose (ρ ≫ C.act γ)).obj V) :=
  MorphismProperty.Over.homMk (𝟙 V.left) (by
    change 𝟙 V.left ≫ (V.hom ≫ ρ ≫ C.act γ) ≫ π = V.hom ≫ ρ ≫ π
    rw [Category.id_comp, Category.assoc, Category.assoc, C.act_comp]) trivial

/-- The graph `(1, h ≫ ρ ≫ act γ) : V ⟶ V ×_U U'` as a map of étale `U'`-schemes. -/
def etaleGEqGraphB (γ : Γ) (V : U''.Etale) :
    (etalePostcompose (ρ ≫ C.act γ)).obj V ⟶
      (etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj V) :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) (V.hom ≫ ρ ≫ C.act γ) (by
    change 𝟙 V.left ≫ V.hom ≫ ρ ≫ π = (V.hom ≫ ρ ≫ C.act γ) ≫ π
    rw [Category.id_comp, Category.assoc, Category.assoc, C.act_comp]))
    (pullback.lift_snd _ _ _) trivial

omit [Etale ρ] [Etale π] in
theorem etaleGEqK_left (γ : Γ) (V : U''.Etale) (I : V.left ⟶ V.left) (hI : I = 𝟙 _)
    (Gr : V.left ⟶ pullback ((V.hom ≫ ρ) ≫ π) π)
    (hG1 : Gr ≫ pullback.fst ((V.hom ≫ ρ) ≫ π) π = 𝟙 _)
    (hG2 : Gr ≫ pullback.snd ((V.hom ≫ ρ) ≫ π) π = (V.hom ≫ ρ) ≫ C.act γ)
    (m : pullback ((V.hom ≫ ρ) ≫ π) π ⟶ pullback (V.hom ≫ ρ ≫ π) π)
    (hm1 : m ≫ pullback.fst (V.hom ≫ ρ ≫ π) π = pullback.fst ((V.hom ≫ ρ) ≫ π) π ≫ 𝟙 V.left)
    (hm2 : m ≫ pullback.snd (V.hom ≫ ρ ≫ π) π = pullback.snd ((V.hom ≫ ρ) ≫ π) π)
    (J : V.left ⟶ V.left) (hJ : J = 𝟙 _) :
    I ≫ Gr ≫ m =
      J ≫ pullback.lift (𝟙 V.left) (V.hom ≫ ρ ≫ C.act γ) (by
        rw [Category.id_comp, Category.assoc, Category.assoc, C.act_comp]) := by
  subst hI hJ
  apply pullback.hom_ext
  · rw [Category.id_comp, Category.id_comp, Category.assoc, hm1, ← Category.assoc, hG1,
      pullback.lift_fst]
    exact Category.id_comp _
  · rw [Category.id_comp, Category.id_comp, Category.assoc, hm2, hG2, pullback.lift_snd,
      Category.assoc]

/-- The graph of `act γ` at `ρ_♯ V`, followed by `π_* ` of `ρ_♯ π_♯ ⟶ (ρ ≫ π)_♯`, is the graph
`(1, h ≫ ρ ≫ act γ)`. -/
theorem etaleGEqK (γ : Γ) (V : U''.Etale) :
    etaleTrCompHom ρ π V ≫ (etaleGalGraph C γ).app ((etalePostcompose ρ).obj V) ≫
        (etalePostcompose π).map ((etaleBaseChange π).map (etaleTrCompInv ρ π V)) =
      etaleGEqTwist C γ V ≫ (etalePostcompose π).map (etaleGEqGraphB C γ V) := by
  apply MorphismProperty.Over.Hom.ext
  simp only [etaleGEq_comp_left, etaleGEq_postcompose_map_left]
  exact etaleGEqK_left C γ V _ rfl _ (etaleGalGraphLeft_fst C γ ((etalePostcompose ρ).obj V))
    (etaleGalGraphLeft_snd C γ ((etalePostcompose ρ).obj V)) _
    (etaleBaseChange_isPullback_fst π (etaleTrCompInv ρ π V)).w
    (MorphismProperty.Over.w ((etaleBaseChange π).map (etaleTrCompInv ρ π V))) _ rfl

/-- Composites with identities, in the shape of `etaleGEqPhi`. -/
theorem etaleGEq_ids {V₀ P₁ P₂ P₃ P₄ : Scheme.{u}} (I₁ I₂ I₃ : V₀ ⟶ V₀) (A : V₀ ⟶ P₁)
    (I₄ I₅ I₆ I₇ : P₁ ⟶ P₁) (D : P₁ ⟶ P₂) (E : P₂ ⟶ P₃) (H : P₃ ⟶ P₄) (I₈ : P₄ ⟶ P₄)
    (h₁ : I₁ = 𝟙 _) (h₂ : I₂ = 𝟙 _) (h₃ : I₃ = 𝟙 _) (h₄ : I₄ = 𝟙 _) (h₅ : I₅ = 𝟙 _)
    (h₆ : I₆ = 𝟙 _) (h₇ : I₇ = 𝟙 _) (h₈ : I₈ = 𝟙 _) :
    I₁ ≫ I₂ ≫ I₃ ≫ A ≫ I₄ ≫ I₅ ≫ I₆ ≫ I₇ ≫ D ≫ E ≫ H ≫ I₈ = A ≫ D ≫ E ≫ H := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [Category.id_comp, Category.comp_id]

omit [Etale ρ] [Etale π] in
theorem etaleGEqTower_left (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) (V : U''.Etale)
    (A : V.left ⟶ pullback V.hom (pullback.snd ρ (ρ ≫ C.act γ)))
    (D : pullback V.hom (pullback.snd ρ (ρ ≫ C.act γ)) ⟶ pullback (V.hom ≫ ρ ≫ C.act γ) ρ)
    (E : pullback (V.hom ≫ ρ ≫ C.act γ) ρ ⟶ pullback (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ)
    (H : pullback (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ ⟶ pullback (V.hom ≫ ρ ≫ π) (ρ ≫ π))
    (gl : V.left ⟶ pullback (V.hom ≫ ρ ≫ π) π)
    (hA1 : A ≫ pullback.fst V.hom (pullback.snd ρ (ρ ≫ C.act γ)) = 𝟙 _)
    (hA2 : A ≫ pullback.snd V.hom (pullback.snd ρ (ρ ≫ C.act γ)) =
      V.hom ≫ etaleGEqSec C'' C q hq γ δ)
    (hD1 : D ≫ pullback.fst (V.hom ≫ ρ ≫ C.act γ) ρ =
      pullback.fst V.hom (pullback.snd ρ (ρ ≫ C.act γ)))
    (hD2 : D ≫ pullback.snd (V.hom ≫ ρ ≫ C.act γ) ρ =
      pullback.snd V.hom (pullback.snd ρ (ρ ≫ C.act γ)) ≫ pullback.fst ρ (ρ ≫ C.act γ))
    (hE1 : E ≫ pullback.fst (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ =
      pullback.fst (V.hom ≫ ρ ≫ C.act γ) ρ ≫ gl)
    (hE2 : E ≫ pullback.snd (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ =
      pullback.snd (V.hom ≫ ρ ≫ C.act γ) ρ)
    (hg1 : gl ≫ pullback.fst (V.hom ≫ ρ ≫ π) π = 𝟙 _)
    (hH1 : H ≫ pullback.fst (V.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.fst (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ ≫ pullback.fst (V.hom ≫ ρ ≫ π) π)
    (hH2 : H ≫ pullback.snd (V.hom ≫ ρ ≫ π) (ρ ≫ π) =
      pullback.snd (pullback.snd (V.hom ≫ ρ ≫ π) π) ρ) :
    A ≫ D ≫ E ≫ H = etaleGalGraphLeft C'' δ.1 V := by
  apply pullback.hom_ext
  · rw [etaleGalGraphLeft_fst]
    simp only [Category.assoc]
    rw [hH1, reassoc_of% hE1, hg1, Category.comp_id, hD1, hA1]
  · rw [etaleGalGraphLeft_snd]
    simp only [Category.assoc]
    rw [hH2, hE2, hD2, reassoc_of% hA2, etaleGEqSec_fst]

/-- The scheme-level identity behind `etaleGEqTower_term`: the composite of all restriction maps
occurring in the `δ`-summand is the graph `(1, h ≫ act'' δ)` of `C''`. -/
theorem etaleGEqPhi (γ : Γ) (δ : {δ : Γ'' // q δ = γ}) (V : U''.Etale) :
    etaleGEqTwist C γ V ≫
      (etalePostcompose π).map ((etalePostcompose (ρ ≫ C.act γ)).map
        (etaleTrIdHom (etaleGEqSec C'' C q hq γ δ ≫ pullback.snd ρ (ρ ≫ C.act γ))
          (etaleGEqSec_snd C'' C q hq γ δ) V)) ≫
      (etalePostcompose π).map ((etalePostcompose (ρ ≫ C.act γ)).map
        (etaleTrCompHom (etaleGEqSec C'' C q hq γ δ) (pullback.snd ρ (ρ ≫ C.act γ)) V)) ≫
      (etalePostcompose π).map ((etalePostcompose (ρ ≫ C.act γ)).map
        ((etalePostcompose (pullback.snd ρ (ρ ≫ C.act γ))).map
          (etaleR1SectionArrow (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGEqSec C'' C q hq γ δ)
            (etaleGEqSec_snd C'' C q hq γ δ) V))) ≫
      (etalePostcompose π).map (etaleTrCompInv (pullback.snd ρ (ρ ≫ C.act γ)) (ρ ≫ C.act γ)
        ((etaleBaseChange (pullback.snd ρ (ρ ≫ C.act γ))).obj V)) ≫
      (etalePostcompose π).map ((etaleTrPostcomposeEq (pullback.fst ρ (ρ ≫ C.act γ) ≫ ρ)
        (pullback.snd ρ (ρ ≫ C.act γ) ≫ ρ ≫ C.act γ)
        (IsPullback.of_hasPullback ρ (ρ ≫ C.act γ)).w).inv.app
          ((etaleBaseChange (pullback.snd ρ (ρ ≫ C.act γ))).obj V)) ≫
      (etalePostcompose π).map (etaleTrCompHom (pullback.fst ρ (ρ ≫ C.act γ)) ρ
        ((etaleBaseChange (pullback.snd ρ (ρ ≫ C.act γ))).obj V)) ≫
      (etalePostcompose π).map ((etalePostcompose ρ).map
        ((Iso.refl (etaleBaseChange (pullback.snd ρ (ρ ≫ C.act γ)) ⋙
          etalePostcompose (pullback.fst ρ (ρ ≫ C.act γ)))).hom.app V)) ≫
      (etalePostcompose π).map ((etalePostcompose ρ).map
        ((etaleR1BaseChangePostcomposeIso ρ (ρ ≫ C.act γ) (pullback.fst ρ (ρ ≫ C.act γ))
          (pullback.snd ρ (ρ ≫ C.act γ)) (IsPullback.of_hasPullback ρ (ρ ≫ C.act γ))).hom.app V)) ≫
      (etalePostcompose π).map ((etalePostcompose ρ).map
        ((etaleBaseChange ρ).map (etaleGEqGraphB C γ V))) ≫
      (etalePostcompose π).map ((etalePostcompose ρ).map
        ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))) ≫
      etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V)) =
    (etaleGalGraph C'' δ.1).app V := by
  apply MorphismProperty.Over.Hom.ext
  simp only [etaleGEq_comp_left, etaleGEq_postcompose_map_left]
  exact (etaleGEq_ids _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl).trans
    (etaleGEqTower_left C'' C q hq γ δ V _ _ _ _ _
      (etaleR1Lift_fst _ _ (etaleGEqSec_snd C'' C q hq γ δ) V.hom)
      (etaleR1Lift_snd _ _ (etaleGEqSec_snd C'' C q hq γ δ) V.hom)
      (IsPullback.isoPullback_hom_fst (etaleR1_isPullback_paste ρ (ρ ≫ C.act γ)
        (pullback.fst ρ (ρ ≫ C.act γ)) (pullback.snd ρ (ρ ≫ C.act γ))
        (IsPullback.of_hasPullback ρ (ρ ≫ C.act γ)) V.hom))
      (IsPullback.isoPullback_hom_snd (etaleR1_isPullback_paste ρ (ρ ≫ C.act γ)
        (pullback.fst ρ (ρ ≫ C.act γ)) (pullback.snd ρ (ρ ≫ C.act γ))
        (IsPullback.of_hasPullback ρ (ρ ≫ C.act γ)) V.hom))
      (etaleBaseChange_isPullback_fst ρ (etaleGEqGraphB C γ V)).w
      (MorphismProperty.Over.w ((etaleBaseChange ρ).map (etaleGEqGraphB C γ V)))
      (pullback.lift_fst _ _ _)
      (etaleTrBeta_fst ρ π _) (etaleTrBeta_snd ρ π _))

/-- The `δ`-summand, evaluated on sections over `V`, is the `δ`-component of `C''`. -/
theorem etaleGEqTower_term (γ : Γ) (F : EtaleAb U) (δ : {δ : Γ'' // q δ = γ}) (V : U''.Etale)
    (x : ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj
      ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F))).obj.obj (op V)) :
    F.obj.map (etaleGEqTwist C γ V).op (((etaleR1DirectImageBaseChange ρ (ρ ≫ C.act γ) (pullback.fst ρ (ρ ≫ C.act γ))
          (pullback.snd ρ (ρ ≫ C.act γ)) (IsPullback.of_hasPullback _ _)).hom.app
          ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        (etaleDirectImage (pullback.snd ρ (ρ ≫ C.act γ)) AddCommGrpCat.{u}).map
          (etaleTrSquareRestrictionIso ρ (ρ ≫ C.act γ) (pullback.fst ρ (ρ ≫ C.act γ))
            (pullback.snd ρ (ρ ≫ C.act γ)) (IsPullback.of_hasPullback _ _) ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom ≫
        (etaleR1SectionRestriction (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGEqSec C'' C q hq γ δ)
          (etaleGEqSec_snd C'' C q hq γ δ)).app
          ((etaleOrdinaryRestriction (pullback.snd ρ (ρ ≫ C.act γ)) AddCommGrpCat.{u}).obj
            ((etaleOrdinaryRestriction (ρ ≫ C.act γ) AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
        (etaleTrSectionIso (pullback.snd ρ (ρ ≫ C.act γ)) (etaleGEqSec C'' C q hq γ)
          (etaleGEqSec_snd C'' C q hq γ) δ
          ((etaleOrdinaryRestriction (ρ ≫ C.act γ) AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).hom).hom.app (op V)
      (((etaleDirectImage ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).obj.map (etaleGEqGraphB C γ V).op (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x)))) =
      (etaleGalComponent C'' δ.1 F).hom.app (op V) x := by
  rw [etaleGalComponent_hom_app, ← etaleGEqPhi C'' C q hq γ δ V]
  simp only [op_comp, Functor.map_comp]
  rfl

include hq in
/-- **E2: coefficient projection (component form).** For a tower `U'' ⟶ U' ⟶ U` of Galois
covers with `act'' δ ≫ ρ = ρ ≫ act (q δ)`, restrict
`(ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ π_* ρ_* ρ^{-1} π^{-1} F ⟶ π_* π^{-1} F` (`π_*` of the trace of `ρ`)
to `U''` and take the `γ`-component of the decomposition of `C` (pulled back along `ρ`): the result
is the sum of the `δ`-components of the decomposition of `C''` over the fibre `q δ = γ`. -/
theorem etaleGEqTower_component [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (γ : Γ)
    (h₂ : IsIso (etaleR1ShriekToStar (pullback.snd ρ (ρ ≫ C.act γ)))) (F : EtaleAb U)
    [Fintype Γ''] [DecidableEq Γ] :
    (etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).map
        ((etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleTrRestrictionCompIso ρ π ((etaleDirectImage π AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).inv ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map (etaleGalComponent C γ F) ≫
      (etaleTrRestrictionCompIso ρ π F).hom =
    ∑ δ : {δ : Γ'' // q δ = γ}, etaleGalComponent C'' δ.1 F := by
  have hT := etaleGEqTowerTrace C'' C q hq hρ γ h₂ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)
  rw [etaleR1Comparison, biproduct.lift_desc, Preadditive.comp_sum, Preadditive.comp_sum] at hT
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext x
  rw [etaleTr_sum_apply]
  have hnat : ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map (etaleGEqGraphB C γ V).op
      (((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app (op ((etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj V))) (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x))) =
      ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app (op ((etalePostcompose (ρ ≫ C.act γ)).obj V))
        (((etaleDirectImage ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).obj.map (etaleGEqGraphB C γ V).op (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x))) :=
    (ConcreteCategory.congr_hom (((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.naturality
      (etaleGEqGraphB C γ V).op) (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x))).symm
  calc _ = F.obj.map (etaleGEqTwist C γ V ≫ (etalePostcompose π).map (etaleGEqGraphB C γ V)).op
        (((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app (op ((etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj V))) (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x))) := by
          rw [← etaleGEqK C γ V]
          simp only [op_comp, Functor.map_comp]
          rfl
    _ = F.obj.map (etaleGEqTwist C γ V).op (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map (etaleGEqGraphB C γ V).op
        (((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom.app (op ((etaleBaseChange π).obj ((etalePostcompose (ρ ≫ π)).obj V))) (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x)))) := by
          simp only [op_comp, Functor.map_comp]
          rfl
    _ = F.obj.map (etaleGEqTwist C γ V).op
        (((etaleOrdinaryRestriction (ρ ≫ C.act γ) AddCommGrpCat.{u}).map
          ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).hom.app (op V)
          (((etaleDirectImage ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).obj.map (etaleGEqGraphB C γ V).op (((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F).obj.map
          ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ π).inv.app ((etalePostcompose (ρ ≫ π)).obj V))).op
          (F.obj.map (etaleTrCompInv ρ π ((etaleBaseChange (ρ ≫ π)).obj ((etalePostcompose (ρ ≫ π)).obj V))).op x)))) :=
          congrArg (F.obj.map (etaleGEqTwist C γ V).op) hnat
    _ = _ := by
          rw [hT]
          exact (congrArg (F.obj.map (etaleGEqTwist C γ V).op)
            (etaleTr_sum_apply (X := U'') Finset.univ _ (op V) _)).trans
            ((map_sum (ConcreteCategory.hom (F.obj.map (etaleGEqTwist C γ V).op)) _ _).trans
              (Finset.sum_congr rfl (fun δ _ => etaleGEqTower_term C'' C q hq γ F δ V x)))

include hq in
/-- **E2: coefficient projection (matrix form).** Under the decomposition
`(ρ ≫ π)^{-1} (ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ ⨁_{δ ∈ Γ''} (ρ ≫ π)^{-1} F` of `C''`, the restriction to
`U''` of `π_*` of the trace of `ρ`, followed by the `γ`-coordinate of the decomposition of `C`
(pulled back along `ρ`), is the map whose `δ`-entry is `1` if `q δ = γ` and `0` otherwise: the
coefficient map `ℤ[Γ''] → ℤ[Γ]` induced by `q`. -/
theorem etaleGEqTower_matrix [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (γ : Γ)
    (h₂ : IsIso (etaleR1ShriekToStar (pullback.snd ρ (ρ ≫ C.act γ)))) (F : EtaleAb U)
    [Fintype Γ''] [DecidableEq Γ] :
    (etaleGalDecompApp C'' F).inv ≫
      (etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).map
        ((etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))) ≫
      (etaleTrRestrictionCompIso ρ π ((etaleDirectImage π AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))).inv ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).map
        ((etaleGalDecompApp C F).hom ≫ biproduct.π (fun _ : Γ => ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) γ) ≫
      (etaleTrRestrictionCompIso ρ π F).hom =
    biproduct.desc (fun δ : Γ'' => if q δ = γ then 𝟙 ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F) else 0) := by
  rw [etaleGalDecompApp_hom_π, etaleGEqTower_component C'' C q hq hρ γ h₂ F, Iso.inv_comp_eq,
    biproduct.desc_eq, Preadditive.comp_sum]
  simp only [CategoryTheory.comp_ite, Category.comp_id, Limits.comp_zero,
    etaleGalDecompApp_hom_π]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter fun δ => q δ = γ) (fun δ => by simp)
    (fun δ => etaleGalComponent C'' δ F)).symm

end Tower

end ZInQ.Manuscript.RC.KatoSupport
