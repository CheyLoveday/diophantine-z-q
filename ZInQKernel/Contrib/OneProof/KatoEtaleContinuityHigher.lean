module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! Higher-degree continuity of étale cohomology along cofiltered limits (Stacks 03Q6 for all
`H^q`), lane B: exactness of the étale inverse image, and the comparison maps
`colim_i H^q(Dᵢ, F) ⟶ H^q(Y, p^*F)` for `Y = lim Dᵢ`, natural in `F`, compatible with the
connecting maps, and isomorphisms given acyclicity of inverse images of injectives.

The stage map sends `e ∈ Ext^q(ℤ[Dᵢ], F)` to `σᵢ ∘ p^*(e)`, where `σᵢ ∈ Ext⁰(ℤ_Y, p^*ℤ[Dᵢ])`
corresponds to the global section of `p^*ℤ[Dᵢ]` obtained from the tautological section of
`ℤ[Dᵢ]` over `Dᵢ` by the adjunction unit and restriction along `Y ⟶ Dᵢ ×_X Y`.

In degree `0` the comparison is identified with the inverse of the isomorphism
`Γ(Y, p^*F) ≅ colim_i F(Dᵢ)` (using `H⁰(Dᵢ, F) ≅ F(Dᵢ)` and `H⁰(Y, G) ≅ G(Y)`); higher degrees
follow by induction on `q`, embedding `F` into an injective sheaf and comparing the long exact
sequences (stagewise `Ext` sequences, exact under filtered colimits, against the cohomology
sequence of the inverse image). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

variable {X Y : Scheme.{u}} {p : Y ⟶ X} {I : Type u} [SmallCategory I] [IsCofiltered I]

instance contHigher_isLeftAdjoint : (etaleInverseImage p).IsLeftAdjoint :=
  (etaleInverseImageAdjunction p).isLeftAdjoint

instance etaleInverseImage_preservesFiniteColimits' :
    PreservesFiniteColimits (etaleInverseImage p) :=
  inferInstance

instance contHigher_additive : (etaleInverseImage p).Additive :=
  haveI : PreservesBinaryBiproducts (etaleInverseImage p) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

instance etaleInverseImage_preservesFiniteLimits' :
    PreservesFiniteLimits (etaleInverseImage p) := by
  have : (etaleInverseImage p).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact Functor.preservesFiniteLimits_of_preservesHomology _

/-- The free abelian sheaf `ℤ[U]` on the representable presheaf of `U`. -/
abbrev contHigher_free (U : X.Etale) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (yoneda.obj U ⋙ AddCommGrpCat.free)

def contHigher_taut (U : X.Etale) : (contHigher_free U).obj.obj (op U) :=
  (toSheafify X.smallEtaleTopology (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U)
    (show ((yoneda.obj U ⋙ AddCommGrpCat.free).obj (op U) : Type u) from
      FreeAbelianGroup.of (𝟙 U))

theorem contHigher_taut_naturality {U V : X.Etale} (g : U ⟶ V) :
    ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map g) AddCommGrpCat.free)).hom.app (op U) (contHigher_taut U) =
    (contHigher_free V).obj.map g.op (contHigher_taut V) := by
  have h := congr_app (toSheafify_naturality X.smallEtaleTopology
    (Functor.whiskerRight (yoneda.map g) AddCommGrpCat.free)) (op U)
  have h2 := (toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).naturality g.op
  simp only [NatTrans.comp_app] at h
  have h' := ConcreteCategory.congr_hom h
    (show ((yoneda.obj U ⋙ AddCommGrpCat.free).obj (op U) : Type u) from FreeAbelianGroup.of (𝟙 U))
  have h2' := ConcreteCategory.congr_hom h2
    (show ((yoneda.obj V ⋙ AddCommGrpCat.free).obj (op V) : Type u) from FreeAbelianGroup.of (𝟙 V))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h' h2'
  rw [contHigher_taut, contHigher_taut]
  refine h'.symm.trans (Eq.trans ?_ h2')
  congr 1

def contHigher_isTerminal : IsTerminal (Scheme.Etale.mk (𝟙 Y)) :=
  IsTerminal.ofUniqueHom (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial)
    (fun _ f => MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).symm.trans (MorphismProperty.Over.w f)))

/-- evaluation of a map out of `ℤ[V]` at the tautological section -/
def contHigher_evalFree (V : X.Etale) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (contHigher_free V ⟶ F) →+ F.obj.obj (op V) where
  toFun φ := φ.hom.app (op V) (contHigher_taut V)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The generator of the free presheaf `ℤ[yoneda V]` at `W` attached to `a : W ⟶ V`. -/
def contHigher_gen {V W : X.Etale} (a : W ⟶ V) : (yoneda.obj V ⋙ AddCommGrpCat.free).obj (op W) :=
  FreeAbelianGroup.of a

theorem contHigher_gen_map {V W : X.Etale} (a : W ⟶ V) :
    (yoneda.obj V ⋙ AddCommGrpCat.free).map a.op (contHigher_gen (𝟙 V)) = contHigher_gen a := by
  change FreeAbelianGroup.of (a ≫ 𝟙 V) = FreeAbelianGroup.of a
  rw [Category.comp_id]

theorem contHigher_taut_eq (V : X.Etale) : contHigher_taut V =
    (toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op V)
      (contHigher_gen (𝟙 V)) := rfl

theorem contHigher_hom_free_apply {V : X.Etale} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : contHigher_free V ⟶ F) (W : X.Etale) (a : W ⟶ V) :
    φ.hom.app (op W) ((toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app
      (op W) (contHigher_gen a)) =
      F.obj.map a.op (φ.hom.app (op V) (contHigher_taut V)) := by
  have h : (yoneda.obj V ⋙ AddCommGrpCat.free).map a.op ≫
      (toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op W) ≫
        φ.hom.app (op W) =
      (toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op V) ≫
        φ.hom.app (op V) ≫ F.obj.map a.op := by
    rw [← Category.assoc, (toSheafify X.smallEtaleTopology _).naturality, Category.assoc]
    erw [φ.hom.naturality]
  have h' := ConcreteCategory.congr_hom h (contHigher_gen (𝟙 V))
  simp only [ConcreteCategory.comp_apply, contHigher_gen_map] at h'
  rw [h', contHigher_taut_eq]

theorem contHigher_evalFree_bijective (V : X.Etale)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (contHigher_evalFree V F) := by
  constructor
  · intro φ₁ φ₂ h
    change φ₁.hom.app (op V) (contHigher_taut V) = φ₂.hom.app (op V) (contHigher_taut V) at h
    apply Sheaf.hom_ext
    apply sheafify_hom_ext X.smallEtaleTopology _ _ F.property
    ext W : 2
    apply AddCommGrpCat.hom_ext
    refine FreeAbelianGroup.lift_ext _ _ (fun a => ?_)
    change φ₁.hom.app W ((toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app
      W (contHigher_gen a)) = φ₂.hom.app W ((toSheafify X.smallEtaleTopology
        (yoneda.obj V ⋙ AddCommGrpCat.free)).app W (contHigher_gen a))
    rw [contHigher_hom_free_apply φ₁ W.unop a, contHigher_hom_free_apply φ₂ W.unop a, h]
  · intro x
    let ψ : yoneda.obj V ⋙ AddCommGrpCat.free ⟶ F.obj :=
      { app := fun W => AddCommGrpCat.ofHom (FreeAbelianGroup.lift
          (fun a : W.unop ⟶ V => F.obj.map a.op x))
        naturality := fun W W' r => by
          apply AddCommGrpCat.hom_ext
          refine FreeAbelianGroup.lift_ext _ _ (fun a => ?_)
          change (FreeAbelianGroup.lift (fun a : W'.unop ⟶ V => F.obj.map a.op x))
            (FreeAbelianGroup.of (r.unop ≫ a)) =
            F.obj.map r ((FreeAbelianGroup.lift (fun a : W.unop ⟶ V => F.obj.map a.op x))
              (FreeAbelianGroup.of a))
          rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, op_comp,
            Functor.map_comp, ConcreteCategory.comp_apply]
          rfl }
    refine ⟨⟨sheafifyLift X.smallEtaleTopology ψ F.property⟩, ?_⟩
    change (sheafifyLift X.smallEtaleTopology ψ F.property).app (op V)
      ((toSheafify X.smallEtaleTopology (yoneda.obj V ⋙ AddCommGrpCat.free)).app (op V)
        (contHigher_gen (𝟙 V))) = x
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toSheafify_sheafifyLift]
    change (FreeAbelianGroup.lift (fun a : V ⟶ V => F.obj.map a.op x))
      (FreeAbelianGroup.of (𝟙 V)) = x
    rw [FreeAbelianGroup.lift_apply_of, op_id, F.obj.map_id]
    rfl

variable (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))

/-- The map `F(Dᵢ) ⟶ (p^*F)(Y)`: the adjunction unit `F(Dᵢ) ⟶ (p^*F)(Dᵢ ×_X Y)` followed by
restriction along `Y ⟶ Dᵢ ×_X Y`. -/
def contHigher_θ (i : I) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op ((Scheme.AffineEtale.Spec X).obj (PY.D.obj i))) ⟶
      ((etaleInverseImage p).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).app
      (op ((Scheme.AffineEtale.Spec X).obj (PY.D.obj i))) ≫
    ((etaleInverseImage p).obj F).obj.map (PY.toBaseChange i).op

theorem contHigher_θ_naturality (i : I) {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : F ⟶ G) :
    contHigher_θ PY i F ≫ ((etaleInverseImage p).map φ).hom.app _ =
      φ.hom.app _ ≫ contHigher_θ PY i G := by
  have h := congr_app (congrArg (sheafToPresheaf _ _).map
    ((etaleInverseImageAdjunction p).unit.naturality φ))
    (op ((Scheme.AffineEtale.Spec X).obj (PY.D.obj i)))
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  simp only [contHigher_θ]
  erw [Category.assoc, ((etaleInverseImage p).map φ).hom.naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1
  exact h.symm

theorem contHigher_θ_map {i i' : I} (g : i ⟶ i') (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g)).op ≫ contHigher_θ PY i F =
      contHigher_θ PY i' F := by
  have h := ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app F)).naturality
    ((Scheme.AffineEtale.Spec X).map (PY.D.map g)).op
  simp only [contHigher_θ]
  erw [← Category.assoc, h, Category.assoc]
  congr 1
  change ((etaleInverseImage p).obj F).obj.map ((etaleAffineBaseChange p).map (PY.D.map g)).op ≫
    ((etaleInverseImage p).obj F).obj.map (PY.toBaseChange i).op = _
  rw [← Functor.map_comp, ← op_comp, PY.toBaseChange_comp_map g]

/-- the stage `i` étale `X`-scheme -/
abbrev contHigher_V (i : I) : X.Etale := (Scheme.AffineEtale.Spec X).obj (PY.D.obj i)

/-- the canonical global section of the inverse image of `ℤ[Vᵢ]` -/
def contHigher_sec (i : I) :
    ((etaleInverseImage p).obj (contHigher_free (contHigher_V PY i))).obj.obj
      (op (Scheme.Etale.mk (𝟙 Y))) :=
  contHigher_θ PY i _ (contHigher_taut _)

theorem contHigher_sec_map {i' i : I} (g : i' ⟶ i) :
    ((etaleInverseImage p).map ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g)))
        AddCommGrpCat.free))).hom.app (op (Scheme.Etale.mk (𝟙 Y))) (contHigher_sec PY i') =
      contHigher_sec PY i := by
  rw [contHigher_sec, contHigher_sec, ← ConcreteCategory.comp_apply, contHigher_θ_naturality,
    ConcreteCategory.comp_apply, contHigher_taut_naturality, ← ConcreteCategory.comp_apply,
    contHigher_θ_map]


variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]

noncomputable abbrev etaleStageCohomology (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) : Iᵒᵖ ⥤ AddCommGrpCat.{u} :=
  PY.D.op ⋙ (Scheme.AffineEtale.Spec X).op ⋙ F.cohomologyPresheaf q

theorem contHigher_addEquiv₀_mk₀ {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (f : A ⟶ B) :
    Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ f) = f := by
  rw [← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

/-- the corresponding degree-zero class `ℤ_Y ⟶ p^*ℤ[Vᵢ]` -/
def contHigher_σ (i : I) :
    Sheaf.H ((etaleInverseImage p).obj (contHigher_free (contHigher_V PY i))) 0 :=
  (Sheaf.H.equiv₀ _ contHigher_isTerminal).symm (contHigher_sec PY i)

omit [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})] in
theorem contHigher_σ_map {i' i : I} (g : i' ⟶ i) :
    (contHigher_σ PY i').comp (Abelian.Ext.mk₀ ((etaleInverseImage p).map
      ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g)))
        AddCommGrpCat.free)))) (add_zero 0) = contHigher_σ PY i := by
  rw [← Sheaf.H.map_apply, contHigher_σ, Sheaf.H.equiv₀_symm_naturality, contHigher_sec_map]
  rfl

/-- the stage map `H^q(Vᵢ, F) ⟶ H^q(Y, p^*F)` -/
def contHigher_stageMap (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (i : I) :
    (etaleStageCohomology PY F q).obj (op i) ⟶
      AddCommGrpCat.of (Sheaf.H ((etaleInverseImage p).obj F) q) :=
  AddCommGrpCat.ofHom (((contHigher_σ PY i).precomp _ (zero_add q)).comp
    ((etaleInverseImage p).mapExtAddHom _ _ q))

theorem contHigher_stageMap_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
    (i : I) (e : Abelian.Ext (contHigher_free (contHigher_V PY i)) F q) :
    contHigher_stageMap PY F q i e =
      (contHigher_σ PY i).comp (e.mapExactFunctor (etaleInverseImage p)) (zero_add q) := rfl

theorem contHigher_stageMap_w (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
    {i i' : Iᵒᵖ} (g : i ⟶ i') :
    (etaleStageCohomology PY F q).map g ≫ contHigher_stageMap PY F q i'.unop =
      contHigher_stageMap PY F q i.unop := by
  refine AddCommGrpCat.ext fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) F q) => ?_
  change (contHigher_σ PY i'.unop).comp (((Abelian.Ext.mk₀ ((presheafToSheaf X.smallEtaleTopology
      AddCommGrpCat.{u}).map (Functor.whiskerRight (yoneda.map ((Scheme.AffineEtale.Spec X).map
        (PY.D.map g.unop))) AddCommGrpCat.free))).comp e (zero_add q)).mapExactFunctor
          (etaleInverseImage p)) (zero_add q) =
    (contHigher_σ PY i.unop).comp (e.mapExactFunctor (etaleInverseImage p)) (zero_add q)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    ← Abelian.Ext.comp_assoc_of_second_deg_zero, contHigher_σ_map PY g.unop]

/-- the cocone of stage maps -/
def contHigher_cocone (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Cocone (etaleStageCohomology PY F q) where
  pt := AddCommGrpCat.of (Sheaf.H ((etaleInverseImage p).obj F) q)
  ι :=
    { app := fun i => contHigher_stageMap PY F q i.unop
      naturality := fun i i' g => by
        rw [contHigher_stageMap_w PY F q g]
        exact (Category.comp_id _).symm }

def etaleContinuityComparison (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    colimit (etaleStageCohomology PY F q) ⟶
      AddCommGrpCat.of (Sheaf.H ((etaleInverseImage p).obj F) q) :=
  colimit.desc _ (contHigher_cocone PY F q)

@[reassoc]
theorem contHigher_ι_comparison_hom (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
    (i : Iᵒᵖ) :
    colimit.ι (etaleStageCohomology PY F q) i ≫ etaleContinuityComparison PY F q =
      contHigher_stageMap PY F q i.unop :=
  colimit.ι_desc (contHigher_cocone PY F q) i

theorem contHigher_ι_comparison (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (i : I)
    (e : Abelian.Ext (contHigher_free (contHigher_V PY i)) F q) :
    etaleContinuityComparison PY F q (colimit.ι (etaleStageCohomology PY F q) (op i) e) =
      (contHigher_σ PY i).comp (e.mapExactFunctor (etaleInverseImage p)) (zero_add q) :=
  ConcreteCategory.congr_hom (contHigher_ι_comparison_hom PY F q (op i)) e

/-- stagewise connecting maps (postcomposition with the extension class of `hS`) -/
def etaleStageδ (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ) :
    etaleStageCohomology PY S.X₃ q ⟶ etaleStageCohomology PY S.X₁ (q + 1) where
  app i := AddCommGrpCat.ofHom (hS.extClass.postcomp _ rfl)
  naturality i i' g := by
    refine AddCommGrpCat.ext
      fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) S.X₃ q) => ?_
    exact (Abelian.Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega))

omit [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})] in
theorem contHigher_stageδ_apply {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})}
    (hS : S.ShortExact) (q : ℕ) (i : I)
    (e : Abelian.Ext (contHigher_free (contHigher_V PY i)) S.X₃ q) :
    (etaleStageδ PY hS q).app (op i) e = e.comp hS.extClass rfl := rfl

theorem etaleContinuityComparison_δ (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ) :
    colim.map (etaleStageδ PY hS q) ≫ etaleContinuityComparison PY S.X₁ (q + 1) =
      etaleContinuityComparison PY S.X₃ q ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ (hS.map_of_exact (etaleInverseImage p)) q (q + 1) rfl) := by
  refine colimit.hom_ext fun i => ?_
  rw [colim_map, ι_colimMap_assoc, contHigher_ι_comparison_hom, contHigher_ι_comparison_hom_assoc]
  refine AddCommGrpCat.ext
    fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) S.X₃ q) => ?_
  change (contHigher_σ PY i.unop).comp ((e.comp hS.extClass rfl).mapExactFunctor
    (etaleInverseImage p)) (zero_add (q + 1)) = ((contHigher_σ PY i.unop).comp
      (e.mapExactFunctor (etaleInverseImage p)) (zero_add q)).comp
        (hS.map_of_exact (etaleInverseImage p)).extClass rfl
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_extClass]
  exact (Abelian.Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)).symm

theorem etaleContinuityComparison_naturality (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    {F₁ F₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F₁ ⟶ F₂) (q : ℕ) :
    colim.map (Functor.whiskerLeft (PY.D.op ⋙ (Scheme.AffineEtale.Spec X).op)
        ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology q).map f)) ≫
      etaleContinuityComparison PY F₂ q =
      etaleContinuityComparison PY F₁ q ≫
        AddCommGrpCat.ofHom (Sheaf.H.map ((etaleInverseImage p).map f) q) := by
  refine colimit.hom_ext fun i => ?_
  rw [colim_map, ι_colimMap_assoc]
  erw [contHigher_ι_comparison_hom, contHigher_ι_comparison_hom_assoc]
  refine AddCommGrpCat.ext
    fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) F₁ q) => ?_
  change (contHigher_σ PY i.unop).comp ((e.comp (Abelian.Ext.mk₀ f) (add_zero q)).mapExactFunctor
    (etaleInverseImage p)) (zero_add q) = ((contHigher_σ PY i.unop).comp
      (e.mapExactFunctor (etaleInverseImage p)) (zero_add q)).comp
        (Abelian.Ext.mk₀ ((etaleInverseImage p).map f)) (add_zero q)
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀]
  exact (Abelian.Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega)).symm

/-- degree-zero stage cohomology is the sections over the stage -/
def contHigher_ev (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleStageCohomology PY F 0 ⟶ PY.D.op ⋙ ((etaleAffineRestrict X).obj F).obj where
  app i := AddCommGrpCat.ofHom ((contHigher_evalFree _ F).comp
    (Abelian.Ext.addEquiv₀ (X := contHigher_free (contHigher_V PY i.unop)) (Y := F)).toAddMonoidHom)
  naturality i i' g := by
    refine AddCommGrpCat.ext
      fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) F 0) => ?_
    obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 e
    change contHigher_evalFree _ F (Abelian.Ext.addEquiv₀ ((Abelian.Ext.mk₀
      ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map (Functor.whiskerRight
        (yoneda.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g.unop))) AddCommGrpCat.free))).comp
          (Abelian.Ext.mk₀ φ) (zero_add 0))) =
      F.obj.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g.unop)).op
        (contHigher_evalFree _ F (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ φ)))
    rw [Abelian.Ext.mk₀_comp_mk₀, contHigher_addEquiv₀_mk₀, contHigher_addEquiv₀_mk₀]
    change φ.hom.app _ (((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map ((Scheme.AffineEtale.Spec X).map (PY.D.map g.unop)))
        AddCommGrpCat.free)).hom.app _ (contHigher_taut _)) = _
    rw [contHigher_taut_naturality, ← ConcreteCategory.comp_apply, φ.hom.naturality]
    rfl

omit [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})] in
theorem contHigher_ev_bijective (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (i : Iᵒᵖ) :
    Function.Bijective ((contHigher_ev PY F).app i) :=
  (contHigher_evalFree_bijective _ F).comp Abelian.Ext.addEquiv₀.bijective

instance contHigher_ev_isIso (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (contHigher_ev PY F) := by
  have : ∀ i, IsIso ((contHigher_ev PY F).app i) := fun i =>
    (ConcreteCategory.isIso_iff_bijective _).2 (contHigher_ev_bijective PY F i)
  exact NatIso.isIso_of_isIso_app _

/-- `H⁰(Y, G) ≅ G(Y)` -/
def contHigher_H0Iso (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGrpCat.of (Sheaf.H G 0) ≅ G.obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  (Sheaf.H.equiv₀ G contHigher_isTerminal).toAddCommGrpIso

theorem contHigher_comparison_zero [IsAffine Y] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleContinuityComparison PY F 0 ≫ (contHigher_H0Iso ((etaleInverseImage p).obj F)).hom =
      colim.map (contHigher_ev PY F) ≫ (etaleInverseImageGlobalSectionsIso PY F).inv := by
  refine colimit.hom_ext fun i => ?_
  rw [contHigher_ι_comparison_hom_assoc, colim_map, ι_colimMap_assoc]
  have : IsAffine (Scheme.Etale.mk (𝟙 Y)).left := inferInstanceAs (IsAffine Y)
  have hc := ι_etaleInverseImageSectionsIso_inv PY F (Scheme.Etale.mk (𝟙 Y)) PY i.unop
  erw [hc]
  refine AddCommGrpCat.ext
    fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) F 0) => ?_
  obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 e
  change Sheaf.H.equiv₀ _ contHigher_isTerminal ((contHigher_σ PY i.unop).comp
    ((Abelian.Ext.mk₀ φ).mapExactFunctor (etaleInverseImage p)) (zero_add 0)) =
    contHigher_θ PY i.unop F (contHigher_evalFree _ F (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ φ)))
  rw [Abelian.Ext.mapExactFunctor_mk₀, contHigher_addEquiv₀_mk₀]
  change Sheaf.H.equiv₀ _ contHigher_isTerminal (Sheaf.H.map ((etaleInverseImage p).map φ) 0
    (contHigher_σ PY i.unop)) = _
  rw [contHigher_σ, Sheaf.H.equiv₀_symm_naturality, AddEquiv.apply_symm_apply, contHigher_sec,
    ← ConcreteCategory.comp_apply, contHigher_θ_naturality]
  rfl

theorem contHigher_isIso_zero [IsAffine Y] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (etaleContinuityComparison PY F 0) := by
  have : IsIso (etaleContinuityComparison PY F 0 ≫
      (contHigher_H0Iso ((etaleInverseImage p).obj F)).hom) := by
    rw [contHigher_comparison_zero]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (contHigher_H0Iso ((etaleInverseImage p).obj F)).hom

omit [IsCofiltered I] in
theorem contHigher_colimMap_zero {F₁ F₂ : Iᵒᵖ ⥤ AddCommGrpCat.{u}} :
    colim.map (0 : F₁ ⟶ F₂) = 0 := by
  refine colimit.hom_ext fun i => ?_
  rw [colim_map, ι_colimMap]
  simp

omit [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})] in
theorem contHigher_stageδ_surjective
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ)
    [Injective S.X₂] (i : Iᵒᵖ) : Function.Surjective ((etaleStageδ PY hS q).app i) := by
  intro x
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS
    (x : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) S.X₁ (q + 1))
    (Abelian.Ext.eq_zero_of_injective _) (rfl : q + 1 = q + 1)
  exact ⟨y, hy⟩

instance contHigher_stageδ_epi
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ)
    [Injective S.X₂] : Epi (etaleStageδ PY hS q) := by
  have : ∀ i, Epi ((etaleStageδ PY hS q).app i) := fun i =>
    (AddCommGrpCat.epi_iff_surjective _).2 (contHigher_stageδ_surjective PY hS q i)
  exact NatTrans.epi_of_epi_app _

omit [HasExt.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})] in
theorem contHigher_g_comp_stageδ
    {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) (q : ℕ) :
    Functor.whiskerLeft (PY.D.op ⋙ (Scheme.AffineEtale.Spec X).op)
        ((Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology q).map S.g) ≫
      etaleStageδ PY hS q = 0 := by
  ext i : 2
  refine AddCommGrpCat.ext
    fun (e : Abelian.Ext (contHigher_free (contHigher_V PY i.unop)) S.X₂ q) => ?_
  change (e.comp (Abelian.Ext.mk₀ S.g) (add_zero q)).comp hS.extClass rfl = 0
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]

theorem contHigher_isIso_succ
    (hA : ∀ (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J] (q : ℕ), 1 ≤ q →
      Subsingleton (Sheaf.H ((etaleInverseImage p).obj J) q))
    (q : ℕ) (hq : ∀ F, IsIso (etaleContinuityComparison PY F q))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (etaleContinuityComparison PY F (q + 1)) := by
  have : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _) }
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  have hS' := hS.map_of_exact (etaleInverseImage p)
  have bij : ∀ G, Function.Bijective (etaleContinuityComparison PY G q) := fun G =>
    (ConcreteCategory.isIso_iff_bijective _).1 (hq G)
  have hδ := etaleContinuityComparison_δ PY hS q
  have hnat := etaleContinuityComparison_naturality PY S.g q
  have hsurjδ : Function.Surjective (colim.map (etaleStageδ PY hS q)) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨w, rfl⟩ := hsurjδ x
    have h1 : Sheaf.H.δ hS' q (q + 1) rfl (etaleContinuityComparison PY S.X₃ q w) = 0 := by
      have := ConcreteCategory.congr_hom hδ w
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
      rw [← hx]
      exact this.symm
    obtain ⟨t, ht⟩ := Sheaf.H.longSequence_exact₃ hS' _ rfl h1
    obtain ⟨s, rfl⟩ := (bij S.X₂).2 t
    have h2 := ConcreteCategory.congr_hom hnat s
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
    have hw := (bij S.X₃).1 (h2.trans ht)
    rw [← hw, ← ConcreteCategory.comp_apply, ← Functor.map_comp, contHigher_g_comp_stageδ,
      contHigher_colimMap_zero]
    rfl
  · intro y
    have hsub : Subsingleton (Sheaf.H ((etaleInverseImage p).obj S.X₂) (q + 1)) :=
      hA _ _ (by omega)
    obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hS' y (@Subsingleton.elim _ hsub _ _) rfl
    obtain ⟨w, rfl⟩ := (bij S.X₃).2 x₃
    refine ⟨colim.map (etaleStageδ PY hS q) w, ?_⟩
    have := ConcreteCategory.congr_hom hδ w
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this
    exact this.trans hx₃

theorem etaleContinuityComparison_isIso_of (PY : EtaleProPresentation p I (Scheme.Etale.mk (𝟙 Y)))
    [IsAffine Y]
    (hA : ∀ (J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [Injective J] (q : ℕ), 1 ≤ q →
      Subsingleton (Sheaf.H ((etaleInverseImage p).obj J) q))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    IsIso (etaleContinuityComparison PY F q) := by
  induction q generalizing F with
  | zero => exact contHigher_isIso_zero PY F
  | succ q ih => exact contHigher_isIso_succ PY hA q ih F

end ZInQ.Manuscript.RC.KatoSupport
