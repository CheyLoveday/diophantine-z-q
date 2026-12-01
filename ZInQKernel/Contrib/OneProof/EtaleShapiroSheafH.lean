import ZInQKernel.Contrib.OneProof.EtaleRUExtSheafH
import ZInQKernel.Contrib.OneProof.KatoEtaleR1Shapiro
import ZInQKernel.Contrib.OneProof.KatoEtaleLerayDerived

/-! # The Shapiro isomorphism on `Sheaf.H` is the Ext map of the exact direct image

For `π : X' ⟶ X` with `π_*` exact, the Shapiro isomorphism `etaleR1Shapiro π hπ G :
RΓ(X', G) ≅ RΓ(X, π_* G)`, transported to `Sheaf.H` along the links `H^q(RΓ(F[0])) ≃ Sheaf.H F q`
(`etaleHqEquivSheafH`), is `y ↦ mk₀ u ∘ π_*(y)` (`etaleR1Shapiro_sheafH`), where `u : ℤ_X ⟶ π_* ℤ_{X'}`
is the global section `1` of `ℤ_{X'}` (`etaleShapiroUnit`).

Proof through injective resolutions `G[0] ⟶ L'` on `X'` and `(π_* G)[0] ⟶ L` on `X` with a comparison
`φ : π_* L' ⟶ L`:
* the Ext side is `extAddEquivOfResolution_mapExactFunctor`;
* the derived side is `etaleR1Shapiro_resolution` (Leray unit factorisation and the unit of the exact
  `Rπ_*`);
* the chain level is `etaleCoyonedaChain_shapiro`: on `Hom(ℤ, -)` the corepresentation turns
  `f ↦ u ≫ π_* f ≫ φ` into `Γ(X', L') = Γ(X, π_* L') → Γ(X, L)`.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Abelian Opposite AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.HochschildSerre CategoryTheory.HochschildSerreExt

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

/-- `etaleConstZHomAddEquiv`, with values written as `Γ_X(Y)`. -/
def etaleConstZHomGamma (X : Scheme.{u}) (Y : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleConstZ X ⟶ Y) ≃+ (etaleGamma X).obj Y :=
  etaleConstZHomAddEquiv X Y

theorem etaleConstZHomGamma_comp (X : Scheme.{u}) {Y Z : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : etaleConstZ X ⟶ Y) (ψ : Y ⟶ Z) :
    etaleConstZHomGamma X Z (φ ≫ ψ) = ((etaleGamma X).map ψ).hom (etaleConstZHomGamma X Y φ) :=
  etaleConstZHomAddEquiv_comp X φ ψ

variable {X' X : Scheme.{u}} (π : X' ⟶ X)

/-- The global section `1` of `ℤ_{X'}`, as a map `ℤ_X ⟶ π_* ℤ_{X'}`. -/
def etaleShapiroUnit : etaleConstZ X ⟶ (etaleDirectImage π AddCommGrpCat.{u}).obj (etaleConstZ X') :=
  (etaleConstZHomGamma X _).symm
    (((etaleDirectImageGammaIso π).inv.app (etaleConstZ X')).hom (etaleConstZHomGamma X' _ (𝟙 _)))

theorem etaleConstZHomGamma_shapiroUnit :
    etaleConstZHomGamma X _ (etaleShapiroUnit π) =
      ((etaleDirectImageGammaIso π).inv.app (etaleConstZ X')).hom (etaleConstZHomGamma X' _ (𝟙 _)) :=
  AddEquiv.apply_symm_apply _ _

/-- In degree `0`, `f ↦ u ≫ π_* f` is the identification `Γ(X', I) = Γ(X, π_* I)`. -/
theorem etaleShapiroUnit_compat (I : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})
    (f : etaleConstZ X' ⟶ I) :
    etaleConstZHomGamma X _ (etaleShapiroUnit π ≫ (etaleDirectImage π AddCommGrpCat.{u}).map f) =
      ((etaleDirectImageGammaIso π).inv.app I).hom (etaleConstZHomGamma X' I f) := by
  rw [etaleConstZHomGamma_comp, etaleConstZHomGamma_shapiroUnit]
  have h := ConcreteCategory.congr_hom ((etaleDirectImageGammaIso π).inv.naturality f)
    (etaleConstZHomGamma X' _ (𝟙 _))
  have e1 : etaleConstZHomGamma X' I f =
      ((etaleGamma X').map f).hom (etaleConstZHomGamma X' _ (𝟙 _)) := by
    rw [← etaleConstZHomGamma_comp, Category.id_comp]
  rw [e1]
  exact h.symm

/-- The Shapiro map on sections of bounded below complexes: `Γ(X', L') = Γ(X, π_* L')` followed by `Γ_X(φ)`. -/
def etaleShapiroGammaComplex (L' : CochainComplex.Plus (EtaleAb X')) {L : CochainComplex.Plus (EtaleAb X)}
    (φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj L' ⟶ L) :
    (etaleGamma X').mapCochainComplexPlus.obj L' ⟶ (etaleGamma X).mapCochainComplexPlus.obj L :=
  (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso π).inv).app L' ≫
    (etaleRestrictionMapCochainComplexPlusCompIso (etaleDirectImage π AddCommGrpCat.{u}) (etaleGamma X)).inv.app L' ≫
    (etaleGamma X).mapCochainComplexPlus.map φ

/-- **On chains**: the corepresentation turns `f ↦ u ≫ π_* f ≫ φ` into `Γ(X', L') = Γ(X, π_* L') → Γ(X, L)`. -/
theorem etaleCoyonedaChain_shapiro
    (L' : CochainComplex.Plus (InjectiveObject (Sheaf X'.smallEtaleTopology AddCommGrpCat.{u})))
    (L : CochainComplex.Plus (InjectiveObject (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})))
    (φ : ((etaleDirectImage π AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L').obj ⟶
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj) :
    ((etaleCoyonedaChain L').hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
        ((etaleGamma X').mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L'))) ≫
      (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (etaleShapiroGammaComplex π _ (ObjectProperty.homMk φ :
          (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
            (InjectiveObject.ι _).mapCochainComplexPlus.obj L)).hom =
    mapExactRho (etaleDirectImage π AddCommGrpCat.{u}) (etaleConstZ X') (etaleShapiroUnit π) _ φ ≫
      ((etaleCoyonedaChain L).hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
        ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) := by
  refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
  refine AddCommGrpCat.ext (fun f => ?_)
  change ULift.up (((etaleGamma X).map (φ.f p)).hom (((etaleDirectImageGammaIso π).inv.app _).hom
      (etaleConstZHomGamma X' _ f))) =
    ULift.up (etaleConstZHomGamma X _ (((mapExactRho (etaleDirectImage π AddCommGrpCat.{u}) (etaleConstZ X')
      (etaleShapiroUnit π) _ φ).f p).hom f))
  refine congrArg ULift.up ?_
  let f' : etaleConstZ X' ⟶ ((InjectiveObject.ι _).mapCochainComplexPlus.obj L').obj.X p := f
  refine Eq.trans ?_ (congrArg (etaleConstZHomGamma X _)
    (mapExactRho_f (etaleDirectImage π AddCommGrpCat.{u}) (etaleConstZ X') (etaleShapiroUnit π) _ φ p f')).symm
  change _ = etaleConstZHomGamma X _ ((etaleShapiroUnit π ≫ (etaleDirectImage π AddCommGrpCat.{u}).map f') ≫ φ.f p)
  rw [etaleConstZHomGamma_comp, etaleShapiroUnit_compat]

/-- `F(f) ≫ F(f⁻¹) ≫ h = h`. -/
theorem etaleShapiro_map_hom_inv_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    (f : A ⟶ B) [IsIso f] {Z : D} (h : F.obj A ⟶ Z) : F.map f ≫ F.map (inv f) ≫ h = h := by
  rw [← F.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

section Resolution

variable [PreservesFiniteColimits (etaleDirectImage π AddCommGrpCat.{u})]

/-- The inner identity in the derived category of `X`. -/
theorem etaleShapiro_inner (G : EtaleAb X')
    (L' : CochainComplex.Plus (InjectiveObject (EtaleAb X')))
    (i' : HochschildSerreExt.singlePlus G ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hi' : CochainComplex.Plus.quasiIso _ i')
    (L : CochainComplex.Plus (InjectiveObject (EtaleAb X)))
    (i : HochschildSerreExt.singlePlus ((etaleDirectImage π AddCommGrpCat.{u}).obj G) ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso _ i)
    (φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hφ : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i' ≫ φ) =
      DerivedCategory.Plus.Q.map ((etaleDirectImageDegreeZeroIso π G).hom ≫ i)) :
    (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ≫
      (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (singleIsoQ G L' i' hi').inv =
      DerivedCategory.Plus.Q.map φ ≫ (singleIsoQ _ L i hi).inv ≫
        DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv ≫
        (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero X' G) := by
  have hQi : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i hi
  have hQi' : IsIso (DerivedCategory.Plus.Q.map i') :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) i' hi'
  have hQGi : IsIso (DerivedCategory.Plus.Q.map
      ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i')) := by
    have := ZInQ.Contrib.HochschildSerre.preservesHomology_of_exact (etaleDirectImage π AddCommGrpCat.{u})
    have : QuasiIso i'.hom := hi'
    have hEi : QuasiIso ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i').hom := by
      rw [Functor.mapCochainComplexPlus_map_hom]
      infer_instance
    exact Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hEi
  have h4 := ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality i')
  simp only [Functor.comp_map] at h4
  have e1 : (singleIsoQ G L' i' hi').inv = inv (DerivedCategory.Plus.Q.map i') := by
    simp only [singleIsoQ]
    exact Category.comp_id _
  have e2 : (singleIsoQ _ L i hi).inv = inv (DerivedCategory.Plus.Q.map i) := by
    simp only [singleIsoQ]
    exact Category.comp_id _
  rw [e1, e2]
  have hφ' : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i') ≫
      DerivedCategory.Plus.Q.map φ = DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom ≫
        DerivedCategory.Plus.Q.map i :=
    (Functor.map_comp _ _ _).symm.trans (hφ.trans (Functor.map_comp _ _ _))
  have hE : Epi (DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i')) :=
    @IsIso.epi_of_iso _ _ _ _ _ hQGi
  have s1 : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i') ≫
      (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ≫
      (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map i')) =
      (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (HochschildSerreExt.singlePlus G) := by
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker h4 _).trans ?_)
    exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Functor.map_comp _ _ _).symm.trans
      ((congrArg (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (IsIso.hom_inv_id _)).trans
        (CategoryTheory.Functor.map_id _ _)))).trans (Category.comp_id _))
  have s2 : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i') ≫
      DerivedCategory.Plus.Q.map φ ≫ inv (DerivedCategory.Plus.Q.map i) ≫
        DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv ≫
        (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (HochschildSerreExt.singlePlus G) =
      (etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (HochschildSerreExt.singlePlus G) := by
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker hφ' _).trans ((Category.assoc _ _ _).trans
      ((whisker_eq _ (IsIso.hom_inv_id_assoc (DerivedCategory.Plus.Q.map i) _)).trans
        (Iso.hom_inv_id_map_assoc _ _ _))))
  exact (cancel_epi _).1 (s1.trans s2.symm)

/-- **The Shapiro isomorphism through injective resolutions**: after the unit of `RΓ_{X'}` at `L'` and
`G[0] ≅ L'`, `etaleR1Shapiro π hπ G` is `Γ(X', L') = Γ(X, π_* L') → Γ(X, L)` followed by the unit of
`RΓ_X` at `L` and `L ≅ (π_* G)[0]`. -/
theorem etaleR1Shapiro_resolution (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (G : EtaleAb X')
    (L' : CochainComplex.Plus (InjectiveObject (EtaleAb X')))
    (i' : HochschildSerreExt.singlePlus G ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L')
    (hi' : CochainComplex.Plus.quasiIso _ i')
    (L : CochainComplex.Plus (InjectiveObject (EtaleAb X)))
    (i : HochschildSerreExt.singlePlus ((etaleDirectImage π AddCommGrpCat.{u}).obj G) ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hi : CochainComplex.Plus.quasiIso _ i)
    (φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
      (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
    (hφ : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i' ≫ φ) =
      DerivedCategory.Plus.Q.map ((etaleDirectImageDegreeZeroIso π G).hom ≫ i)) :
    (etaleGamma X').rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ≫
        (etaleGamma X').rightDerivedFunctorPlus.map (singleIsoQ G L' i' hi').inv ≫
        (etaleR1Shapiro π hπ G).hom =
      DerivedCategory.Plus.Q.map (etaleShapiroGammaComplex π _ φ) ≫
        (etaleGamma X).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ _ L i hi).inv := by
  have := etaleR1DirectImage_unit_isIso π hπ (etaleSheafInDegreeZero X' G)
  have h1 := (etaleLeray π).inv.naturality (singleIsoQ G L' i' hi').inv
  have h2 := etaleLeray_inv_fac' π ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')
  have h5 := ((etaleGamma X).rightDerivedFunctorPlusUnit.naturality φ)
  have hin := etaleShapiro_inner π G L' i' hi' L i hi φ hφ
  simp only [Functor.comp_map] at h1 h5
  have e0 : (etaleR1Shapiro π hπ G).hom = (etaleLeray π).inv.app _ ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        (inv ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
            (etaleSheafInDegreeZero X' G)) ≫
          DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).hom) := rfl
  have h3 : (derivedCompositionUnit (etaleDirectImage π AddCommGrpCat.{u}) (etaleGamma X)).app
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') =
      DerivedCategory.Plus.Q.map ((etaleRestrictionMapCochainComplexPlusCompIso
          (etaleDirectImage π AddCommGrpCat.{u}) (etaleGamma X)).inv.app
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')) ≫
        (etaleGamma X).rightDerivedFunctorPlusUnit.app ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map
          ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')) := by
    simp only [derivedCompositionUnit, NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]
  have hRin : (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L')) ≫
      (etaleGamma X).rightDerivedFunctorPlus.map
        ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlus.map (singleIsoQ G L' i' hi').inv) =
      (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ _ L i hi).inv ≫
        (etaleGamma X).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso π G).inv) ≫
        (etaleGamma X).rightDerivedFunctorPlus.map
          ((etaleDirectImage π AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero X' G)) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg (etaleGamma X).rightDerivedFunctorPlus.map hin).trans
      ((Functor.map_comp _ _ _).trans (whisker_eq _ ((Functor.map_comp _ _ _).trans
        (whisker_eq _ (Functor.map_comp _ _ _))))))
  rw [e0]
  erw [reassoc_of% h1]
  rw [reassoc_of% h2, h3]
  simp only [etaleShapiroGammaComplex, Functor.map_comp, Category.assoc]
  refine whisker_eq _ (whisker_eq _ ?_)
  erw [reassoc_of% hRin]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((eq_whisker h5 _).trans (Category.assoc _ _ _))).symm
  refine whisker_eq _ ?_
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans ((whisker_eq _ ?_).trans (Category.comp_id _))
  refine (Category.assoc _ _ _).trans ((whisker_eq _ (etaleShapiro_map_hom_inv_comp _ _ _)).trans ?_)
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg (etaleGamma X).rightDerivedFunctorPlus.map
    ((Functor.map_comp _ _ _).symm.trans ((congrArg DerivedCategory.Plus.Q.map
      (etaleDirectImageDegreeZeroIso π G).inv_hom_id).trans (CategoryTheory.Functor.map_id _ _)))).trans
    (CategoryTheory.Functor.map_id _ _))

/-- **The Shapiro isomorphism on `Sheaf.H`** (generic form): for `π : X' ⟶ X` with `π_*` exact, the
Shapiro isomorphism `etaleR1Shapiro π hπ G`, transported to `Sheaf.H` by the links, is
`y ↦ mk₀ u ∘ π_*(y)` with `u = etaleShapiroUnit π`. -/
theorem etaleR1Shapiro_sheafH (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
    (G : Sheaf X'.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (e : Sheaf.H G q) :
    etaleHqEquivSheafH X q ((etaleDirectImage π AddCommGrpCat.{u}).obj G)
        (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map (etaleR1Shapiro π hπ G).hom)).hom ((etaleHqEquivSheafH X' q G).symm e)) =
      (Ext.mk₀ (etaleShapiroUnit π)).comp (e.mapExactFunctor (etaleDirectImage π AddCommGrpCat.{u}))
        (zero_add q) := by
  obtain ⟨L', _, i', hi'⟩ := exists_injective_resolution G
  obtain ⟨L, _, i, hi⟩ := exists_injective_resolution ((etaleDirectImage π AddCommGrpCat.{u}).obj G)
  obtain ⟨φ, hφ⟩ := exists_mapExact_lift (etaleDirectImage π AddCommGrpCat.{u}) G L' i' hi' L i
  have hA := extAddEquivOfResolution_mapExactFunctor (etaleDirectImage π AddCommGrpCat.{u}) (etaleConstZ X') G q
    L' i' hi' (etaleShapiroUnit π) L i hi φ hφ e
  have hφP : DerivedCategory.Plus.Q.map ((etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map i' ≫
      (ObjectProperty.homMk φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)) =
      DerivedCategory.Plus.Q.map ((etaleDirectImageDegreeZeroIso π G).hom ≫ i) :=
    plusQ_map_eq_of_Q _ _ hφ
  have hB1 := etaleR1Shapiro_resolution π hπ G L' i' hi' L i hi _ hφP
  have hB2 := etaleCoyonedaChain_shapiro π L' L φ
  set w := (homologyMapIsoRightDerived (etaleConstZ X') G q L' i' hi').inv.hom
    (extAddEquivOfResolution (etaleConstZ X') G q L' i' hi' e) with hw
  have hw' : (homologyMapIsoRightDerived (etaleConstZ X') G q L' i' hi').hom.hom w =
      extAddEquivOfResolution (etaleConstZ X') G q L' i' hi' e :=
    ConcreteCategory.congr_hom ((homologyMapIsoRightDerived (etaleConstZ X') G q L' i' hi').inv_hom_id) _
  have c1 : (etaleHqEquivSheafH X' q G).symm e = etaleHqResolutionClassOf q G L' i' hi' w :=
    (AddEquiv.symm_apply_eq _).2 ((etaleHqEquivSheafH_resolutionClassOf q G L' i' hi' w).trans
      (by rw [hw', AddEquiv.symm_apply_apply])).symm
  rw [c1]
  have m1 := ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans ((congrArg DerivedCategory.Plus.ι.map
        ((Category.assoc _ _ _).trans hB1)).trans (DerivedCategory.Plus.ι.map_comp _ _)))).trans
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _))
  have m2 := ConcreteCategory.congr_hom (uliftHomologyMap_naturality q
    (etaleShapiroGammaComplex π _ (ObjectProperty.homMk φ :
      (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
        (InjectiveObject.ι _).mapCochainComplexPlus.obj L)))
  have m3 := ConcreteCategory.congr_hom (((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1}
    (ComplexShape.up ℤ) (q : ℤ)).map_comp _ _).symm.trans ((congrArg (HomologicalComplex.homologyFunctor
      AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map hB2).trans
        ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map_comp _ _))) w
  have c2 : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map (etaleR1Shapiro π hπ G).hom)).hom (etaleHqResolutionClassOf q G L' i' hi' w) =
      etaleHqResolutionClassOf q ((etaleDirectImage π AddCommGrpCat.{u}).obj G) L i hi
        ((HomologicalComplex.homologyMap (mapExactRho (etaleDirectImage π AddCommGrpCat.{u}) (etaleConstZ X')
          (etaleShapiroUnit π) _ φ) (q : ℤ)).hom w) := by
    refine (congrArg ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map (etaleR1Shapiro π hπ G).hom)).hom
        (etaleHqResolutionClassOf_eq q G L' i' hi' w)).trans (Eq.trans ?_
          (etaleHqResolutionClassOf_eq q ((etaleDirectImage π AddCommGrpCat.{u}).obj G) L i hi _).symm)
    refine (ConcreteCategory.congr_hom m1 _).trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)
    have key : ∀ y, ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (etaleShapiroGammaComplex π _
          (ObjectProperty.homMk φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
              (InjectiveObject.ι _).mapCochainComplexPlus.obj L))))).hom (ULift.down y) =
        ULift.down ((AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (etaleShapiroGammaComplex π _
            (ObjectProperty.homMk φ : (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.obj
              ((InjectiveObject.ι _).mapCochainComplexPlus.obj L') ⟶
                (InjectiveObject.ι _).mapCochainComplexPlus.obj L)))))).hom y) := fun _ => rfl
    refine (key _).trans (congrArg ULift.down ?_)
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ((m2 _).symm.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (m3.trans (ConcreteCategory.comp_apply _ _ _))
  refine (congrArg (etaleHqEquivSheafH X q ((etaleDirectImage π AddCommGrpCat.{u}).obj G)) c2).trans ?_
  refine (etaleHqEquivSheafH_resolutionClassOf q ((etaleDirectImage π AddCommGrpCat.{u}).obj G) L i hi _).trans ?_
  exact (AddEquiv.symm_apply_eq _).2 hA.symm

end Resolution

end ZInQ.Manuscript.RC.KatoSupport
