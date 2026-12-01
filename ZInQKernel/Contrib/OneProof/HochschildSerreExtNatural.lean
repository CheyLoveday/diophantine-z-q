import ZInQKernel.Contrib.OneProof.HochschildSerreExtComparison

/-! # Naturality of `Ext^n(X, M) ≅ H^n(R Hom(X, -)(M[0]))` in `M`

Let `C` be an abelian category with enough injectives. `extAddEquivOfResolution X M n L i hi`
identifies `Ext^n(X, M)` with `H^n(R Hom(X, -)(M[0]))` through an injective resolution
`i : M[0] ⟶ L`, by five steps: morphisms in the derived category, morphisms in the homotopy
category (`L` is K-injective), cohomology classes of the Hom complex, the homology of the Hom
complex, and the derived-functor unit, an isomorphism on complexes of injectives.

Here we prove that it is natural in `M`. For `f : M ⟶ M'` and a morphism of resolutions
`φ : L ⟶ L'` with `i ≫ φ = f[0] ≫ i'` in the derived category,
`extAddEquivOfResolution_naturality` says that `x ↦ x ∘ f` corresponds to
`H^n(R Hom(X, -)(f[0]))`. Each step is natural (`ext_homAddEquiv_comp_mk₀`,
`derivedHomAddEquivHomotopyHom_natural`, `cohomologyClass_homAddEquiv_symm_comp`,
`homologyAddEquiv_symm_postcomp`, `homComplexSingleIso_homology_naturality`,
`homologyMapIsoRightDerived_naturality`); such a `φ` always exists (`exists_resolution_lift`,
by K-injectivity of `L'`). Hence the identifications with the chosen resolutions are natural
(`extAddEquivHomologyRightDerivedHom_naturality`), and so is the version for a functor
`F ≅ Hom(X, -)` (`extAddEquivHomologyRightDerivedOfIso_naturality`).

Auxiliary constructions: postcomposition on Hom complexes (`homComplexPostcomp`), on cocycles
(`cocyclePostcomp`) and on cohomology classes (`cohomologyClassPostcomp`), with the induced
map of left homology data (`homComplexPostcompMapData`).
-/

noncomputable section

universe w v u

open CategoryTheory Category Limits Abelian Opposite CochainComplex CochainComplex.HomComplex

namespace CategoryTheory.HochschildSerreExt

variable {C : Type u} [Category.{v} C] [Abelian C]

section Postcomp

variable {K L L' : CochainComplex C ℤ} (φ : L ⟶ L')

/-- Postcomposition with `φ` on Hom complexes. -/
noncomputable def homComplexPostcomp : HomComplex K L ⟶ HomComplex K L' where
  f p := AddCommGrpCat.ofHom
    { toFun := fun α => α.comp (Cochain.ofHom φ) (add_zero p)
      map_zero' := by simp
      map_add' := fun a b => by simp [Cochain.add_comp] }
  comm' p q _ := by
    ext α
    exact (δ_comp_ofHom α φ q)

/-- Postcomposition with `φ` on cocycles. -/
noncomputable def cocyclePostcomp (n : ℤ) : Cocycle K L n →+ Cocycle K L' n where
  toFun z := z.postcomp φ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [Cochain.add_comp]

/-- Postcomposition with `φ` on cohomology classes. -/
noncomputable def cohomologyClassPostcomp (n : ℤ) :
    CohomologyClass K L n →+ CohomologyClass K L' n :=
  CohomologyClass.descAddMonoidHom
    ((CohomologyClass.mkAddMonoidHom K L' n).comp (cocyclePostcomp φ n)) (by
      intro z hz
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, CohomologyClass.mkAddMonoidHom_apply,
        CohomologyClass.mk_eq_zero_iff]
      rw [mem_coboundaries_iff _ (n - 1) (by simp)] at hz ⊢
      obtain ⟨β, hβ⟩ := hz
      refine ⟨β.comp (Cochain.ofHom φ) (add_zero _), ?_⟩
      rw [δ_comp_ofHom, hβ]
      rfl)

theorem cohomologyClassPostcomp_mk (n : ℤ) (z : Cocycle K L n) :
    cohomologyClassPostcomp φ n (CohomologyClass.mk z) = CohomologyClass.mk (z.postcomp φ) :=
  rfl

/-- The map of left homology data induced by postcomposition. -/
noncomputable def homComplexPostcompMapData (n : ℤ) :
    ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℤ) n).map
        (homComplexPostcomp (K := K) φ))
      (leftHomologyData K L n) (leftHomologyData K L' n) where
  φK := AddCommGrpCat.ofHom (cocyclePostcomp φ n)
  φH := AddCommGrpCat.ofHom (cohomologyClassPostcomp φ n)
  commi := by ext; rfl
  commf' := by
    ext x
    exact Cocycle.ext (δ_comp_ofHom _ φ _).symm
  commπ := by ext; rfl

theorem homologyAddEquiv_symm_postcomp (n : ℤ) (c : CohomologyClass K L n) :
    (homologyAddEquiv K L' n).symm (cohomologyClassPostcomp φ n c) =
      (HomologicalComplex.homologyMap (homComplexPostcomp (K := K) φ) n).hom
        ((homologyAddEquiv K L n).symm c) := by
  have h := congrArg (fun g => g.hom ((homologyAddEquiv K L n).symm c))
    (homComplexPostcompMapData (K := K) φ n).homologyMap_comm
  apply (homologyAddEquiv K L' n).injective
  rw [AddEquiv.apply_symm_apply]
  exact (h.trans (congrArg (cohomologyClassPostcomp φ n)
    ((homologyAddEquiv K L n).apply_symm_apply c))).symm

end Postcomp


section Natural

variable (X : C) {L L' : CochainComplex C ℤ} (φ : L ⟶ L') (n : ℤ)

/-- Cohomology classes and morphisms in the homotopy category: naturality in the target. -/
theorem cohomologyClass_homAddEquiv_symm_comp
    (k : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj ((singleFunctor C 0).obj X) ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (L⟦n⟧)) :
    CohomologyClass.homAddEquiv.symm (k ≫ (HomotopyCategory.quotient C _).map (φ⟦n⟧')) =
      cohomologyClassPostcomp φ n (CohomologyClass.homAddEquiv.symm k) := by
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective k
  have h1 : ∀ {M : CochainComplex C ℤ} (g : (singleFunctor C 0).obj X ⟶ M⟦n⟧),
      CohomologyClass.homAddEquiv.symm ((HomotopyCategory.quotient C _).map g) =
        CohomologyClass.mk (Cocycle.equivHomShift g) := by
    intro M g
    apply CohomologyClass.homAddEquiv.injective
    rw [AddEquiv.apply_symm_apply, CohomologyClass.homAddEquiv_apply, CohomologyClass.toHom_mk]
    congr 1
    exact (Cocycle.equivHomShift.symm_apply_apply g).symm
  rw [← Functor.map_comp, h1, h1, cohomologyClassPostcomp_mk, Cocycle.equivHomShift_comp_shift]

/-- The identification of Hom complexes out of a single complex is natural in the target. -/
theorem homComplexSingleIso_naturality :
    homComplexPostcomp (K := (singleFunctor C 0).obj X) φ ≫ (homComplexSingleIso X L').hom =
      (homComplexSingleIso X L).hom ≫
        ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ := by
  ext p α
  obtain ⟨f, rfl⟩ := Cochain.fromSingleMk_surjective α p (zero_add p)
  change Cochain.fromSingleEquiv (zero_add p)
      ((Cochain.fromSingleMk f (zero_add p)).comp (Cochain.ofHom φ) (add_zero p)) =
    Cochain.fromSingleEquiv (zero_add p) (Cochain.fromSingleMk f (zero_add p)) ≫ φ.f p
  rw [Cochain.fromSingleEquiv_fromSingleMk]
  simp [Cochain.fromSingleEquiv]

end Natural

section Derived

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}]

/-- `M ↦ M[0]` on morphisms, as bounded below complexes. -/
noncomputable def singlePlusMap {M M' : C} (f : M ⟶ M') : singlePlus M ⟶ singlePlus M' :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

variable (X : C) {M M' : C} (f : M ⟶ M') (n : ℕ) {L L' : CochainComplex.Plus (InjectiveObject C)}
  (i : singlePlus M ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L)
  (hi : CochainComplex.Plus.quasiIso C i)
  (i' : singlePlus M' ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L')
  (hi' : CochainComplex.Plus.quasiIso C i')
  (φ : (InjectiveObject.ι C).mapCochainComplexPlus.obj L ⟶
    (InjectiveObject.ι C).mapCochainComplexPlus.obj L')

omit [EnoughInjectives C] [HasDerivedCategory AddCommGrpCat.{v}] in
theorem derivedHomAddEquivHomotopyHom_natural (hφ : DerivedCategory.Q.map (i ≫ φ).hom = DerivedCategory.Q.map (singlePlusMap f ≫ i').hom)
    (y : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj X) ⟶
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M))⟦(n : ℤ)⟧) :
    derivedHomAddEquivHomotopyHom X M' n L' i' hi'
        (y ≫ (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f))⟦(n : ℤ)⟧') =
      derivedHomAddEquivHomotopyHom X M n L i hi y ≫
        (HomotopyCategory.quotient C _).map (φ.hom⟦(n : ℤ)⟧') := by
  have : (((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L'.obj))
  have hb := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj ((CochainComplex.singleFunctor C 0).obj X))
    ((((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L'.obj)⟦(n : ℤ)⟧)
  apply hb.1
  have hE : ∀ {A B : HomotopyCategory C (ComplexShape.up ℤ)} (hAB : Function.Bijective
      (DerivedCategory.Qh.mapAddHom (X := A) (Y := B))) (z : DerivedCategory.Qh.obj A ⟶ DerivedCategory.Qh.obj B),
      DerivedCategory.Qh.map ((AddEquiv.ofBijective _ hAB).symm z) = z :=
    fun hAB z => AddEquiv.apply_symm_apply (AddEquiv.ofBijective _ hAB) z
  simp only [derivedHomAddEquivHomotopyHom]
  erw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, hE,
    AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply, Functor.map_comp, hE]
  simp only [postIsoAddEquiv_apply, preIsoAddEquiv_apply, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  erw [postIsoAddEquiv_apply, postIsoAddEquiv_apply]
  simp only [Functor.mapIso_hom, asIso_hom]
  have h1 := ((DerivedCategory.quotientCompQhIso C).inv.naturality (φ.hom⟦(n : ℤ)⟧')).symm
  have h2 := (Functor.commShiftIso DerivedCategory.Q (n : ℤ)).inv.naturality φ.hom
  have h3 : (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f))⟦(n : ℤ)⟧' ≫
      (DerivedCategory.Q.map i'.hom)⟦(n : ℤ)⟧' =
        (DerivedCategory.Q.map i.hom)⟦(n : ℤ)⟧' ≫ (DerivedCategory.Q.map φ.hom)⟦(n : ℤ)⟧' := by
    have h := congrArg (fun g => g⟦(n : ℤ)⟧') hφ
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at h
    exact h.symm
  simp only [Functor.comp_map] at h1 h2
  rw [h1, ← reassoc_of% h2]
  have key : (DerivedCategory.quotientCompQhIso C).hom.app ((CochainComplex.singleFunctor C 0).obj X) ≫
      ((y ≫ (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f))⟦(n : ℤ)⟧') ≫
        (DerivedCategory.Q.map i'.hom)⟦(n : ℤ)⟧') ≫
          (Functor.commShiftIso DerivedCategory.Q (n : ℤ)).inv.app
            ((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj ≫
            (DerivedCategory.quotientCompQhIso C).inv.app
              (((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj⟦(n : ℤ)⟧) =
    (DerivedCategory.quotientCompQhIso C).hom.app ((CochainComplex.singleFunctor C 0).obj X) ≫
      (y ≫ (DerivedCategory.Q.map i.hom)⟦(n : ℤ)⟧') ≫ (DerivedCategory.Q.map φ.hom)⟦(n : ℤ)⟧' ≫
          (Functor.commShiftIso DerivedCategory.Q (n : ℤ)).inv.app
            ((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj ≫
            (DerivedCategory.quotientCompQhIso C).inv.app
              (((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj⟦(n : ℤ)⟧) := by
    simp only [Category.assoc]
    rw [reassoc_of% h3]
    exact congrArg (fun z => _ ≫ y ≫ z) (Category.assoc _ _ _)
  exact key


omit [EnoughInjectives C] [HasDerivedCategory AddCommGrpCat.{v}] in
theorem ext_homAddEquiv_comp_mk₀ [HasExt.{w} C] (x : Ext.{w} X M n) :
    Ext.homAddEquiv (x.comp (Ext.mk₀ f) (add_zero n)) =
      Ext.homAddEquiv x ≫
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f))⟦(n : ℤ)⟧' := by
  rw [Ext.homAddEquiv_apply, Ext.homAddEquiv_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  rfl

omit [EnoughInjectives C] [HasDerivedCategory AddCommGrpCat.{v}] in
theorem singleIsoQ_naturality (hφ : DerivedCategory.Q.map (i ≫ φ).hom = DerivedCategory.Q.map (singlePlusMap f ≫ i').hom) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (singleIsoQ M' L' i' hi').hom =
      (singleIsoQ M L i hi).hom ≫ DerivedCategory.Plus.Q.map φ := by
  apply ObjectProperty.hom_ext
  have h := hφ
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp] at h
  change DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f) ≫
      (𝟙 _ ≫ DerivedCategory.Q.map i'.hom) =
    (𝟙 _ ≫ DerivedCategory.Q.map i.hom) ≫ DerivedCategory.Q.map φ.hom
  simp only [Category.id_comp]
  exact h.symm

theorem homologyMapIsoRightDerived_naturality (hφ : DerivedCategory.Q.map (i ≫ φ).hom = DerivedCategory.Q.map (singlePlusMap f ≫ i').hom) :
    HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom)
          (n : ℤ) ≫ (homologyMapIsoRightDerived X M' n L' i' hi').hom =
      (homologyMapIsoRightDerived X M n L i hi).hom ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map
          ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  have h1 : HomologicalComplex.homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom)
        (n : ℤ) ≫ ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} (n : ℤ)).app
          (((preadditiveCoyoneda.obj (op X)).mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L')).obj)).inv =
      ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} (n : ℤ)).app
          (((preadditiveCoyoneda.obj (op X)).mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj)).inv ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map
          (DerivedCategory.Plus.Q.map ((preadditiveCoyoneda.obj (op X)).mapCochainComplexPlus.map φ)) :=
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} (n : ℤ)).inv.naturality
      (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom)
  have h2 := (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlusUnit.naturality φ
  have h3 : DerivedCategory.Plus.Q.map φ ≫ (singleIsoQ M' L' i' hi').inv =
      (singleIsoQ M L i hi).inv ≫ (DerivedCategory.Plus.singleFunctor C 0).map f := by
    rw [Iso.comp_inv_eq, Category.assoc, singleIsoQ_naturality f i hi i' hi' φ hφ,
      Iso.inv_hom_id_assoc]
  simp only [Functor.comp_map] at h2
  have e : ∀ {M₀ : C} {L₀ : CochainComplex.Plus (InjectiveObject C)}
      (i₀ : singlePlus M₀ ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L₀)
      (hi₀ : CochainComplex.Plus.quasiIso C i₀),
      (homologyMapIsoRightDerived X M₀ n L₀ i₀ hi₀).hom =
        ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{v} (n : ℤ)).app
          (((preadditiveCoyoneda.obj (op X)).mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L₀)).obj)).inv ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map
          ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj L₀)) ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map
          ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map (singleIsoQ M₀ L₀ i₀ hi₀).inv) := fun _ _ => rfl
  have E1 : (DerivedCategory.Plus.Q.map ((preadditiveCoyoneda.obj (op X)).mapCochainComplexPlus.map φ)) ≫ (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj L') ≫ (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map (singleIsoQ M' L' i' hi').inv =
      (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) ≫ (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map (singleIsoQ M L i hi).inv ≫ (preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f) := by
    rw [reassoc_of% h2, ← Functor.map_comp, h3, Functor.map_comp]
  have HE1 := congrArg (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map E1
  simp only [Functor.map_comp] at HE1
  rw [e, e]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) HE1).trans <|
      (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

omit [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}] in
theorem homComplexSingleIso_homology_naturality (z) :
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
        (homComplexSingleIso X (((InjectiveObject.ι C).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L'.obj))).hom.hom
        ((HomologicalComplex.homologyMap (homComplexPostcomp
          (K := (CochainComplex.singleFunctor C 0).obj X) φ.hom) (n : ℤ)).hom z) =
      (HomologicalComplex.homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom)
          (n : ℤ)).hom
        (((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
          (homComplexSingleIso X (((InjectiveObject.ι C).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L.obj))).hom.hom z) := by
  have hmor : HomologicalComplex.homologyMap (homComplexPostcomp
        (K := (CochainComplex.singleFunctor C 0).obj X) φ.hom) (n : ℤ) ≫
        ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
          (homComplexSingleIso X (((InjectiveObject.ι C).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L'.obj))).hom =
      ((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
          (homComplexSingleIso X (((InjectiveObject.ι C).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L.obj))).hom ≫
        HomologicalComplex.homologyMap (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map φ.hom) (n : ℤ) := by
    rw [Functor.mapIso_hom, Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
      HomologicalComplex.homologyFunctor_map]
    exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · (n : ℤ))
        (homComplexSingleIso_naturality X φ.hom)).trans (HomologicalComplex.homologyMap_comp _ _ _))
  exact congrArg (fun g => g.hom z) hmor

omit [EnoughInjectives C] [HasDerivedCategory AddCommGrpCat.{v}] in
include hi in
/-- A morphism `f` lifts to the resolutions, compatibly in the derived category. -/
theorem exists_resolution_lift :
    ∃ φ : (InjectiveObject.ι C).mapCochainComplexPlus.obj L ⟶
        (InjectiveObject.ι C).mapCochainComplexPlus.obj L',
      DerivedCategory.Q.map (i ≫ φ).hom = DerivedCategory.Q.map (singlePlusMap f ≫ i').hom := by
  have : QuasiIso i.hom := hi
  have : IsIso (DerivedCategory.Q.map i.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := i.hom)).2 inferInstance
  have : (((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj).IsKInjective :=
    (inferInstance : CochainComplex.IsKInjective
      (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L'.obj))
  let ψ := inv (DerivedCategory.Q.map i.hom) ≫ DerivedCategory.Q.map (singlePlusMap f ≫ i').hom
  obtain ⟨k, hk⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L).obj)
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L').obj).2
      ((DerivedCategory.quotientCompQhIso C).hom.app _ ≫ ψ ≫
        (DerivedCategory.quotientCompQhIso C).inv.app _)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective k
  refine ⟨ObjectProperty.homMk g, ?_⟩
  have hg : DerivedCategory.Q.map g = ψ := by
    have h := DerivedCategory.quotientCompQhIso_hom_naturality g
    rw [hk, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      cancel_epi] at h
    exact h.symm
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  change DerivedCategory.Q.map i.hom ≫ DerivedCategory.Q.map g = _
  rw [hg, IsIso.hom_inv_id_assoc]

theorem extAddEquivOfResolution_apply [HasExt.{w} C] {M₀ : C} {L₀ : CochainComplex.Plus (InjectiveObject C)}
    (i₀ : singlePlus M₀ ⟶ (InjectiveObject.ι C).mapCochainComplexPlus.obj L₀)
    (hi₀ : CochainComplex.Plus.quasiIso C i₀) (x : Ext.{w} X M₀ n) :
    extAddEquivOfResolution X M₀ n L₀ i₀ hi₀ x =
      (homologyMapIsoRightDerived X M₀ n L₀ i₀ hi₀).hom.hom
        (((HomologicalComplex.homologyFunctor AddCommGrpCat.{v} (ComplexShape.up ℤ) (n : ℤ)).mapIso
          (homComplexSingleIso X (((InjectiveObject.ι C).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L₀.obj))).hom.hom
          ((homologyAddEquiv _ _ _).symm (CohomologyClass.homAddEquiv.symm
            (derivedHomAddEquivHomotopyHom X M₀ n L₀ i₀ hi₀ (Ext.homAddEquiv x))))) :=
  rfl

theorem extAddEquivOfResolution_naturality [HasExt.{w} C] (hφ : DerivedCategory.Q.map (i ≫ φ).hom = DerivedCategory.Q.map (singlePlusMap f ≫ i').hom)
    (x : Ext.{w} X M n) :
    extAddEquivOfResolution X M' n L' i' hi' (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map
        ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor C 0).map f))).hom
        (extAddEquivOfResolution X M n L i hi x) := by
  rw [extAddEquivOfResolution_apply, extAddEquivOfResolution_apply, ext_homAddEquiv_comp_mk₀,
    derivedHomAddEquivHomotopyHom_natural X f n i hi i' hi' φ hφ,
    cohomologyClass_homAddEquiv_symm_comp, homologyAddEquiv_symm_postcomp,
    homComplexSingleIso_homology_naturality]
  exact ConcreteCategory.congr_hom (homologyMapIsoRightDerived_naturality X f n i hi i' hi' φ hφ) _

end Derived

section Chosen

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory AddCommGrpCat.{v}]
  [HasExt.{w} C] (X : C) {M M' : C} (f : M ⟶ M') (n : ℕ)

/-- **Naturality** of `Ext^n(X, M) ≅ H^n(R Hom(X, -)(M[0]))` in `M`. -/
theorem extAddEquivHomologyRightDerivedHom_naturality (x : Ext.{w} X M n) :
    extAddEquivHomologyRightDerivedHom X M' n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map ((preadditiveCoyoneda.obj (op X)).rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor C 0).map f))).hom
        (extAddEquivHomologyRightDerivedHom X M n x) := by
  obtain ⟨φ, hφ⟩ := exists_resolution_lift f
    (exists_injective_resolution M).choose_spec.choose_spec.choose
    (exists_injective_resolution M).choose_spec.choose_spec.choose_spec
    (exists_injective_resolution M').choose_spec.choose_spec.choose
  exact extAddEquivOfResolution_naturality X f n _
    (exists_injective_resolution M).choose_spec.choose_spec.choose_spec _
    (exists_injective_resolution M').choose_spec.choose_spec.choose_spec φ hφ x

theorem extAddEquivHomologyRightDerivedOfIso_apply (F : C ⥤ AddCommGrpCat.{v}) [F.Additive]
    (e : F ≅ preadditiveCoyoneda.obj (op X)) {M₀ : C} (x : Ext.{w} X M₀ n) :
    extAddEquivHomologyRightDerivedOfIso X M₀ n F e x =
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map ((rightDerivedFunctorPlusIsoOfIso e).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj M₀))).hom
        (extAddEquivHomologyRightDerivedHom X M₀ n x) :=
  rfl

/-- **Naturality** of `Ext^n(X, M) ≅ H^n(R F(M[0]))` in `M`, for `F ≅ Hom(X, -)`. -/
theorem extAddEquivHomologyRightDerivedOfIso_naturality (F : C ⥤ AddCommGrpCat.{v}) [F.Additive]
    (e : F ≅ preadditiveCoyoneda.obj (op X)) (x : Ext.{w} X M n) :
    extAddEquivHomologyRightDerivedOfIso X M' n F e (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{v} (n : ℤ)).map (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f))).hom
        (extAddEquivHomologyRightDerivedOfIso X M n F e x) := by
  rw [extAddEquivHomologyRightDerivedOfIso_apply, extAddEquivHomologyRightDerivedOfIso_apply,
    extAddEquivHomologyRightDerivedHom_naturality, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    (rightDerivedFunctorPlusIsoOfIso e).inv.naturality]

end Chosen

end CategoryTheory.HochschildSerreExt
