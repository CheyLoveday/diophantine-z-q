import ZInQKernel.Contrib.OneProof.EtaleRUExtExplicit
import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactRho
import ZInQKernel.Contrib.OneProof.HochschildSerreExtExactLift

/-! # Restriction of derived sections on `Sheaf.H` is the Ext map of the exact inverse image

For `g : T ⟶ Y` and `c : ℤ_T ⟶ g^* ℤ_Y` with `EtaleConstZPullbackCompat g c` (in degree `0`,
`c ≫ g^*(−)` on `Hom(ℤ, −)` is pull-back of sections), `etaleLocalSquare_sheafH`: the derived restriction
`etaleLocalSquareHom₂ g F`, transported to `Sheaf.H` along the links `H^q(RΓ(F[0])) ≃ Sheaf.H F q`, is
`x ↦ mk₀ c ∘ g^*(x)`. Proof through injective resolutions: `exists_mapExact_lift` (the comparison
`φ : g^* L ⟶ L'`), the Ext side (`extAddEquivOfResolution_mapExactFunctor`), the derived side
(`etaleLocalSquareHom₂_resolution`), the link (`etaleHqEquivSheafH_resolutionClassOf`,
`etaleHqResolutionClassOf_eq`) and the chain-level comparison `etaleCoyonedaChain_pullback`.
-/

noncomputable section

universe u

open CategoryTheory Category Limits Abelian Opposite AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.HochschildSerre CategoryTheory.HochschildSerreExt

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

variable {T Y : Scheme.{u}} (g : T ⟶ Y) (c : etaleConstZ T ⟶ (etaleInverseImage g).obj (etaleConstZ Y))

/-- The degree-zero compatibility of `c : ℤ_T ⟶ g^* ℤ_Y` with pull-back of sections. -/
def EtaleConstZPullbackCompat : Prop :=
  ∀ (I : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (f : etaleConstZ Y ⟶ I),
    etaleConstZHomAddEquiv T _ (c ≫ (etaleInverseImage g).map f) =
      ((etaleGammaPullback g).app I).hom (etaleConstZHomAddEquiv Y I f)

/-- **(B2)** On chains: the corepresentation turns `f ↦ c ≫ g^* f ≫ φ` into pull-back of sections
followed by `Γ_T(φ)`. -/
theorem etaleCoyonedaChain_pullback (hc : EtaleConstZPullbackCompat g c)
    (L : CochainComplex.Plus (InjectiveObject (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})))
    (L' : CochainComplex.Plus (InjectiveObject (Sheaf T.smallEtaleTopology AddCommGrpCat.{u})))
    (φ : ((etaleInverseImage g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj ⟶
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L').obj) :
    ((etaleCoyonedaChain L).hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
        ((etaleGamma Y).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))) ≫
      (AddCommGrpCat.uliftFunctor.{u + 1, u}.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (etaleGammaPullbackComplex g _ (ObjectProperty.homMk φ :
          (etaleInverseImage g).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶
            (InjectiveObject.ι _).mapCochainComplexPlus.obj L')).hom =
    mapExactRho (etaleInverseImage g) (etaleConstZ Y) c _ φ ≫
      ((etaleCoyonedaChain L').hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
        ((etaleGamma T).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L'))) := by
  refine HomologicalComplex.hom_ext _ _ (fun p => ?_)
  refine AddCommGrpCat.ext (fun f => ?_)
  change ULift.up (((etaleGamma T).map (φ.f p)).hom (((etaleGammaPullback g).app _).hom
      (etaleConstZHomAddEquiv Y _ f))) =
    ULift.up (etaleConstZHomAddEquiv T _ (((mapExactRho (etaleInverseImage g) (etaleConstZ Y) c _ φ).f p).hom f))
  refine congrArg ULift.up ?_
  let f' : etaleConstZ Y ⟶ ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj.X p := f
  refine Eq.trans ?_ (congrArg (etaleConstZHomAddEquiv T _)
    (mapExactRho_f (etaleInverseImage g) (etaleConstZ Y) c _ φ p f')).symm
  rw [← Category.assoc, etaleConstZHomAddEquiv_comp, hc]
  rfl


variable (q : ℕ)

section Class

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
  (L : CochainComplex.Plus (InjectiveObject (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})))
  (i : HochschildSerreExt.singlePlus F ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  (hi : CochainComplex.Plus.quasiIso _ i)

/-- The class in `H^q(RΓ(F[0]))` of `w ∈ H^q(Hom(ℤ, L))`. -/
def etaleHqResolutionClassOf
    (w : (((preadditiveCoyoneda.obj (op (etaleConstZ X))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).homology (q : ℤ)) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj (DerivedCategory.Plus.ι.obj
      ((etaleGamma X).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
  etaleHqResolutionClass q F L i hi (((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} (q : ℤ)).map
      ((preadditiveCoyoneda.obj (op (etaleConstZ X))).rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))).hom
    (((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u + 1} (q : ℤ)).inv.app _).hom w))

theorem etaleHqEquivSheafH_resolutionClassOf
    (w : (((preadditiveCoyoneda.obj (op (etaleConstZ X))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).homology (q : ℤ)) :
    etaleHqEquivSheafH X q F (etaleHqResolutionClassOf q F L i hi w) =
      (extAddEquivOfResolution (etaleConstZ X) F q L i hi).symm
        ((homologyMapIsoRightDerived (etaleConstZ X) F q L i hi).hom.hom w) :=
  (etaleHqEquivSheafH_resolutionClass q F L i hi _).trans rfl

theorem etaleHqResolutionClassOf_eq
    (w : (((preadditiveCoyoneda.obj (op (etaleConstZ X))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).homology (q : ℤ)) :
    etaleHqResolutionClassOf q F L i hi w =
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlusUnit.app
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≫
          (etaleGamma X).rightDerivedFunctorPlus.map (singleIsoQ F L i hi).inv))).hom
      (ULift.down ((uliftHomologyMap q ((etaleGamma X).mapCochainComplexPlus.obj
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L))).hom
        (((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map
          ((etaleCoyonedaChain L).hom ≫ AddCommGrpCat.uliftFunctor.{u + 1, u}.mapCochainComplexPlusCompι.hom.app
            ((etaleGamma X).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))).hom w))) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (etaleHqResolutionMapD_unit q F L i hi) w)

end Class

/-- `Plus.Q` of a morphism of complexes is determined by its image in the unbounded derived category. -/
theorem plusQ_map_eq_of_Q {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {K K' : CochainComplex.Plus A} (f f' : K ⟶ K')
    (h : DerivedCategory.Q.map f.hom = DerivedCategory.Q.map f'.hom) :
    DerivedCategory.Plus.Q.map f = DerivedCategory.Plus.Q.map f' :=
  DerivedCategory.Plus.ι.map_injective h

/-- **`R_U` on `Sheaf.H` is the Ext map of the exact inverse image** (generic form): for a morphism
`g : T ⟶ Y` and `c : ℤ_T ⟶ g^* ℤ_Y` compatible with pull-back of sections, the derived restriction
`etaleLocalSquareHom₂ g F`, transported to `Sheaf.H` by the links, is `x ↦ mk₀ c ∘ g^*(x)`. -/
theorem etaleLocalSquare_sheafH (hc : EtaleConstZPullbackCompat g c) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
    (e : Sheaf.H F q) :
    etaleHqEquivSheafH T q ((etaleInverseImage g).obj F)
        (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ g F))).hom ((etaleHqEquivSheafH Y q F).symm e)) =
      (Ext.mk₀ c).comp (e.mapExactFunctor (etaleInverseImage g)) (zero_add q) := by
  obtain ⟨L, _, i, hi⟩ := exists_injective_resolution F
  obtain ⟨L', _, i', hi'⟩ := exists_injective_resolution ((etaleInverseImage g).obj F)
  obtain ⟨φ, hφ⟩ := exists_mapExact_lift (etaleInverseImage g) F L i hi L' i'
  have hA := extAddEquivOfResolution_mapExactFunctor (etaleInverseImage g) (etaleConstZ Y) F q L i hi c L' i' hi'
    φ hφ e
  have hφP : DerivedCategory.Plus.Q.map ((etaleInverseImage g).mapCochainComplexPlus.map i ≫
      (ObjectProperty.homMk φ : (etaleInverseImage g).mapCochainComplexPlus.obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L')) =
      DerivedCategory.Plus.Q.map ((etaleInverseImageDegreeZeroIso g F).hom ≫ i') :=
    plusQ_map_eq_of_Q _ _ hφ
  have hB1 := etaleLocalSquareHom₂_resolution g F L i hi L' i' hi' _ hφP
  have hB2 := etaleCoyonedaChain_pullback g c hc L L' φ
  set w := (homologyMapIsoRightDerived (etaleConstZ Y) F q L i hi).inv.hom
    (extAddEquivOfResolution (etaleConstZ Y) F q L i hi e) with hw
  have hw' : (homologyMapIsoRightDerived (etaleConstZ Y) F q L i hi).hom.hom w =
      extAddEquivOfResolution (etaleConstZ Y) F q L i hi e :=
    ConcreteCategory.congr_hom ((homologyMapIsoRightDerived (etaleConstZ Y) F q L i hi).inv_hom_id) _
  have c1 : (etaleHqEquivSheafH Y q F).symm e = etaleHqResolutionClassOf q F L i hi w :=
    (AddEquiv.symm_apply_eq _).2 ((etaleHqEquivSheafH_resolutionClassOf q F L i hi w).trans
      (by rw [hw', AddEquiv.symm_apply_apply])).symm
  rw [c1]
  have m1 := ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _).symm.trans
    ((congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans ((congrArg DerivedCategory.Plus.ι.map
        ((Category.assoc _ _ _).trans hB1)).trans (DerivedCategory.Plus.ι.map_comp _ _)))).trans
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map_comp _ _))
  have m2 := ConcreteCategory.congr_hom (uliftHomologyMap_naturality q
    (etaleGammaPullbackComplex g _ (ObjectProperty.homMk φ :
      (etaleInverseImage g).mapCochainComplexPlus.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶
        (InjectiveObject.ι _).mapCochainComplexPlus.obj L')))
  have m3 := ConcreteCategory.congr_hom (((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ)
    (q : ℤ)).map_comp _ _).symm.trans ((congrArg (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1}
      (ComplexShape.up ℤ) (q : ℤ)).map hB2).trans
        ((HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℤ) (q : ℤ)).map_comp _ _))) w
  have c2 : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ g F))).hom (etaleHqResolutionClassOf q F L i hi w) =
      etaleHqResolutionClassOf q ((etaleInverseImage g).obj F) L' i' hi'
        ((HomologicalComplex.homologyMap (mapExactRho (etaleInverseImage g) (etaleConstZ Y) c _ φ) (q : ℤ)).hom w) := by
    refine (congrArg ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ g F))).hom
        (etaleHqResolutionClassOf_eq q F L i hi w)).trans (Eq.trans ?_
          (etaleHqResolutionClassOf_eq q ((etaleInverseImage g).obj F) L' i' hi' _).symm)
    refine (ConcreteCategory.congr_hom m1 _).trans ?_
    refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)
    have key : ∀ y, ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
        (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (etaleGammaPullbackComplex g _
          (ObjectProperty.homMk φ : (etaleInverseImage g).mapCochainComplexPlus.obj
            ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶ (InjectiveObject.ι _).mapCochainComplexPlus.obj L'))))).hom
          (ULift.down y) =
        ULift.down ((AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (etaleGammaPullbackComplex g _
            (ObjectProperty.homMk φ : (etaleInverseImage g).mapCochainComplexPlus.obj
              ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ⟶
                (InjectiveObject.ι _).mapCochainComplexPlus.obj L')))))).hom y) := fun _ => rfl
    refine (key _).trans (congrArg ULift.down ?_)
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ((m2 _).symm.trans ?_)
    refine (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ ?_)
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (m3.trans (ConcreteCategory.comp_apply _ _ _))
  refine (congrArg (etaleHqEquivSheafH T q ((etaleInverseImage g).obj F)) c2).trans ?_
  refine (etaleHqEquivSheafH_resolutionClassOf q ((etaleInverseImage g).obj F) L' i' hi' _).trans ?_
  exact (AddEquiv.symm_apply_eq _).2 hA.symm

end ZInQ.Manuscript.RC.KatoSupport
