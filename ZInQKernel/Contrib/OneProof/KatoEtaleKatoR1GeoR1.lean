import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Geo

/-! # Kato's geometric restriction and the coefficient-form local restriction

Notation as in `KatoEtaleKatoR1Geo`, `KatoEtaleLocalCoefficient` and
`KatoEtaleLocalCoefficientGlobal`: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`, `j : U ⟶ Y`,
`π : Y_n ⟶ Y`, `π_U : U_n ⟶ U`, `j_n : U_n ⟶ Y_n`, `g : Spec ℚ₂ ⟶ Y`, `g' : Spec L'_n ⟶ Y_n`,
`ε : Spec L'_n ⟶ Spec ℚ₂`.

* `katoR1GS_shapiroY`: the Shapiro isomorphism on `Y` is the Shapiro isomorphism of `π` followed by
  `π_* j_{n*} ≅ j_* π_{U*}`.
* `katoR1GS_shapiro_compat` (**Shapiro compatibility**): Kato's restriction `katoR1GeoDer`, followed by
  Shapiro for `ε` and `katoLCPadicInducedIso`, is Shapiro on `Y`, `katoGBInducedIsoTower`, the inverse
  of `katoLCGlobalIso`, the local restriction `katoLCLocalRes` and `katoGPIso ⊗ ℤ[G_n]`.
* `katoR1GeoHyp_of_R1`: R1 with a translation `τ n` uniform in the coefficients gives
  `katoR1GeoHyp` for the translation `(katoKOC n)⁻¹ * τ n`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale Algebra.TensorProduct.rightAlgebra

section ShapiroY

universe u

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y) (hsq : j' ≫ πY = π ≫ j)
  (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- The underived tail of the Shapiro isomorphism on `Y`, after the degree-zero comparison of
`j'_*`. -/
theorem katoR1GS_tail (G : EtaleAb U') :
    (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleDirectImageDegreeZeroIso j' G).inv ≫ etaleShTYTail j j' π πY hsq G =
      (etaleDirectImageDegreeZeroIso πY ((etaleDirectImage j' AddCommGrpCat.{u}).obj G)).hom ≫
        etaleSheafInDegreeZeroMap Y ((etaleR1PushSquareIso j j' π πY hsq).hom.app G) := by
  rw [← Functor.mapIso_inv, Iso.inv_comp_eq]
  ext1
  refine HomologicalComplex.to_single_hom_ext (V := EtaleAb Y) (c := ComplexShape.up ℤ) (j := 0) ?_
  simp only [etaleShTYTail, etaleR1PushSquareComplexIso,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.mapCochainComplexPlus_app_hom,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexPlus_map_hom,
    Functor.mapHomologicalComplex_map_f, etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
    etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f, Iso.symm_hom,
    etaleShTDegreeZeroIso_hom_f, etaleShTDegreeZeroMap_f, Category.id_comp,
    Category.assoc, Functor.mapIso_hom]
  erw [Category.id_comp]

/-- **The Shapiro isomorphism on `Y` through the Shapiro isomorphism of `πY`.** -/
theorem katoR1GS_shapiroY (G : EtaleAb U') :
    (etaleR1ShapiroY j j' π πY hsq hπY G).hom =
      (etaleR1Shapiro πY hπY ((etaleDirectImage j' AddCommGrpCat.{u}).obj G)).hom ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap Y ((etaleR1PushSquareIso j j' π πY hsq).hom.app G))) := by
  rw [etaleShT_shapiroY_hom, etaleShT_shapiro_hom,
    reassoc_of% (etaleShTComplex_naturality πY hπY (etaleDirectImageDegreeZeroIso j' G).inv),
    Category.assoc]
  congr 1
  simp only [← Functor.map_comp, katoR1GS_tail]

end ShapiroY

section Assembly

universe v w

variable {C : Type w} [Category.{v} C]

/-- Re-association for the local coefficient step. -/
theorem katoR1GS_cat_coeff {A₀ A₁ A₂ A₃ B W : C} (t : A₀ ⟶ A₁) (c : A₁ ⟶ A₂) (f : A₂ ⟶ W)
    (c₁ : A₁ ⟶ A₃) (p : A₃ ⟶ W) (e : A₀ ⟶ B) (t' : B ⟶ A₃) (hX : c ≫ f = c₁ ≫ p)
    (hN : e ≫ t' = t ≫ c₁) : t ≫ c ≫ f = e ≫ t' ≫ p := by
  rw [hX, ← Category.assoc, ← hN, Category.assoc]

/-- Re-association for the local side. -/
theorem katoR1GS_cat_local {P₀ P₁ P₂ Q₁ Q₂ Q₃ W D E : C} (b : P₀ ⟶ P₁) (s : P₁ ≅ P₂)
    (L : P₂ ⟶ Q₃) (R : P₁ ⟶ Q₁) (t : Q₁ ⟶ Q₂) (c : Q₂ ⟶ Q₃) (f : Q₃ ⟶ W) (e : Q₁ ⟶ D)
    (t' : D ⟶ E) (p : E ⟶ W) (G : P₀ ⟶ D) (hL : L = (s.inv ≫ R ≫ t) ≫ c)
    (hc : t ≫ c ≫ f = e ≫ t' ≫ p) (hg : b ≫ R ≫ e = G) : b ≫ s.hom ≫ L ≫ f = G ≫ t' ≫ p := by
  subst hL hg
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hc]

/-- Re-association for the Shapiro compatibility. -/
theorem katoR1GS_cat_compat {P₀ P₁ P₂ P₃ P₄ Q W D E : C} (y : P₀ ⟶ P₁) (k : P₁ ⟶ P₂)
    (gi : P₂ ⟶ P₃) (b : P₀ ⟶ Q) (s : Q ⟶ P₃) (L : P₃ ⟶ P₄) (f : P₄ ⟶ W) (G : P₀ ⟶ D)
    (t' : D ⟶ E) (p : E ⟶ W) (hg : y ≫ k ≫ gi = b ≫ s) (hl : b ≫ s ≫ L ≫ f = G ≫ t' ≫ p) :
    G ≫ t' ≫ p = y ≫ k ≫ gi ≫ L ≫ f := by
  have h := congrArg (· ≫ L ≫ f) hg
  simp only [Category.assoc] at h
  rw [← hl, h]

/-- Re-association for the translation step. -/
theorem katoR1GS_cat_derived {P₀ P₁ P₂ P₃ U V : C} (lhs : P₀ ⟶ V) (y : P₀ ⟶ P₁)
    (k₁ : P₁ ⟶ P₂) (k₂ : P₂ ⟶ P₂) (k : P₁ ⟶ P₂) (lt : P₂ ⟶ V) (gi : P₂ ⟶ P₃) (lr : P₃ ⟶ U)
    (cf : U ⟶ V) (tc tt tτ : V ⟶ V) (hS : lhs = y ≫ k₁ ≫ gi ≫ lr ≫ cf) (hk : k = k₁ ≫ k₂)
    (hT : k₂ ≫ lt = lt ≫ tc) (hC : tc ≫ tt = tτ) (hR : gi ≫ lr ≫ cf = lt ≫ tτ) :
    lhs = y ≫ k ≫ lt ≫ tt := by
  rw [hS, hR, hk, Category.assoc, reassoc_of% hT, hC]

end Assembly

section Restriction

variable {T X : Scheme.{0}}

/-- **Restriction of derived sections, then a sheaf map**, for an arbitrary `g : T ⟶ X`: the
restriction is natural in the coefficient sheaf. -/
theorem katoR1GS_geo_gen (g : T ⟶ X) {A B : EtaleAb X} (a : A ⟶ B) {C' D : EtaleAb T}
    (y : (etaleInverseImage g).obj B ⟶ C') (z : C' ⟶ D)
    (R : (etaleGamma X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero X B)) ⟶
      (etaleGamma T).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero T C')))
    (hR : R = (etaleDerivedPullbackSections g).app _ ≫
      (etaleGamma T).rightDerivedFunctorPlus.map ((etaleFBCInverseImageDegreeZero g B).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T y)))
    (Geo : (etaleGamma X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero X A)) ⟶
      (etaleGamma T).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero T D)))
    (hGeo : Geo = (etaleDerivedPullbackSections g).app _ ≫
      (etaleGamma T).rightDerivedFunctorPlus.map ((etaleFBCInverseImageDegreeZero g A).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
          ((etaleInverseImage g).map a ≫ y ≫ z)))) :
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap X a)) ≫ R ≫
      (etaleGamma T).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap T z)) = Geo := by
  subst hR hGeo
  have h1 := etaleDerivedPullbackSections_naturality g
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a))
  have h2 := etaleFBCInverseImageDegreeZero_naturality g a
  simp only [Functor.map_comp, Category.assoc, etaleSheafInDegreeZeroMap_comp]
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc]

end Restriction

section Concrete

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- The identification `π_* j_{n*} ≅ j_* π_{U*}` of a Shapiro square, generic in the
isomorphism. -/
theorem katoR1GS_pushSquare_gen {U' U Y' Y : Scheme.{0}} (j : U ⟶ Y) (j' : U' ⟶ Y') (π : U' ⟶ U)
    (πY : Y' ⟶ Y) (hsq : j' ≫ πY = π ≫ j)
    (CI : etaleDirectImage j' AddCommGrpCat.{0} ⋙ etaleDirectImage πY AddCommGrpCat.{0} ≅
      etaleDirectImage π AddCommGrpCat.{0} ⋙ etaleDirectImage j AddCommGrpCat.{0})
    (hCI : CI = etaleDirectImageComp j' πY AddCommGrpCat.{0} ≪≫ katoGTDirectImageCongr hsq ≪≫
      (etaleDirectImageComp π j AddCommGrpCat.{0}).symm)
    (G : EtaleAb U') :
    (etaleR1PushSquareIso j j' π πY hsq).hom.app G = CI.hom.app G := by
  subst hCI
  ext1
  ext1
  funext ⟨W⟩
  rw [etaleR1PushSquareIso_hom_app_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom]
  rw [katoGBC_directImageComp_hom_app, katoGBC_directImageCongr_app,
    katoGBC_directImageComp_inv_app]
  simp only [eqToIso.inv, eqToHom_app, katoGBCCongr]
  rfl

/-- The identification `π_* j_{n*} ≅ j_* π_{U*}` of the Shapiro square on `Y` is
`katoLCGCompIso`. -/
theorem katoR1GS_pushSquare (G : EtaleAb (katoTowUn n M)) :
    (etaleR1PushSquareIso (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M)
      (katoTowPi n) (katoCyc_hsq n M)).hom.app G = (katoLCGCompIso n M).hom.app G :=
  katoR1GS_pushSquare_gen (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M)
    (katoTowPi n) (katoCyc_hsq n M) (katoLCGCompIso n M) rfl G

/-- Components of a `katoLCGlobalIso`-shaped isomorphism, generic in the isomorphisms. -/
theorem katoR1GS_global_hom_gen
    (BC : etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ≅
      etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0})
    (CI : etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
    (JI : etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}) ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
    (hJ : JI = (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight BC _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ CI ≪≫ (Functor.associator _ _ _).symm)
    (T : galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega)
    (GI : galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
          etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
            etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
    (hG : GI = Functor.isoWhiskerLeft _ JI ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫ T) _ ≪≫ Functor.associator _ _ _)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    GI.hom.app N =
      (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
          (BC.hom.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        CI.hom.app ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map (T.hom.app N) := by
  subst hG hJ
  dsimp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj, Functor.comp_map]
  change _ ≫ _ ≫ (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map (𝟙 _ ≫ T.hom.app N) ≫
    𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

/-- **`katoLCGlobalIso` on components**: base change, `π_* j_{n*} ≅ j_* π_{U*}`, then
`katoGBInducedIsoTower`. -/
theorem katoR1GS_global_hom (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoLCGlobalIso n M).hom.app N =
      (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
          ((katoLCGBaseChange n M).hom.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (katoLCGCompIso n M).hom.app ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoGBInducedIsoTower n M).hom.app N) :=
  katoR1GS_global_hom_gen M n (katoLCGBaseChange n M) (katoLCGCompIso n M) (katoLCGInducedJIso n M)
    rfl (katoGBInducedIsoTower n M) (katoLCGlobalIso n M) rfl N

/-- `katoGBInducedIsoTower` followed by the inverse of `katoLCGlobalIso`. -/
theorem katoR1GS_global_inv (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoLCGCompIso n M).hom.app ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoGBInducedIsoTower n M).hom.app N) ≫ (katoLCGlobalIso n M).inv.app N =
      (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
          ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) := by
  rw [← cancel_mono ((katoLCGlobalIso n M).hom.app N)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [katoR1GS_global_hom]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [Category.comp_id]


/-- **Global side**: Shapiro on `Y`, `katoGBInducedIsoTower` and the inverse of
`katoLCGlobalIso` are the base change `j_{n*} π_U^{-1} ⟶ π^{-1} j_*` followed by Shapiro for `π`. -/
theorem katoR1GS_global_side (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoGBInducedIsoTower n M).hom.app N)))) ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) =
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap (katoTowYn n)
          ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫
      (etaleR1Shapiro (katoTowPi n) (katoTowPi_exact n)
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).hom := by
  have h1 := katoR1GS_shapiroY (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M)
    (katoTowPi n) (katoCyc_hsq n M) (katoTowPi_exact n)
    ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))
  have h2 := etaleShT_shapiro_naturality (katoTowPi n) (katoTowPi_exact n)
    ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))
  have h3 := congrArg (fun a => (etaleGamma katoTowY).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY a)))
    ((congrArg (· ≫ _) (katoR1GS_pushSquare M n
      ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).trans (katoR1GS_global_inv M n N))
  simp only [etaleSheafInDegreeZeroMap_comp, Functor.map_comp] at h3
  rw [katoKOShY, h1, Category.assoc, h3]
  exact h2.symm

/-- `katoGPSheafIso` on components. -/
theorem katoR1GS_sheafIso_app (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGPSheafIso M).hom.app N =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.app ((etaleInverseImage katoGPg).obj
        ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoGPIso M).hom.app N) := by
  simp only [katoGPSheafIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.rightUnitor_inv_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.id_comp, Functor.map_comp]
  congr 1

/-- **The local coefficient isomorphism and `katoGPIso ⊗ ℤ[G_n]`**, at sheaf level. -/
theorem katoR1GS_localCoeff_sheaf (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
          ((katoGPSheafIso M).hom.app N)) ≫
      (katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj N) := by
  have hP := (katoLCPadicInducedIso n).hom.naturality ((katoGPIso M).hom.app N)
  dsimp only [Functor.comp_map] at hP
  rw [katoR1GS_sheafIso_app, Functor.map_comp, Functor.map_comp, Category.assoc, hP]
  simp only [katoLCLocalCoeffIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Functor.comp_map, Category.assoc]
  rfl

/-- A sheaf map into `E^{-1} X` followed by a coefficient map, refactored. -/
theorem katoR1GS_sheaf_coeff {A B : EtaleAb (Spec (CommRingCat.of ℚ_[2]))}
    {X Y : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : A ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj X) (f : X ⟶ Y) (b : A ⟶ B)
    (c : B ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj Y)
    (h : a ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map f = b ≫ c) :
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a)) ≫ katoLCCoeffFun.map f =
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ b)) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ c)) := by
  show _ ≫ (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map f))) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp, h,
    etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp]

/-- **Local coefficients**: Shapiro for `ε`, the local coefficient isomorphism and
`katoGPIso ⊗ ℤ[G_n]` are `ε^{-1}` of `katoGPSheafIso`, Shapiro and `katoLCPadicInducedIso`. -/
theorem katoR1GS_local_coeff (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))).hom ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
            ((katoGPSheafIso M).hom.app N)))) ≫
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N)))).hom ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj N)))) :=
  katoR1GS_cat_coeff _ _ _ _ _ _ _
    (katoR1GS_sheaf_coeff _ _ _ _ (katoR1GS_localCoeff_sheaf M n N))
    (etaleShT_shapiro_naturality (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
        ((katoGPSheafIso M).hom.app N)))

/-- **Kato's restriction through the local restriction with Galois coefficients.** -/
theorem katoR1GS_geo_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap (katoTowYn n)
          ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫
      etaleLGRes (katoLCPadic_isPullback n) ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
            ((katoGPSheafIso M).hom.app N)))) =
    katoR1GeoDer M n N :=
  katoR1GS_geo_gen (X := katoTowYn n) (katoR1gn n)
    ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))
    ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
      (katoLCPadic_isPullback n)).app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))
    ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((katoGPSheafIso M).hom.app N))
    (etaleLGRes (katoLCPadic_isPullback n) ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) rfl (katoR1GeoDer M n N) rfl

/-- **Local side**: base change, Shapiro for `π`, the local restriction `katoLCLocalRes` and
`katoGPIso ⊗ ℤ[G_n]` are Kato's restriction followed by Shapiro for `ε` and
`katoLCPadicInducedIso`. -/
theorem katoR1GS_local_side (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap (katoTowYn n)
          ((katoLCGBaseChange n M).inv.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))) ≫
      (etaleR1Shapiro (katoTowPi n) (katoTowPi_exact n)
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))).hom ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoR1GeoDer M n N ≫
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N)))).hom ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj N)))) :=
  katoR1GS_cat_local _
    (etaleR1Shapiro (katoTowPi n) (katoTowPi_exact n)
      ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))
    (katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) (etaleLGRes (katoLCPadic_isPullback n) ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)))
    (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))))).hom
    ((etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
        (katoLCLocalCoeffIso n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom)))
    _ _ _ _ (katoR1GeoDer M n N) rfl (katoR1GS_local_coeff M n N) (katoR1GS_geo_eq M n N)

/-- **Shapiro compatibility.** On the level `(n, N)`, Kato's restriction `katoR1GeoDer` along
`g'_n : Spec L'_n ⟶ Y_n`, followed by Shapiro for `ε_n` and `katoLCPadicInducedIso` (the
derived form of `katoKLPsiIso`), is Shapiro on `Y` and `katoGBInducedIsoTower`, followed by the
inverse of `katoLCGlobalIso`, the local restriction `katoLCLocalRes` and `katoGPIso ⊗ ℤ[G_n]`. -/
theorem katoR1GS_shapiro_compat (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoR1GeoDer M n N ≫
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N)))).hom ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj N)))) =
    (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoGBInducedIsoTower n M).hom.app N)))) ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) :=
  katoR1GS_cat_compat _ _ _ _ _ _ _ _ _ _ (katoR1GS_global_side M n N)
    (katoR1GS_local_side M n N)

/-- `katoKOInd` is `katoGBInducedIsoTower` followed by the translation by `katoKOC n`, after
`RΓ(Y, j_* -)`. -/
theorem katoR1GS_indMap (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoKOInd M n).hom.app N)))) =
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
            ((katoGBInducedIsoTower n M).hom.app N)))) ≫
        (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
              ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoKOC n)).app N))))) := by
  rw [katoKOInd_hom_app, Functor.map_comp, etaleSheafInDegreeZeroMap_comp, Functor.map_comp,
    Functor.map_comp]

/-- Translations compose. -/
theorem katoR1GS_translate (τ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (katoKOC n)).app
          (katoLCResDecomp.obj N)) ≫
      katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) ((katoKOC n)⁻¹ * τ)).app
          (katoLCResDecomp.obj N)) =
      katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
          (katoLCResDecomp.obj N)) := by
  rw [← Functor.map_comp, ← NatTrans.comp_app, ← galCoindTensorTranslate_mul,
    mul_inv_cancel_left]

/-- **The derived level identity** from R1 at a translation `τ`: Kato's restriction under the
derived level isomorphisms is `katoGPLocResT` followed by the translation by `(katoKOC n)⁻¹ * τ`. -/
theorem katoR1GS_derived (τ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hR1 : (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
        (katoLCResDecomp.obj N))) :
    katoR1GeoDer M n N ≫
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N)))).hom ≫
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj N)))) =
    (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoKOInd M n).hom.app N)))) ≫
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) ((katoKOC n)⁻¹ * τ)).app
          (katoLCResDecomp.obj N)) :=
  katoR1GS_cat_derived _ _ _ _ _ _ _ _ _ _ _ _ (katoR1GS_shapiro_compat M n N)
    (katoR1GS_indMap M n N) (katoGPLocResT_translate M n (katoKOC n) N)
    (katoR1GS_translate n τ N) hR1

end Concrete

section Hyp

variable (M : ℕ) [NeZero M]

/-- The left side of `katoR1GeoHyp` as `H^q` of a derived map. -/
theorem katoR1GS_level_left (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (n m : ℕ) :
    katoR1GeoLevelHom M q A n m ≫ (katoKLPsiIso q n (katoR1B A m)).hom =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
        (DerivedCategory.Plus.ι.map (katoR1GeoDer M n (A m) ≫
          (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
            ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
              ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj (A m))))).hom ≫
          (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
              ((katoLCPadicInducedIso n).hom.app (katoLCResDecomp.obj (A m))))))) := by
  simp only [Functor.map_comp]
  rfl

/-- `H^q(Spec ℚ₂, (-)~)` on morphisms, through `katoLCCoeffFun`. -/
theorem katoR1GS_klhq_map (q : ℕ) {X Y : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (t : X ⟶ Y) :
    (katoKLHq q).map t = (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
      (DerivedCategory.Plus.ι.map (katoLCCoeffFun.map t)) :=
  rfl

/-- `katoKOPsiIso` as `H^q` of derived maps. -/
theorem katoR1GS_psi_hom (q n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOPsiIso M q n N).hom =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
          (DerivedCategory.Plus.ι.map
            (katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
              ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))).hom) ≫
        (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
          (DerivedCategory.Plus.ι.map ((etaleGamma katoTowY).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap katoTowY
              ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
                ((katoKOInd M n).hom.app N)))))) := by
  rw [← katoKOHqY_map]
  rfl

/-- The right side of `katoR1GeoHyp` as `H^q` of a derived map. -/
theorem katoR1GS_level_right (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (n m : ℕ) (σ : katoTowG n) :
    (katoKOPsiIso M q n (A m)).hom ≫ katoR1LocT M q n (A m) ≫
        (katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) σ).app
          (katoR1B A m)) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
        (DerivedCategory.Plus.ι.map
          ((katoKOShY M n ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
              ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj (A m)))).hom ≫
            (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
              (etaleSheafInDegreeZeroMap katoTowY
                ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
                  ((katoKOInd M n).hom.app (A m))))) ≫
            katoGPLocResT M n (A m) ≫ katoLCCoeffFun.map
              ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) σ).app
                (katoLCResDecomp.obj (A m))))) := by
  rw [katoR1GS_klhq_map, katoR1LocT, katoR1GS_psi_hom]
  simp only [Functor.map_comp]
  exact Category.assoc _ _ _

/-- **`katoR1GeoHyp` from R1.** If R1 holds on every level `n` with a translation `τ n` that does
not depend on the coefficients `N`, then Kato's restriction satisfies `katoR1GeoHyp` with the
translation `(katoKOC n)⁻¹ * τ n`. -/
theorem katoR1GeoHyp_of_R1 (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (τ : ∀ n, katoTowG n)
    (hR1 : ∀ (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)),
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (τ n)).app
        (katoLCResDecomp.obj N))) :
    katoR1GeoHyp M q A (fun n => (katoKOC n)⁻¹ * τ n) := by
  intro n m
  exact (katoR1GS_level_left M q A n m).trans
    ((congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
      (DerivedCategory.Plus.ι.map φ)) (katoR1GS_derived M n (τ n) (A m) (hR1 n (A m)))).trans
      (katoR1GS_level_right M q A n m _).symm)

end Hyp

end ZInQ.Manuscript.RC.KatoSupport
