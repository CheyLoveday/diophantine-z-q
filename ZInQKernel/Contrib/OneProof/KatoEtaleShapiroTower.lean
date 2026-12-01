import ZInQKernel.Contrib.OneProof.KatoEtaleTraceProps
import ZInQKernel.Contrib.OneProof.KatoEtaleC2Corestriction

/-! # Shapiro coherence and transitivity of corestriction

For `f : X ⟶ Y` with exact direct image, `etaleShTComplex f hf K` is the Shapiro map
`RΓ(X, K) ≅ RΓ(Y, Rf_* K) ≅ RΓ(Y, f_* K)` on bounded-below complexes; the Shapiro isomorphism
`etaleR1Shapiro` is its value on `G[0]` followed by the degree-zero comparison
(`etaleShT_shapiro_hom`). All results are reduced to underived identities on injective
resolutions, using the unit factorizations of the Leray isomorphisms.

Main results (`ρ : U'' ⟶ U'`, `π : U' ⟶ U` with exact direct images).
* (S1) `etaleShT_shapiro_naturality`: the Shapiro isomorphism is natural in the coefficient sheaf;
  (S1Y) `etaleShT_shapiroY_naturality`: the same for the Shapiro isomorphism on `Y`.
* (S2) `etaleShT_shapiro_comp`: Shapiro for `ρ ≫ π` is Shapiro for `ρ`, then for `π`, then
  `π_* ρ_* ≅ (ρ ≫ π)_*` (on complexes: `etaleShTComplex_comp`); exactness of the composite is
  `etaleShT_preservesEpi_comp`. (S2Y) `etaleShT_shapiroY_comp`: the same on `Y` for two stacked
  squares.
* (S3) `etaleShT_cor_comp`: `cor_{ρ ≫ π}(τ) = cor_ρ(τρ) ≫ cor_π(τπ)` for
  `τ = (π_* ρ_* ≅ (ρ ≫ π)_*)⁻¹ ≫ π_* τρ ≫ τπ`; `etaleShT_cor_trace_comp` specialises to the
  canonical traces (with `ρ^{-1} π^{-1} F ≅ (ρ ≫ π)^{-1} F`). (S3Y) `etaleShT_corY_comp`,
  `etaleShT_corY_trace_comp`: the same on `Y`.
* (S4) `etaleShT_inverseSystem`: the corestriction along `ρ` at `π^{-1} F`, transported by the
  Shapiro isomorphisms of `ρ ≫ π` and `π`, is `RΓ(U, -)` of
  `(ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ π_* ρ_* ρ^{-1} π^{-1} F ⟶ π_* π^{-1} F`.
  (S4Y) `etaleShT_inverseSystemY`: the same on `Y`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Complexes

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hf : (etaleDirectImage f AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- The Shapiro map on complexes: `RΓ(X, K) ≅ RΓ(Y, Rf_* K) ≅ RΓ(Y, f_* K)`. -/
def etaleShTComplex (K : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K)) :=
  have := etaleR1DirectImage_unit_isIso f hf K
  (etaleLeray f).inv.app (DerivedCategory.Plus.Q.obj K) ≫
    (etaleGamma Y).rightDerivedFunctorPlus.map
      (inv ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K))

/-- The underived form of the Shapiro map on complexes. -/
def etaleShTUnderived (K : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).mapCochainComplexPlus.obj K ⟶
      (etaleGamma Y).mapCochainComplexPlus.obj
        ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) :=
  (NatTrans.mapCochainComplexPlus (etaleDirectImageGammaIso f).inv).app K ≫
    (etaleRestrictionMapCochainComplexPlusCompIso _ _).inv.app K

theorem etaleShTComplex_fac (K : CochainComplex.Plus (EtaleAb X)) :
    (etaleGamma X).rightDerivedFunctorPlusUnit.app K ≫ etaleShTComplex f hf K =
      DerivedCategory.Plus.Q.map (etaleShTUnderived f K) ≫
        (etaleGamma Y).rightDerivedFunctorPlusUnit.app
          ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) := by
  have := etaleR1DirectImage_unit_isIso f hf K
  have h2 := etaleLeray_inv_fac' f K
  rw [etaleR1DerivedCompositionUnit_app] at h2
  dsimp only [etaleShTComplex, etaleShTUnderived]
  rw [reassoc_of% h2, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]

theorem etaleShTComplex_naturality {K K' : CochainComplex.Plus (EtaleAb X)} (a : K ⟶ K') :
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
      etaleShTComplex f hf K' =
    etaleShTComplex f hf K ≫ (etaleGamma Y).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map
        ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
  have := etaleR1DirectImage_unit_isIso f hf K
  have := etaleR1DirectImage_unit_isIso f hf K'
  have h3 := (etaleLeray f).inv.naturality (DerivedCategory.Plus.Q.map a)
  have h4 := (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj] at h3 h4
  have h4' : (etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map a) ≫
        inv ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K') =
      inv ((etaleDirectImage f AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app K) ≫
        DerivedCategory.Plus.Q.map
          ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map a) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h4, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  dsimp only [etaleShTComplex]
  rw [reassoc_of% h3, ← (etaleGamma Y).rightDerivedFunctorPlus.map_comp, h4',
    (etaleGamma Y).rightDerivedFunctorPlus.map_comp, Category.assoc]

/-- The Shapiro isomorphism is the Shapiro map on `G[0]` followed by the degree-zero
comparison. -/
theorem etaleShT_shapiro_hom (G : EtaleAb X) :
    (etaleR1Shapiro f hf G).hom = etaleShTComplex f hf (etaleSheafInDegreeZero X G) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso f G).hom) := by
  dsimp only [etaleR1Shapiro, etaleShTComplex]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
    Functor.map_comp, Category.assoc]

/-- **(S1) Naturality of the Shapiro isomorphism in the coefficient sheaf.** -/
theorem etaleShT_shapiro_naturality {G G' : EtaleAb X} (a : G ⟶ G') :
    (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a)) ≫
      (etaleR1Shapiro f hf G').hom =
    (etaleR1Shapiro f hf G).hom ≫ (etaleGamma Y).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage f AddCommGrpCat.{u}).map a))) := by
  rw [etaleShT_shapiro_hom, etaleShT_shapiro_hom,
    reassoc_of% (etaleShTComplex_naturality f hf (etaleSheafInDegreeZeroMap X a)),
    Category.assoc]
  simp only [← Functor.map_comp, etaleDirectImageDegreeZeroIso_hom_naturality]

end Complexes

section Transitivity

variable {X' X Y : Scheme.{u}} (ρ : X' ⟶ X) (π : X ⟶ Y)
  (hρ : (etaleDirectImage ρ AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hρπ : (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- Exactness of a composite direct image. -/
theorem etaleShT_preservesEpi_comp
    (hρ : (etaleDirectImage ρ AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms) :
    (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).PreservesEpimorphisms := by
  have := hρ
  have := hπ
  exact Functor.PreservesEpimorphisms.of_iso (etaleDirectImageComp ρ π AddCommGrpCat.{u})

/-- `π_* ρ_* ⟶ (ρ ≫ π)_*` on bounded-below complexes. -/
def etaleShTPushComp :
    (etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus ⋙
        (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus ⟶
      (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus :=
  (etaleRestrictionMapCochainComplexPlusCompIso _ _).hom ≫
    NatTrans.mapCochainComplexPlus (etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom

theorem etaleShT_map_eq_of_terminal {C : Type*} [Category C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {A X₁ X₂ X₃ : Cᵒᵖ} (hA : IsTerminal (Opposite.unop A)) (p : A ⟶ X₁)
    (a : A ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₁) :
    P.map p = P.map a ≫ P.map b ≫ P.map c := by
  simp only [← P.map_comp]
  exact congrArg P.map (Quiver.Hom.unop_inj (hA.hom_ext _ _))

theorem etaleShTGamma_comp (F : EtaleAb X') :
    (etaleDirectImageGammaIso (ρ ≫ π)).inv.app F =
      (etaleDirectImageGammaIso ρ).inv.app F ≫
        (etaleDirectImageGammaIso π).inv.app ((etaleDirectImage ρ AddCommGrpCat.{u}).obj F) ≫
        (etaleGamma Y).map ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app F) := by
  dsimp only [etaleDirectImageGammaIso, etaleGamma]
  erw [NatIso.ofComponents_inv_app (naturality := _), NatIso.ofComponents_inv_app (naturality := _),
    NatIso.ofComponents_inv_app (naturality := _)]
  simp only [Iso.symm_inv, Functor.mapIso_inv, Iso.op_hom]
  erw [show ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u}).obj
      (Opposite.op (⊤_ Y.Etale))).map ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app F) =
      F.obj.map ((etaleBaseChangeComp ρ π).hom.app (⊤_ Y.Etale)).op from rfl]
  simp only [etaleR1DirectImage_obj_map]
  exact etaleShT_map_eq_of_terminal F.obj (A := Opposite.op (⊤_ X'.Etale)) terminalIsTerminal
    _ _ _ _

theorem etaleShTUnderived_comp (K : CochainComplex.Plus (EtaleAb X')) :
    etaleShTUnderived (ρ ≫ π) K =
      etaleShTUnderived ρ K ≫ etaleShTUnderived π
        ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
        (etaleGamma Y).mapCochainComplexPlus.map ((etaleShTPushComp ρ π).app K) := by
  ext1
  ext n : 1
  simp only [etaleShTUnderived, etaleShTPushComp,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f,
    NatTrans.comp_app, NatTrans.mapCochainComplexPlus_app_hom,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexPlus_map_hom,
    Functor.mapHomologicalComplex_map_f, etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
    etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f,
    Category.comp_id, Functor.map_comp]
  exact etaleShTGamma_comp ρ π (K.obj.X n)

theorem etaleShTComplex_comp_fac (K : CochainComplex.Plus (EtaleAb X')) :
    (etaleGamma X').rightDerivedFunctorPlusUnit.app K ≫ etaleShTComplex ρ hρ K ≫
      etaleShTComplex π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleShTPushComp ρ π).app K)) =
    DerivedCategory.Plus.Q.map (etaleShTUnderived (ρ ≫ π) K) ≫
      (etaleGamma Y).rightDerivedFunctorPlusUnit.app
        ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) := by
  have hn := (etaleGamma Y).rightDerivedFunctorPlusUnit.naturality ((etaleShTPushComp ρ π).app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [reassoc_of% (etaleShTComplex_fac ρ hρ K), reassoc_of% (etaleShTComplex_fac π hπ _),
    ← hn, etaleShTUnderived_comp]
  simp only [Functor.map_comp, Category.assoc]

theorem etaleShTComplex_comp_naturality {K K' : CochainComplex.Plus (EtaleAb X')} (a : K ⟶ K') :
    (etaleGamma X').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) ≫
      etaleShTComplex ρ hρ K' ≫
      etaleShTComplex π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K') ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleShTPushComp ρ π).app K')) =
    (etaleShTComplex ρ hρ K ≫
      etaleShTComplex π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleShTPushComp ρ π).app K))) ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
  have hc := (etaleShTPushComp ρ π).naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj] at hc
  rw [reassoc_of% (etaleShTComplex_naturality ρ hρ a),
    reassoc_of% (etaleShTComplex_naturality π hπ
      ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.map a))]
  simp only [Category.assoc, ← Functor.map_comp, hc]

/-- **Transitivity of the Shapiro map on complexes.** -/
theorem etaleShTComplex_comp (K : CochainComplex.Plus (EtaleAb X')) :
    etaleShTComplex (ρ ≫ π) hρπ K =
      etaleShTComplex ρ hρ K ≫
        etaleShTComplex π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((etaleShTPushComp ρ π).app K)) := by
  obtain ⟨n, hn⟩ := K.2
  obtain ⟨I, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L := (InjectiveObject.ι (EtaleAb X')).mapCochainComplexPlus.obj I
  have hI : IsIso ((etaleGamma X').rightDerivedFunctorPlusUnit.app L) := by
    change IsIso ((etaleGamma X').rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι (EtaleAb X')).mapCochainComplexPlus.obj I))
    infer_instance
  have hL : etaleShTComplex (ρ ≫ π) hρπ L =
      etaleShTComplex ρ hρ L ≫
        etaleShTComplex π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj L) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((etaleShTPushComp ρ π).app L)) := by
    rw [← cancel_epi ((etaleGamma X').rightDerivedFunctorPlusUnit.app L),
      etaleShTComplex_fac, etaleShTComplex_comp_fac]
  have hT : IsIso ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus.map a))) := by
    have := etaleR1DirectImage_preservesFiniteColimits (ρ ≫ π) hρπ
    have : QuasiIso a.hom := ha
    have : IsIso (DerivedCategory.Plus.Q.map
        ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus.map a)) := by
      apply Localization.inverts _ (CochainComplex.Plus.quasiIso (EtaleAb Y))
      rw [CochainComplex.Plus.quasiIso_iff]
      change QuasiIso (((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapHomologicalComplex _).map
        a.hom)
      infer_instance
    infer_instance
  rw [← cancel_mono ((etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      ((etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).mapCochainComplexPlus.map a))),
    ← etaleShTComplex_naturality, ← etaleShTComplex_comp_naturality, hL]

theorem etaleShTDegreeZeroIso_hom_f {X₁ X₂ : Scheme.{u}} (g : X₁ ⟶ X₂) (G : EtaleAb X₁) :
    (etaleDirectImageDegreeZeroIso g G).hom.hom.f 0 =
      (etaleDirectImage g AddCommGrpCat.{u}).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          ((etaleDirectImage g AddCommGrpCat.{u}).obj G)).inv :=
  HomologicalComplex.singleMapHomologicalComplex_hom_app_self _ _ _ _

theorem etaleShTDegreeZeroMap_f {X₁ : Scheme.{u}} {G G' : EtaleAb X₁} (a : G ⟶ G') :
    (etaleSheafInDegreeZeroMap X₁ a).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫ a ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G').inv :=
  HomologicalComplex.single_map_f_self _ _ _

/-- The degree-zero comparisons are compatible with `π_* ρ_* ≅ (ρ ≫ π)_*`. -/
theorem etaleShTDegreeZero_comp (G : EtaleAb X') :
    (etaleShTPushComp ρ π).app (etaleSheafInDegreeZero X' G) ≫
        (etaleDirectImageDegreeZeroIso (ρ ≫ π) G).hom =
      (etaleDirectImage π AddCommGrpCat.{u}).mapCochainComplexPlus.map
          (etaleDirectImageDegreeZeroIso ρ G).hom ≫
        (etaleDirectImageDegreeZeroIso π ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G)).hom ≫
        etaleSheafInDegreeZeroMap Y ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G) := by
  ext1
  refine HomologicalComplex.to_single_hom_ext (V := EtaleAb Y) (c := ComplexShape.up ℤ) (j := 0) ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, etaleShTPushComp,
    NatTrans.comp_app, NatTrans.mapCochainComplexPlus_app_hom, NatTrans.mapHomologicalComplex_app_f,
    etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f, Functor.mapCochainComplexPlus_map_hom,
    Functor.mapHomologicalComplex_map_f, etaleShTDegreeZeroIso_hom_f, etaleShTDegreeZeroMap_f,
    Category.id_comp, Category.assoc]
  have hn := (etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.naturality
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
  erw [← reassoc_of% hn]

/-- **(S2) Transitivity of the Shapiro isomorphism.** -/
theorem etaleShT_shapiro_comp (G : EtaleAb X') :
    (etaleR1Shapiro (ρ ≫ π) hρπ G).hom =
      (etaleR1Shapiro ρ hρ G).hom ≫
        (etaleR1Shapiro π hπ ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G)).hom ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap Y ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G))) := by
  rw [etaleShT_shapiro_hom, etaleShT_shapiro_hom, etaleShT_shapiro_hom, etaleShTComplex_comp ρ π hρ hπ]
  simp only [Category.assoc]
  rw [reassoc_of% (etaleShTComplex_naturality π hπ (etaleDirectImageDegreeZeroIso ρ G).hom)]
  simp only [← Functor.map_comp, etaleShTDegreeZero_comp]

end Transitivity

section Corestriction

variable {U'' U' U : Scheme.{u}} (ρ : U'' ⟶ U') (π : U' ⟶ U)
  (hρ : (etaleDirectImage ρ AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hπ : (etaleDirectImage π AddCommGrpCat.{u}).PreservesEpimorphisms)
  (hρπ : (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- **(S3) Cohomological transitivity of corestriction**, for arbitrary maps
`τρ : ρ_* G ⟶ G'` and `τπ : π_* G' ⟶ F`. -/
theorem etaleShT_cor_comp {G : EtaleAb U''} {G' : EtaleAb U'} {F : EtaleAb U}
    (τρ : (etaleDirectImage ρ AddCommGrpCat.{u}).obj G ⟶ G')
    (τπ : (etaleDirectImage π AddCommGrpCat.{u}).obj G' ⟶ F) :
    etaleC2CorU (ρ ≫ π) hρπ ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).inv.app G ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map τρ ≫ τπ) =
      etaleC2CorU ρ hρ τρ ≫ etaleC2CorU π hπ τπ := by
  dsimp only [etaleC2CorU]
  rw [etaleShT_shapiro_comp ρ π hρ hπ hρπ]
  simp only [Category.assoc]
  rw [reassoc_of% (etaleShT_shapiro_naturality π hπ τρ)]
  simp only [← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp, Iso.hom_inv_id_app_assoc]

variable [Etale ρ] [Etale π] [IsSeparated ρ] [IsSeparated π]

/-- The traces satisfy the hypothesis of `etaleShT_cor_comp` up to `(ρ ≫ π)^{-1} ≅ ρ^{-1} π^{-1}`. -/
theorem etaleShT_trace_comp (F : EtaleAb U) (tρ : IsIso (etaleR1ShriekToStar ρ))
    (tπ : IsIso (etaleR1ShriekToStar π)) (tρπ : IsIso (etaleR1ShriekToStar (ρ ≫ π))) :
    (etaleDirectImage (ρ ≫ π) AddCommGrpCat.{u}).map (etaleTrRestrictionCompIso ρ π F).hom ≫
        (etaleR1Trace (ρ ≫ π) tρπ).app F =
      (etaleDirectImageComp ρ π AddCommGrpCat.{u}).inv.app
          ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
            ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
        (etaleR1Trace π tπ).app F := by
  rw [etaleTrTrace_comp ρ π F tρ tπ tρπ]
  simp only [etaleTrCompDirectImageIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **(S3, traces) `cor_{ρ ≫ π} = cor_π ∘ cor_ρ`** for the canonical traces, after the
identification `ρ^{-1} π^{-1} F ≅ (ρ ≫ π)^{-1} F`. -/
theorem etaleShT_cor_trace_comp (F : EtaleAb U) (tρ : IsIso (etaleR1ShriekToStar ρ))
    (tπ : IsIso (etaleR1ShriekToStar π)) (tρπ : IsIso (etaleR1ShriekToStar (ρ ≫ π))) :
    (etaleGamma U'').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U'' (etaleTrRestrictionCompIso ρ π F).hom)) ≫
      etaleC2CorU (ρ ≫ π) hρπ ((etaleR1Trace (ρ ≫ π) tρπ).app F) =
    etaleC2CorU ρ hρ ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      etaleC2CorU π hπ ((etaleR1Trace π tπ).app F) := by
  rw [← etaleShT_cor_comp ρ π hρ hπ hρπ, ← etaleShT_trace_comp ρ π F tρ tπ tρπ]
  dsimp only [etaleC2CorU]
  rw [reassoc_of% (etaleShT_shapiro_naturality (ρ ≫ π) hρπ (etaleTrRestrictionCompIso ρ π F).hom)]
  simp only [etaleSheafInDegreeZeroMap_comp, Functor.map_comp]

omit [IsSeparated π] in
/-- **(S4) The inverse-system comparison.** The corestriction along `ρ` at `π^{-1} F`,
transported by the Shapiro isomorphisms of `ρ ≫ π` and `π` and by
`ρ^{-1} π^{-1} F ≅ (ρ ≫ π)^{-1} F`, is `RΓ(U, -)` of
`(ρ ≫ π)_* (ρ ≫ π)^{-1} F ≅ π_* ρ_* ρ^{-1} π^{-1} F ⟶ π_* π^{-1} F` (the direct image along `π`
of the trace of `ρ`). -/
theorem etaleShT_inverseSystem (F : EtaleAb U) (tρ : IsIso (etaleR1ShriekToStar ρ)) :
    (etaleR1Shapiro (ρ ≫ π) hρπ
        ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F)).inv ≫
      (etaleGamma U'').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap U'' (etaleTrRestrictionCompIso ρ π F).inv)) ≫
      etaleC2CorU ρ hρ
        ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      (etaleR1Shapiro π hπ ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
    (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap U ((etaleTrCompDirectImageIso ρ π F).hom ≫
        (etaleDirectImage π AddCommGrpCat.{u}).map
          ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))))) := by
  rw [Iso.inv_comp_eq]
  dsimp only [etaleC2CorU]
  have h2 := etaleShT_shapiro_comp ρ π hρ hπ hρπ ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
    ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))
  have h2' := h2 =≫ (etaleGamma U).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap U ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).inv.app
      ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))))
  simp only [Category.assoc, ← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp,
    Iso.hom_inv_id_app] at h2'
  erw [etaleSheafInDegreeZeroMap_id] at h2'
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h2'
  simp only [Category.assoc]
  erw [etaleShT_shapiro_naturality π hπ
    ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))]
  erw [reassoc_of% h2'.symm]
  rw [
    reassoc_of% (etaleShT_shapiro_naturality (ρ ≫ π) hρπ (etaleTrRestrictionCompIso ρ π F).inv)]
  simp only [etaleTrCompDirectImageIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Category.assoc]

end Corestriction

section ShapiroY

variable {U' U Y' Y : Scheme.{u}} (j : U ⟶ Y) (j' : U' ⟶ Y')
  (π : U' ⟶ U) (πY : Y' ⟶ Y) (hsq : j' ≫ πY = π ≫ j)
  (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)

/-- The underived tail of the Shapiro isomorphism on `Y`. -/
def etaleShTYTail (G : EtaleAb U') :
    (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U' G)) ⟶
      etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj
        ((etaleDirectImage π AddCommGrpCat.{u}).obj G)) :=
  (etaleR1PushSquareComplexIso j j' π πY hsq).hom.app (etaleSheafInDegreeZero U' G) ≫
    (etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.map
      (etaleDirectImageDegreeZeroIso π G).hom ≫
    (etaleDirectImageDegreeZeroIso j ((etaleDirectImage π AddCommGrpCat.{u}).obj G)).hom

theorem etaleShT_shapiroY_hom (G : EtaleAb U') :
    (etaleR1ShapiroY j j' π πY hsq hπY G).hom =
      (etaleGamma Y').rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G).inv) ≫
        etaleShTComplex πY hπY ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero U' G)) ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleShTYTail j j' π πY hsq G)) := by
  dsimp only [etaleR1ShapiroY, etaleShTComplex, etaleShTYTail]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_inv,
    Functor.map_comp, Category.assoc]

theorem etaleShTYTail_naturality {G G' : EtaleAb U'} (a : G ⟶ G') :
    (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map
        ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map
          (etaleSheafInDegreeZeroMap U' a)) ≫ etaleShTYTail j j' π πY hsq G' =
      etaleShTYTail j j' π πY hsq G ≫ etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map ((etaleDirectImage π AddCommGrpCat.{u}).map a)) := by
  have hn := (etaleR1PushSquareComplexIso j j' π πY hsq).hom.naturality
    (etaleSheafInDegreeZeroMap U' a)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  dsimp only [etaleShTYTail]
  rw [reassoc_of% hn, ← Functor.map_comp_assoc, etaleDirectImageDegreeZeroIso_hom_naturality,
    Functor.map_comp_assoc, etaleDirectImageDegreeZeroIso_hom_naturality]
  simp only [Category.assoc]

/-- **(S1Y) Naturality of the Shapiro isomorphism on `Y` in the coefficient sheaf.** -/
theorem etaleShT_shapiroY_naturality {G G' : EtaleAb U'} (a : G ⟶ G') :
    (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y' ((etaleDirectImage j' AddCommGrpCat.{u}).map a))) ≫
      (etaleR1ShapiroY j j' π πY hsq hπY G').hom =
    (etaleR1ShapiroY j j' π πY hsq hπY G).hom ≫ (etaleGamma Y).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage j AddCommGrpCat.{u}).map
          ((etaleDirectImage π AddCommGrpCat.{u}).map a)))) := by
  have e1 : (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y' ((etaleDirectImage j' AddCommGrpCat.{u}).map a))) ≫
      (etaleGamma Y').rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G').inv) =
      (etaleGamma Y').rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j' G).inv) ≫
        (etaleGamma Y').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map
            (etaleSheafInDegreeZeroMap U' a))) := by
    simp only [← Functor.map_comp, etaleDirectImageDegreeZeroIso_inv_naturality]
  have e3 := congrArg (fun t => (etaleGamma Y).rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map t)) (etaleShTYTail_naturality j j' π πY hsq a)
  simp only [Functor.map_comp] at e3
  rw [etaleShT_shapiroY_hom, etaleShT_shapiroY_hom, reassoc_of% e1,
    reassoc_of% (etaleShTComplex_naturality πY hπY
      ((etaleDirectImage j' AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap U' a))), e3]
  simp only [Category.assoc]

end ShapiroY

section TowerY

variable {U'' U' U Y'' Y' Y : Scheme.{u}} (j'' : U'' ⟶ Y'') (j' : U' ⟶ Y') (j : U ⟶ Y)
  (ρ : U'' ⟶ U') (ρY : Y'' ⟶ Y') (π : U' ⟶ U) (πY : Y' ⟶ Y)
  (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)

/-- The composite of two stacked squares commutes. -/
theorem etaleShTY_sq_comp (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j) :
    j'' ≫ ρY ≫ πY = (ρ ≫ π) ≫ j := by
  rw [← Category.assoc, hsqρ, Category.assoc, hsqπ, Category.assoc]

theorem etaleShTY_fst_snd {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Etale) {T : Scheme.{u}}
    (a : T ⟶ ((etaleBaseChange f).obj V).left) :
    (a ≫ pullback.fst V.hom f) ≫ V.hom = (a ≫ ((etaleBaseChange f).obj V).hom) ≫ f := by
  simp only [Category.assoc]
  exact congrArg (a ≫ ·) pullback.condition

theorem etaleShTY_comp_hom_fst_fst {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).hom.app V).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst V.hom (f ≫ g) :=
  closedPointBCSec_comp_hom_fst_fst f g V

theorem etaleShTY_comp_hom_fst_fst_assoc {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) {T : Scheme.{u}} (h : V.left ⟶ T) :
    ((etaleBaseChangeComp f g).hom.app V).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ h =
      pullback.fst V.hom (f ≫ g) ≫ h := by
  exact ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm.trans
    (congrArg (· ≫ h) (etaleShTY_comp_hom_fst_fst f g V))

theorem etaleShTY_comp_inv_fst {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) :
    ((etaleBaseChangeComp f g).inv.app V).left ≫ pullback.fst V.hom (f ≫ g) =
      pullback.fst ((etaleBaseChange g).obj V).hom f ≫ pullback.fst V.hom g :=
  closedPointBCSec_comp_inv_fst f g V

theorem etaleShTY_comp_inv_fst_assoc {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z)
    (V : Z.Etale) {T : Scheme.{u}} (h : V.left ⟶ T) :
    ((etaleBaseChangeComp f g).inv.app V).left ≫ pullback.fst V.hom (f ≫ g) ≫ h =
      pullback.fst ((etaleBaseChange g).obj V).hom f ≫ pullback.fst V.hom g ≫ h := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (etaleShTY_comp_inv_fst f g V)).trans
    (Category.assoc _ _ _))

theorem etaleShTY_eqToHom_fst {X Z : Scheme.{u}} {g g' : X ⟶ Z} (e : g = g') (V : Z.Etale) :
    ((eqToHom (congrArg etaleBaseChange e)).app V).left ≫ pullback.fst V.hom g' =
      pullback.fst V.hom g :=
  closedPointBCSec_eqToHom_fst e V

theorem etaleShTY_eqToHom_fst_assoc {X Z : Scheme.{u}} {g g' : X ⟶ Z} (e : g = g')
    (V : Z.Etale) {T : Scheme.{u}} (h : V.left ⟶ T) :
    ((eqToHom (congrArg etaleBaseChange e)).app V).left ≫ pullback.fst V.hom g' ≫ h =
      pullback.fst V.hom g ≫ h := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (etaleShTY_eqToHom_fst e V))

theorem etaleShTY_map_fst {X S : Scheme.{u}} (f : X ⟶ S) {V V' : S.Etale} (q : V ⟶ V') :
    ((etaleBaseChange f).map q).left ≫ pullback.fst V'.hom f = pullback.fst V.hom f ≫ q.left :=
  pullback.lift_fst _ _ _

theorem etaleShTY_map_fst_assoc {X S : Scheme.{u}} (f : X ⟶ S) {V V' : S.Etale} (q : V ⟶ V')
    {T : Scheme.{u}} (h : V'.left ⟶ T) :
    ((etaleBaseChange f).map q).left ≫ pullback.fst V'.hom f ≫ h =
      pullback.fst V.hom f ≫ q.left ≫ h := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (etaleShTY_map_fst f q)).trans
    (Category.assoc _ _ _))

theorem etaleShTY_map_eq {C : Type*} [Category C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    {A X₁ X₂ X₃ X₄ X₅ E : C} (a : X₁ ⟶ A) (b : E ⟶ X₁) (c : X₂ ⟶ A) (d₁ : X₃ ⟶ X₂)
    (d₂ : X₄ ⟶ X₃) (d₃ : X₅ ⟶ X₄) (e : E ⟶ X₅) (h : b ≫ a = e ≫ d₃ ≫ d₂ ≫ d₁ ≫ c) :
    P.map a.op ≫ P.map b.op = P.map c.op ≫ (P.map d₁.op ≫ P.map d₂.op ≫ P.map d₃.op) ≫
      P.map e.op := by
  rw [← P.map_comp, ← op_comp, h]
  simp only [op_comp, P.map_comp, Category.assoc]

/-- Morphisms into a threefold base change are determined by their projection to the
base object. -/
theorem etaleShTY_ext3 {B : U''.Etale} {W : Y.Etale}
    (x y : B ⟶ (etaleBaseChange j'').obj ((etaleBaseChange ρY).obj ((etaleBaseChange πY).obj W)))
    (h : x.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      y.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) : x = y := by
  have wx := MorphismProperty.Over.w x
  have wy := MorphismProperty.Over.w y
  have hb : (x.left ≫ pullback.fst _ j'') ≫ ((etaleBaseChange ρY).obj
      ((etaleBaseChange πY).obj W)).hom = (y.left ≫ pullback.fst _ j'') ≫
        ((etaleBaseChange ρY).obj ((etaleBaseChange πY).obj W)).hom :=
    (etaleShTY_fst_snd j'' _ x.left).trans ((congrArg (· ≫ j'') (wx.trans wy.symm)).trans
      (etaleShTY_fst_snd j'' _ y.left).symm)
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (h.trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm))
      · exact (etaleShTY_fst_snd ρY _ _).trans ((congrArg (· ≫ ρY) hb).trans
          (etaleShTY_fst_snd ρY _ _).symm)
    · exact hb
  · exact wx.trans wy.symm

/-- The canonical isomorphisms of iterated base changes around two stacked squares agree. -/
theorem etaleShTY_bc_coh (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j) (W : Y.Etale) :
    (etaleBaseChangeComp (ρ ≫ π) j).inv.app W ≫
      (eqToHom (congrArg etaleBaseChange
        (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ).symm)).app W ≫
      (etaleBaseChangeComp j'' (ρY ≫ πY)).hom.app W ≫
      (etaleBaseChange j'').map ((etaleBaseChangeComp ρY πY).hom.app W) =
    (etaleBaseChangeComp ρ π).hom.app ((etaleBaseChange j).obj W) ≫
      (etaleBaseChange ρ).map ((etaleBaseChangeComp π j).inv.app W) ≫
      (etaleBaseChange ρ).map ((eqToHom (congrArg etaleBaseChange hsqπ.symm)).app W) ≫
      (etaleBaseChange ρ).map ((etaleBaseChangeComp j' πY).hom.app W) ≫
      (etaleBaseChangeComp ρ j').inv.app ((etaleBaseChange πY).obj W) ≫
      (eqToHom (congrArg etaleBaseChange hsqρ.symm)).app ((etaleBaseChange πY).obj W) ≫
      (etaleBaseChangeComp j'' ρY).hom.app ((etaleBaseChange πY).obj W) := by
  apply etaleShTY_ext3
  change (((etaleBaseChangeComp (ρ ≫ π) j).inv.app W).left ≫
      ((eqToHom (congrArg etaleBaseChange
        (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ).symm)).app W).left ≫
      ((etaleBaseChangeComp j'' (ρY ≫ πY)).hom.app W).left ≫
      ((etaleBaseChange j'').map ((etaleBaseChangeComp ρY πY).hom.app W)).left) ≫
      pullback.fst ((etaleBaseChange ρY).obj ((etaleBaseChange πY).obj W)).hom j'' ≫
      pullback.fst ((etaleBaseChange πY).obj W).hom ρY ≫ pullback.fst W.hom πY =
    (((etaleBaseChangeComp ρ π).hom.app ((etaleBaseChange j).obj W)).left ≫
      ((etaleBaseChange ρ).map ((etaleBaseChangeComp π j).inv.app W)).left ≫
      ((etaleBaseChange ρ).map ((eqToHom (congrArg etaleBaseChange hsqπ.symm)).app W)).left ≫
      ((etaleBaseChange ρ).map ((etaleBaseChangeComp j' πY).hom.app W)).left ≫
      ((etaleBaseChangeComp ρ j').inv.app ((etaleBaseChange πY).obj W)).left ≫
      ((eqToHom (congrArg etaleBaseChange hsqρ.symm)).app ((etaleBaseChange πY).obj W)).left ≫
      ((etaleBaseChangeComp j'' ρY).hom.app ((etaleBaseChange πY).obj W)).left) ≫
      pullback.fst ((etaleBaseChange ρY).obj ((etaleBaseChange πY).obj W)).hom j'' ≫
      pullback.fst ((etaleBaseChange πY).obj W).hom ρY ≫ pullback.fst W.hom πY
  simp only [Category.assoc]
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (etaleShTY_map_fst_assoc j'' _ _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_comp_hom_fst_fst ρY πY W))))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (etaleShTY_comp_hom_fst_fst j'' (ρY ≫ πY) W))).trans ?_
  refine (whisker_eq _ (etaleShTY_eqToHom_fst
    (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ).symm W)).trans ?_
  refine (etaleShTY_comp_inv_fst (ρ ≫ π) j W).trans ?_
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (whisker_eq _ (etaleShTY_comp_hom_fst_fst_assoc j'' ρY ((etaleBaseChange πY).obj W) _))))))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_eqToHom_fst_assoc hsqρ.symm ((etaleBaseChange πY).obj W) _)))))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_comp_inv_fst_assoc ρ j' ((etaleBaseChange πY).obj W) _))))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_map_fst_assoc ρ _ _)))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_comp_hom_fst_fst j' πY W))))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (etaleShTY_map_fst_assoc ρ _ _))).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _
    (etaleShTY_eqToHom_fst hsqπ.symm W)))).symm
  refine Eq.trans ?_ (whisker_eq _ (etaleShTY_map_fst_assoc ρ _ _)).symm
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (etaleShTY_comp_inv_fst π j W))).symm
  exact (etaleShTY_comp_hom_fst_fst_assoc ρ π ((etaleBaseChange j).obj W) _).symm

/-- The identifications `πY_* j'_* ≅ j_* π_*` compose along two stacked squares. -/
theorem etaleShTY_pushSquare_comp (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (G : EtaleAb U'') :
    (etaleDirectImageComp ρY πY AddCommGrpCat.{u}).hom.app
        ((etaleDirectImage j'' AddCommGrpCat.{u}).obj G) ≫
      (etaleR1PushSquareIso j j'' (ρ ≫ π) (ρY ≫ πY)
        (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ)).hom.app G =
    (etaleDirectImage πY AddCommGrpCat.{u}).map ((etaleR1PushSquareIso j' j'' ρ ρY hsqρ).hom.app G) ≫
      (etaleR1PushSquareIso j j' π πY hsqπ).hom.app ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) ≫
      (etaleDirectImage j AddCommGrpCat.{u}).map
        ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G) := by
  ext1
  ext1
  funext ⟨W⟩
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  have e1 : ((etaleDirectImageComp ρY πY AddCommGrpCat.{u}).hom.app
      ((etaleDirectImage j'' AddCommGrpCat.{u}).obj G)).hom.app (Opposite.op W) =
      G.obj.map ((etaleBaseChange j'').map ((etaleBaseChangeComp ρY πY).hom.app W)).op := rfl
  have e2 := etaleR1PushSquareIso_hom_app_app j' j'' ρ ρY hsqρ G ((etaleBaseChange πY).obj W)
  have e3 := etaleR1PushSquareIso_hom_app_app j j' π πY hsqπ
    ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) W
  simp only [etaleR1DirectImage_obj_map] at e3
  have e4 : ((etaleDirectImage j AddCommGrpCat.{u}).map
      ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G)).hom.app (Opposite.op W) =
      G.obj.map ((etaleBaseChangeComp ρ π).hom.app ((etaleBaseChange j).obj W)).op := rfl
  have e2' : ((etaleDirectImage πY AddCommGrpCat.{u}).map
      ((etaleR1PushSquareIso j' j'' ρ ρY hsqρ).hom.app G)).hom.app (Opposite.op W) =
      ((etaleR1PushSquareIso j' j'' ρ ρY hsqρ).hom.app G).hom.app
        (Opposite.op ((etaleBaseChange πY).obj W)) := rfl
  rw [etaleR1PushSquareIso_hom_app_app, e1, e2', e2, e3, e4]
  simp only [← Functor.map_comp, ← op_comp, Functor.op_map, Quiver.Hom.unop_op]
  refine etaleShTY_map_eq G.obj _ _ _ _ _ _ _ ?_
  simp only [Category.assoc, eqToIso.inv]
  exact etaleShTY_bc_coh j'' j' j ρ ρY π πY hsqρ hsqπ W

theorem etaleShTY_pushSquareComplex_comp (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (K : CochainComplex.Plus (EtaleAb U'')) :
    (etaleShTPushComp ρY πY).app ((etaleDirectImage j'' AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleR1PushSquareComplexIso j j'' (ρ ≫ π) (ρY ≫ πY)
        (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ)).hom.app K =
    (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map
        ((etaleR1PushSquareComplexIso j' j'' ρ ρY hsqρ).hom.app K) ≫
      (etaleR1PushSquareComplexIso j j' π πY hsqπ).hom.app
        ((etaleDirectImage ρ AddCommGrpCat.{u}).mapCochainComplexPlus.obj K) ≫
      (etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.map
        ((etaleShTPushComp ρ π).app K) := by
  ext1
  ext n : 1
  simp only [etaleShTPushComp, etaleR1PushSquareComplexIso,
    ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, Iso.trans_hom,
    NatTrans.comp_app, NatTrans.mapCochainComplexPlus_app_hom,
    NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexPlus_map_hom,
    Functor.mapHomologicalComplex_map_f, etaleRestrictionMapCochainComplexPlusCompIso_hom_app_hom_f,
    etaleRestrictionMapCochainComplexPlusCompIso_inv_app_hom_f, Iso.symm_hom,
    Category.id_comp, Category.comp_id]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  exact etaleShTY_pushSquare_comp j'' j' j ρ ρY π πY hsqρ hsqπ (K.obj.X n)

theorem etaleShTYTail_comp (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (G : EtaleAb U'') :
    (etaleShTPushComp ρY πY).app ((etaleDirectImage j'' AddCommGrpCat.{u}).mapCochainComplexPlus.obj
        (etaleSheafInDegreeZero U'' G)) ≫
      etaleShTYTail j j'' (ρ ≫ π) (ρY ≫ πY) (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ) G =
    (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleShTYTail j' j'' ρ ρY hsqρ G) ≫
      (etaleDirectImage πY AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleDirectImageDegreeZeroIso j' ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G)).inv ≫
      etaleShTYTail j j' π πY hsqπ ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G) ≫
      etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map
        ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G)) := by
  have n1 := (etaleR1PushSquareComplexIso j j' π πY hsqπ).hom.naturality
    (etaleDirectImageDegreeZeroIso ρ G).hom
  dsimp only [Functor.comp_map, Functor.comp_obj] at n1
  have n2 := etaleDirectImageDegreeZeroIso_hom_naturality j
    (F := (etaleDirectImage π AddCommGrpCat.{u}).obj ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G))
    ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G)
  have n3 := congrArg (etaleDirectImage j AddCommGrpCat.{u}).mapCochainComplexPlus.map
    (etaleShTDegreeZero_comp ρ π G)
  simp only [Functor.map_comp] at n3
  have n4 := etaleShTY_pushSquareComplex_comp j'' j' j ρ ρY π πY hsqρ hsqπ
    (etaleSheafInDegreeZero U'' G)
  dsimp only [etaleShTYTail]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
  rw [reassoc_of% n1, ← n2, ← reassoc_of% n3, ← reassoc_of% n4]

/-- **(S2Y) Transitivity of the Shapiro isomorphism on `Y`** for two stacked squares. -/
theorem etaleShT_shapiroY_comp (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (hρY : (etaleDirectImage ρY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hρπY : (etaleDirectImage (ρY ≫ πY) AddCommGrpCat.{u}).PreservesEpimorphisms)
    (G : EtaleAb U'') :
    (etaleR1ShapiroY j j'' (ρ ≫ π) (ρY ≫ πY) (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ)
        hρπY G).hom =
      (etaleR1ShapiroY j' j'' ρ ρY hsqρ hρY G).hom ≫
        (etaleR1ShapiroY j j' π πY hsqπ hπY ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G)).hom ≫
        (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map
            ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).hom.app G)))) := by
  have e := etaleShTComplex_naturality πY hπY (etaleShTYTail j' j'' ρ ρY hsqρ G ≫
    (etaleDirectImageDegreeZeroIso j' ((etaleDirectImage ρ AddCommGrpCat.{u}).obj G)).inv)
  simp only [Functor.map_comp, Category.assoc] at e
  rw [etaleShT_shapiroY_hom, etaleShT_shapiroY_hom, etaleShT_shapiroY_hom,
    etaleShTComplex_comp ρY πY hρY hπY hρπY]
  simp only [Category.assoc]
  rw [reassoc_of% e]
  simp only [← Functor.map_comp, etaleShTYTail_comp j'' j' j ρ ρY π πY hsqρ hsqπ G]

/-- **(S3Y) Transitivity of corestriction on `Y`**, for arbitrary maps `τρ`, `τπ`. -/
theorem etaleShT_corY_comp [IsOpenImmersion j''] [IsOpenImmersion j'] [IsOpenImmersion j]
    (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (hρY : (etaleDirectImage ρY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hρπY : (etaleDirectImage (ρY ≫ πY) AddCommGrpCat.{u}).PreservesEpimorphisms)
    {G : EtaleAb U''} {G' : EtaleAb U'} {F : EtaleAb U}
    (τρ : (etaleDirectImage ρ AddCommGrpCat.{u}).obj G ⟶ G')
    (τπ : (etaleDirectImage π AddCommGrpCat.{u}).obj G' ⟶ F) :
    etaleC2CorY j j'' (ρ ≫ π) (ρY ≫ πY) (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ) hρπY
        ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).inv.app G ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map τρ ≫ τπ) =
      etaleC2CorY j' j'' ρ ρY hsqρ hρY τρ ≫ etaleC2CorY j j' π πY hsqπ hπY τπ := by
  dsimp only [etaleC2CorY]
  rw [etaleShT_shapiroY_comp j'' j' j ρ ρY π πY hsqρ hsqπ hρY hπY hρπY]
  simp only [Category.assoc]
  rw [reassoc_of% (etaleShT_shapiroY_naturality j j' π πY hsqπ hπY τρ)]
  simp only [← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp, Iso.hom_inv_id_app_assoc]

variable [Etale ρ] [Etale π] [IsSeparated ρ] [IsSeparated π]

/-- **(S3Y, traces)** `cor_{ρ ≫ π} = cor_π ∘ cor_ρ` on `Y` for the canonical traces. -/
theorem etaleShT_corY_trace_comp [IsOpenImmersion j''] [IsOpenImmersion j'] [IsOpenImmersion j]
    (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (hρY : (etaleDirectImage ρY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hρπY : (etaleDirectImage (ρY ≫ πY) AddCommGrpCat.{u}).PreservesEpimorphisms)
    (F : EtaleAb U) (tρ : IsIso (etaleR1ShriekToStar ρ))
    (tπ : IsIso (etaleR1ShriekToStar π)) (tρπ : IsIso (etaleR1ShriekToStar (ρ ≫ π))) :
    (etaleGamma Y'').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y'' ((etaleDirectImage j'' AddCommGrpCat.{u}).map
          (etaleTrRestrictionCompIso ρ π F).hom))) ≫
      etaleC2CorY j j'' (ρ ≫ π) (ρY ≫ πY) (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ) hρπY
        ((etaleR1Trace (ρ ≫ π) tρπ).app F) =
    etaleC2CorY j' j'' ρ ρY hsqρ hρY
        ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      etaleC2CorY j j' π πY hsqπ hπY ((etaleR1Trace π tπ).app F) := by
  rw [← etaleShT_corY_comp j'' j' j ρ ρY π πY hsqρ hsqπ hρY hπY hρπY,
    ← etaleShT_trace_comp ρ π F tρ tπ tρπ]
  dsimp only [etaleC2CorY]
  rw [reassoc_of% (etaleShT_shapiroY_naturality j j'' (ρ ≫ π) (ρY ≫ πY)
    (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ) hρπY (etaleTrRestrictionCompIso ρ π F).hom)]
  simp only [etaleSheafInDegreeZeroMap_comp, Functor.map_comp]

omit [IsSeparated π] in
/-- **(S4Y) The inverse-system comparison on `Y`.** -/
theorem etaleShT_inverseSystemY [IsOpenImmersion j''] [IsOpenImmersion j'] [IsOpenImmersion j]
    (hsqρ : j'' ≫ ρY = ρ ≫ j') (hsqπ : j' ≫ πY = π ≫ j)
    (hρY : (etaleDirectImage ρY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hπY : (etaleDirectImage πY AddCommGrpCat.{u}).PreservesEpimorphisms)
    (hρπY : (etaleDirectImage (ρY ≫ πY) AddCommGrpCat.{u}).PreservesEpimorphisms)
    (F : EtaleAb U) (tρ : IsIso (etaleR1ShriekToStar ρ)) :
    (etaleR1ShapiroY j j'' (ρ ≫ π) (ρY ≫ πY) (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ)
        hρπY ((etaleOrdinaryRestriction (ρ ≫ π) AddCommGrpCat.{u}).obj F)).inv ≫
      (etaleGamma Y'').rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y'' ((etaleDirectImage j'' AddCommGrpCat.{u}).map
          (etaleTrRestrictionCompIso ρ π F).inv))) ≫
      etaleC2CorY j' j'' ρ ρY hsqρ hρY
        ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)) ≫
      (etaleR1ShapiroY j j' π πY hsqπ hπY
        ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)).hom =
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map
        ((etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{u}).map
            ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))))) := by
  rw [Iso.inv_comp_eq]
  dsimp only [etaleC2CorY]
  have h2 := etaleShT_shapiroY_comp j'' j' j ρ ρY π πY hsqρ hsqπ hρY hπY hρπY
    ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))
  have h2' := h2 =≫ (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map
      ((etaleDirectImageComp ρ π AddCommGrpCat.{u}).inv.app
        ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))))))
  simp only [Category.assoc, ← Functor.map_comp, ← etaleSheafInDegreeZeroMap_comp,
    Iso.hom_inv_id_app] at h2'
  erw [CategoryTheory.Functor.map_id, etaleSheafInDegreeZeroMap_id] at h2'
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h2'
  simp only [Category.assoc]
  erw [etaleShT_shapiroY_naturality j j' π πY hsqπ hπY
    (G := (etaleDirectImage ρ AddCommGrpCat.{u}).obj ((etaleOrdinaryRestriction ρ AddCommGrpCat.{u}).obj
      ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F)))
    ((etaleR1Trace ρ tρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{u}).obj F))]
  rw [reassoc_of% h2'.symm]
  rw [reassoc_of% (etaleShT_shapiroY_naturality j j'' (ρ ≫ π) (ρY ≫ πY)
    (etaleShTY_sq_comp j'' j' j ρ ρY π πY hsqρ hsqπ) hρπY (etaleTrRestrictionCompIso ρ π F).inv)]
  simp only [etaleTrCompDirectImageIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Category.assoc]

end TowerY

end ZInQ.Manuscript.RC.KatoSupport
