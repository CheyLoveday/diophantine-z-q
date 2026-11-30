import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient

/-! # The global coefficient form on `Y` and naturality of the local restriction

Notation: `Y = Spec ℤ[1/2]`, `Y_n = Spec 𝓞_{K_n}[1/2]`, `U = Spec ℤ[1/(2M)]`,
`U_n = Spec 𝓞_{K_n}[1/(2M)]`, `π_Y : Y_n ⟶ Y`, `π_U : U_n ⟶ U`, `j : U ⟶ Y`, `j_n : U_n ⟶ Y_n`.

* `katoLCG_isPullback`: `U_n = U ×_Y Y_n` (pasting the localization squares over `𝓞_ℚ`).
* `katoLCGBaseChange`: `π_Y^{-1} j_* ≅ j_{n*} π_U^{-1}`.
* `katoLCGlobalIso` (R3): `π_{Y*} π_Y^{-1} (j_* galoisSheaf N) ≅ j_* galoisSheaf (N ⊗ ℤ[G_n])`,
  natural in `N`.
* Concrete form: `katoLCGPsi : (W ×_Y U) ×_U U_n ≅ (W ×_Y Y_n) ×_Y U` (natural in `W`),
  `katoLCGPsi_act` (it intertwines `1 × act γ` on both sides, from `katoLCG_act_comm`),
  `katoLCGInducedJIsoC` (restriction along it), `katoLCGInducedJIsoC_action`, and
  `katoLCGlobalIsoC`, `katoLCGlobalIsoC_action`: the global coefficient form intertwines the
  action of `γ ∈ G_n` on `π_{Y*} π_Y^{-1} (j_* galoisSheaf N)` with the translation by `γ`.
* (R2) `katoLCG_shapiroRes_naturality` (for any square of finite étale covers) and
  `katoLCLocalRes_naturality`: the local restriction at `2` is natural in the coefficient sheaf.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction NumberField

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Square

variable (n M : ℕ) [NeZero M]

/-- `Y_n = Y ×_{Spec 𝓞_ℚ} Spec 𝓞_{K_n}`. -/
theorem katoLCG_isPullback_Y :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 (Kn n)) (Localization.Away (2 : 𝓞 (Kn n))))))
      (katoTowPi n) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ))))) := by
  have : IsLocalization (Submonoid.map (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) (Submonoid.powers 2))
      (Localization.Away (2 : 𝓞 (Kn n))) :=
    katoTow_isLocalization (n := n) (s := 2) (u := 2) (map_ofNat _ 2)
  refine isPullback_SpecMap_of_isPushout _ _ _ _ ?_
  exact CommRingCat.isPushout_of_isLocalization (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))
    (algebraMap (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))))
    ((IsScalarTower.algebraMap_eq _ _ _).symm.trans (IsScalarTower.algebraMap_eq _ _ _))
    (Submonoid.powers (2 : 𝓞 ℚ))

omit [NeZero M] in
/-- `U_n = U ×_{Spec 𝓞_ℚ} Spec 𝓞_{K_n}`. -/
theorem katoLCG_isPullback_U :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 (Kn n))
        (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))))))
      (katoTowPiU n M) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ)
        (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))))) := by
  have : IsLocalization (Submonoid.map (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))
      (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
    katoTow_isLocalization (n := n) (s := 2 * (M : 𝓞 ℚ)) (u := 2 * (M : 𝓞 (Kn n)))
      (katoCyc_twoM_eq n M)
  refine isPullback_SpecMap_of_isPushout _ _ _ _ ?_
  exact CommRingCat.isPushout_of_isLocalization (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))
    (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))))
    ((IsScalarTower.algebraMap_eq _ _ _).symm.trans (IsScalarTower.algebraMap_eq _ _ _))
    (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))

/-- **`U_n = U ×_Y Y_n`**: the square `j_n ≫ π_Y = π_U ≫ j` is cartesian. -/
theorem katoLCG_isPullback :
    IsPullback (katoFullOpen (Kn n) M) (katoTowPiU n M) (katoTowPi n) (katoFullOpen ℚ M) := by
  refine IsPullback.of_right ?_ (katoCyc_hsq n M) (katoLCG_isPullback_Y n)
  rw [katoFullOpen_comp, katoFullOpen_comp]
  exact katoLCG_isPullback_U n M

end Square

section Naturality

variable {X Y T T' : Scheme.{0}} {π : X ⟶ Y} {g : T ⟶ Y} {π' : T' ⟶ T} {g' : T' ⟶ X}
  [Etale π] [Etale π'] [IsSeparated π] [IsSeparated π']

/-- **The local Shapiro restriction is natural in the coefficient sheaf.** -/
theorem katoLCG_shapiroRes_naturality (hsq : IsPullback g' π' π g)
    (hπ : IsIso (etaleR1ShriekToStar π)) (hπ' : IsIso (etaleR1ShriekToStar π'))
    {F F' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0}} (a : F ⟶ F') :
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage π AddCommGrpCat.{0}).map
          ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).map a)))) ≫
      etaleLGShapiroRes hsq hπ hπ' F' =
    etaleLGShapiroRes hsq hπ hπ' F ≫ (etaleGamma T).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap T
        ((etaleDirectImage π' AddCommGrpCat.{0}).map
          ((etaleOrdinaryRestriction π' AddCommGrpCat.{0}).map ((etaleInverseImage g).map a))))) := by
  have h1 := (etaleDerivedPullbackSections g).naturality (DerivedCategory.Plus.Q.map
    (etaleSheafInDegreeZeroMap Y ((etaleDirectImage π AddCommGrpCat.{0}).map
      ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).map a))))
  have h2 := etaleFBCInverseImageDegreeZero_naturality g ((etaleDirectImage π AddCommGrpCat.{0}).map
    ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).map a))
  have h3 := (etaleFBCDirect π g π' g' hsq hπ hπ').hom.naturality
    ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).map a)
  have h4 := (etaleFBCInverseImageMap π g π' g' hsq).naturality a
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h3 h4
  have h34 : (etaleInverseImage g).map ((etaleDirectImage π AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).map a)) ≫
      ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
          ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).obj F') ≫
        (etaleDirectImage π' AddCommGrpCat.{0}).map ((etaleFBCInverseImageMap π g π' g' hsq).app F')) =
      ((etaleFBCDirect π g π' g' hsq hπ hπ').hom.app
          ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).obj F) ≫
        (etaleDirectImage π' AddCommGrpCat.{0}).map ((etaleFBCInverseImageMap π g π' g' hsq).app F)) ≫
      (etaleDirectImage π' AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction π' AddCommGrpCat.{0}).map ((etaleInverseImage g).map a)) := by
    rw [← Category.assoc, h3, Category.assoc, ← Functor.map_comp, h4, Functor.map_comp,
      Category.assoc]
  rw [etaleLG_shapiroRes_eq, etaleLG_shapiroRes_eq, ← Category.assoc, h1, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, h2, Category.assoc,
    ← Functor.map_comp, ← etaleFBC_sheafInDegreeZeroMap_comp, h34, etaleFBC_sheafInDegreeZeroMap_comp,
    Functor.map_comp]
  simp only [Functor.map_comp, Category.assoc]

end Naturality

section LocalNaturality

/-- `ℤ[1/2] ⟶ ℚ₂`, as an algebra (local instance; the same algebra as for `T'_n`). -/
local instance katoLCGPadicAlgebra : Algebra (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2] :=
  (IsLocalization.Away.lift (2 : 𝓞 ℚ) etaleFBCPadic_isUnit_two).toAlgebra

variable (n : ℕ)

/-- `ε_* ε^{-1} g^* F ≅ E^{-1}(M₂ ⊗ ℤ[G_n])` is natural in `F`. -/
theorem katoLCLocalCoeffIso_naturality {F F' : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}}
    (a : F ⟶ F') :
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).map a)) ≫ (katoLCLocalCoeffIso n F').hom =
      (katoLCLocalCoeffIso n F).hom ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).map a))) := by
  have hu := (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.naturality ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).map a)
  have hp := (katoLCPadicInducedIso n).hom.naturality ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).map a))
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hu hp
  simp only [katoLCLocalCoeffIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map]
  rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hu, Functor.map_comp,
    Functor.map_comp, Category.assoc, hp, Category.assoc]

/-- **(R2) The local restriction at `2` is natural in the coefficient sheaf.** -/
theorem katoLCLocalRes_naturality {F F' : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}}
    (a : F ⟶ F') :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).map a)))) ≫ katoLCLocalRes n F' =
      katoLCLocalRes n F ≫ (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).map a)))))) := by
  rw [katoLCLocalRes, katoLCLocalRes, ← Category.assoc, katoLCG_shapiroRes_naturality,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← etaleFBC_sheafInDegreeZeroMap_comp, katoLCLocalCoeffIso_naturality,
    etaleFBC_sheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp]

end LocalNaturality

section Global

/-- `Spec` of an étale algebra map is étale (local instance). -/
local instance katoLCGSpecMapEtale {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable (n M : ℕ) [NeZero M]

/-- **Base change for `j_*`**: `π_Y^{-1} j_* ≅ j_{n*} π_U^{-1}`. -/
def katoLCGBaseChange :
    etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ≅
      etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0} :=
  etaleR1DirectImageBaseChange (katoFullOpen ℚ M) (katoTowPi n) (katoTowPiU n M)
    (katoFullOpen (Kn n) M) (katoLCG_isPullback n M).flip

/-- `π_{Y*} j_{n*} ≅ j_* π_{U*}` (from `j_n ≫ π_Y = π_U ≫ j`). -/
def katoLCGCompIso :
    etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} :=
  etaleDirectImageComp _ _ _ ≪≫ katoGTDirectImageCongr (katoCyc_hsq n M) ≪≫
    (etaleDirectImageComp _ _ _).symm

/-- `π_{Y*} π_Y^{-1} j_* ≅ j_* π_{U*} π_U^{-1}`. -/
def katoLCGInducedJIso :
    etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}) ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoLCGBaseChange n M) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (katoLCGCompIso n M) ≪≫
    (Functor.associator _ _ _).symm

/-- **(R3) The global coefficient form on `Y`**: for `F = j_* galoisSheaf N`,
`π_{Y*} π_Y^{-1} F ≅ j_* galoisSheaf (N ⊗ ℤ[G_n])`, natural in the discrete
`Gal(ℚ̄/ℚ)`-module `N`. -/
def katoLCGlobalIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} :=
  Functor.isoWhiskerLeft _ (katoLCGInducedJIso n M) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫ katoGBInducedIsoTower n M) _ ≪≫
    Functor.associator _ _ _

end Global

section Concrete

/-- `Spec` of an étale algebra map is étale (local instance). -/
local instance katoLCGSpecMapEtale' {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

variable (n M : ℕ) [NeZero M]

/-- `W ↦ (W ×_Y Y_n) ×_Y U` (via `Y_n ⟶ Y`), as a functor `Y.Etale ⥤ U.Etale`. -/
abbrev katoLCGPhi1 : katoTowY.Etale ⥤ (katoTowU M).Etale :=
  etaleBaseChange (katoTowPi n) ⋙ etalePostcompose (katoTowPi n) ⋙
    etaleBaseChange (katoFullOpen ℚ M)

/-- `W ↦ (W ×_Y U) ×_U U_n` (via `U_n ⟶ U`), as a functor `Y.Etale ⥤ U.Etale`. -/
abbrev katoLCGPhi2 : katoTowY.Etale ⥤ (katoTowU M).Etale :=
  etaleBaseChange (katoFullOpen ℚ M) ⋙ etaleBaseChange (katoTowPiU n M) ⋙
    etalePostcompose (katoTowPiU n M)

/-- `katoLCGPhi1` is continuous (local instance). -/
local instance katoLCGPhi1_isContinuous :
    (katoLCGPhi1 n M).IsContinuous katoTowY.smallEtaleTopology (katoTowU M).smallEtaleTopology :=
  have : (etalePostcompose (katoTowPi n) ⋙ etaleBaseChange (katoFullOpen ℚ M)).IsContinuous
      (katoTowYn n).smallEtaleTopology (katoTowU M).smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ katoTowY.smallEtaleTopology _
  Functor.isContinuous_comp _ _ _ (katoTowYn n).smallEtaleTopology _

/-- `katoLCGPhi2` is continuous (local instance). -/
local instance katoLCGPhi2_isContinuous :
    (katoLCGPhi2 n M).IsContinuous katoTowY.smallEtaleTopology (katoTowU M).smallEtaleTopology :=
  have : (etaleBaseChange (katoTowPiU n M) ⋙ etalePostcompose (katoTowPiU n M)).IsContinuous
      (katoTowU M).smallEtaleTopology (katoTowU M).smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ (katoTowUn n M).smallEtaleTopology _
  Functor.isContinuous_comp _ _ _ (katoTowU M).smallEtaleTopology _

/-- The base change square of `katoLCG_isPullback`, as an isomorphism of functors. -/
abbrev katoLCGE :
    etaleBaseChange (katoFullOpen (Kn n) M) ⋙ etalePostcompose (katoTowPiU n M) ≅
      etalePostcompose (katoTowPi n) ⋙ etaleBaseChange (katoFullOpen ℚ M) :=
  etaleR1BaseChangePostcomposeIso (katoFullOpen ℚ M) (katoTowPi n) (katoTowPiU n M)
    (katoFullOpen (Kn n) M) (katoLCG_isPullback n M).flip

/-- The component at `W` of the canonical isomorphism `(W ×_Y U) ×_U U_n ≅ (W ×_Y Y_n) ×_Y U`. -/
def katoLCGPsiApp (W : katoTowY.Etale) : (katoLCGPhi2 n M).obj W ≅ (katoLCGPhi1 n M).obj W :=
  (etalePostcompose (katoTowPiU n M)).mapIso
      ((etaleBaseChangeComp (katoTowPiU n M) (katoFullOpen ℚ M)).app W).symm ≪≫
    (etalePostcompose (katoTowPiU n M)).mapIso ((katoGBCBCCongr (katoCyc_hsq n M).symm).app W) ≪≫
    (etalePostcompose (katoTowPiU n M)).mapIso
      ((etaleBaseChangeComp (katoFullOpen (Kn n) M) (katoTowPi n)).app W) ≪≫
    (katoLCGE n M).app ((etaleBaseChange (katoTowPi n)).obj W)

theorem katoLCGPsiApp_hom (W : katoTowY.Etale) :
    (katoLCGPsiApp n M W).hom =
      (etalePostcompose (katoTowPiU n M)).map
          ((etaleBaseChangeComp (katoTowPiU n M) (katoFullOpen ℚ M)).inv.app W) ≫
        (etalePostcompose (katoTowPiU n M)).map
          ((katoGBCBCCongr (katoCyc_hsq n M).symm).hom.app W) ≫
        (etalePostcompose (katoTowPiU n M)).map
          ((etaleBaseChangeComp (katoFullOpen (Kn n) M) (katoTowPi n)).hom.app W) ≫
        (katoLCGE n M).hom.app ((etaleBaseChange (katoTowPi n)).obj W) :=
  rfl

/-- **The canonical isomorphism `(W ×_Y U) ×_U U_n ≅ (W ×_Y Y_n) ×_Y U`, natural in `W`.** -/
def katoLCGPsi : katoLCGPhi2 n M ≅ katoLCGPhi1 n M :=
  NatIso.ofComponents (katoLCGPsiApp n M) (by
    intro W₁ W₂ f
    have n1 := (etaleBaseChangeComp (katoTowPiU n M) (katoFullOpen ℚ M)).inv.naturality f
    have n2 := (katoGBCBCCongr (katoCyc_hsq n M).symm).hom.naturality f
    have n3 := (etaleBaseChangeComp (katoFullOpen (Kn n) M) (katoTowPi n)).hom.naturality f
    have n4 := (katoLCGE n M).hom.naturality ((etaleBaseChange (katoTowPi n)).map f)
    dsimp only [Functor.comp_map, Functor.comp_obj] at n1 n4
    rw [katoLCGPsiApp_hom, katoLCGPsiApp_hom]
    change (etalePostcompose (katoTowPiU n M)).map ((etaleBaseChange (katoTowPiU n M)).map
        ((etaleBaseChange (katoFullOpen ℚ M)).map f)) ≫ _ = _
    rw [← Functor.map_comp_assoc, n1, Functor.map_comp_assoc, ← Functor.map_comp_assoc
      (etalePostcompose (katoTowPiU n M)) _ ((katoGBCBCCongr (katoCyc_hsq n M).symm).hom.app W₂), n2,
      Functor.map_comp_assoc, ← Functor.map_comp_assoc (etalePostcompose (katoTowPiU n M)) _
        ((etaleBaseChangeComp (katoFullOpen (Kn n) M) (katoTowPi n)).hom.app W₂), n3,
      Functor.map_comp_assoc]
    change _ ≫ _ ≫ _ ≫ (etalePostcompose (katoTowPiU n M)).map
      ((etaleBaseChange (katoFullOpen (Kn n) M)).map ((etaleBaseChange (katoTowPi n)).map f)) ≫ _ = _
    rw [n4]
    simp only [Category.assoc]
    rfl)

theorem katoLCGPsi_hom_app (W : katoTowY.Etale) :
    (katoLCGPsi n M).hom.app W = (katoLCGPsiApp n M W).hom :=
  rfl

theorem katoLCG_aux_chain {A B C D E F H : Scheme.{0}} {c1 : A ⟶ B} {c2 : B ⟶ C} {c3 : C ⟶ D}
    {c4 : D ⟶ E} {p : E ⟶ F} {q : F ⟶ H} {r : D ⟶ F} {t : C ⟶ H} {u : B ⟶ H} {v : A ⟶ H}
    (h4 : c4 ≫ p = r) (h3 : c3 ≫ r ≫ q = t) (h2 : c2 ≫ t = u) (h1 : c1 ≫ u = v) :
    (c1 ≫ c2 ≫ c3 ≫ c4) ≫ p ≫ q = v := by
  simp only [Category.assoc]
  rw [reassoc_of% h4, h3, h2, h1]

theorem katoLCGE_fst (V : (katoTowYn n).Etale) :
    ((katoLCGE n M).hom.app V).left ≫ pullback.fst (V.hom ≫ katoTowPi n) (katoFullOpen ℚ M) =
      pullback.fst V.hom (katoFullOpen (Kn n) M) :=
  IsPullback.isoPullback_hom_fst _

theorem katoLCGPsi_fst_fst (W : katoTowY.Etale) :
    (katoLCGPsiApp n M W).hom.left ≫
        pullback.fst (pullback.snd W.hom (katoTowPi n) ≫ katoTowPi n) (katoFullOpen ℚ M) ≫
          pullback.fst W.hom (katoTowPi n) =
      pullback.fst (pullback.snd W.hom (katoFullOpen ℚ M)) (katoTowPiU n M) ≫
        pullback.fst W.hom (katoFullOpen ℚ M) := by
  exact katoLCG_aux_chain
    (katoLCGE_fst n M ((etaleBaseChange (katoTowPi n)).obj W))
    (katoGBC_bcComp_hom_fst_fst _ _ W) (katoGBCBCCongrApp_hom_fst (katoCyc_hsq n M).symm W)
    (katoGBC_bcComp_inv_fst _ _ W)

theorem katoLCGPsi_fst_snd (W : katoTowY.Etale) :
    (katoLCGPsiApp n M W).hom.left ≫
        pullback.fst (pullback.snd W.hom (katoTowPi n) ≫ katoTowPi n) (katoFullOpen ℚ M) ≫
          pullback.snd W.hom (katoTowPi n) =
      pullback.snd (pullback.snd W.hom (katoFullOpen ℚ M)) (katoTowPiU n M) ≫
        katoFullOpen (Kn n) M := by
  exact katoLCG_aux_chain
    (katoLCGE_fst n M ((etaleBaseChange (katoTowPi n)).obj W))
    (katoGBC_bcComp_hom_fst_snd _ _ W)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ katoFullOpen (Kn n) M) (katoGBCBCCongrApp_hom_snd (katoCyc_hsq n M).symm W)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ katoFullOpen (Kn n) M) (katoGBC_bcComp_inv_snd _ _ W)))

omit [NeZero M] in
/-- The actions on `U_n` and `Y_n` are compatible with `j_n : U_n ⟶ Y_n`. -/
theorem katoLCG_act_comm (γ : katoTowG n) :
    katoTowActFull n M γ ≫ katoFullOpen (Kn n) M = katoFullOpen (Kn n) M ≫ katoTowAct n γ := by
  rw [katoTowActFull, katoTowAct, katoTowActOf, katoTowActOf, katoFullOpen, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 (Kn n)))
  refine RingHom.ext fun x => ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    katoTowLocAut_algebraMap, katoFullRingMap_algebraMap]

theorem katoLCG_auxA {X P Q S : Scheme.{0}} {ψ : X ⟶ P} {B : P ⟶ P} {f : P ⟶ Q} {a : Q ⟶ Q}
    {g : Q ⟶ S} {A : X ⟶ X} {k : X ⟶ S} (hB : B ≫ f = f ≫ a) (ha : a ≫ g = g)
    (hψ : ψ ≫ f ≫ g = k) (hA : A ≫ k = k) : ((ψ ≫ B) ≫ f) ≫ g = ((A ≫ ψ) ≫ f) ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% hB, ha, hψ, hA]

theorem katoLCG_auxB {X P Q S : Scheme.{0}} {ψ : X ⟶ P} {B : P ⟶ P} {f : P ⟶ Q} {a : Q ⟶ Q}
    {g : Q ⟶ S} {A : X ⟶ X} {k : X ⟶ S} {c : S ⟶ S} (hB : B ≫ f = f ≫ a) (ha : a ≫ g = g ≫ c)
    (hψ : ψ ≫ f ≫ g = k) (hA : A ≫ k = k ≫ c) : ((ψ ≫ B) ≫ f) ≫ g = ((A ≫ ψ) ≫ f) ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% hB, ha, reassoc_of% hψ, hψ, hA]

theorem katoLCG_auxC {X P S : Scheme.{0}} {ψ : X ⟶ P} {B : P ⟶ P} {A : X ⟶ X} {s : P ⟶ S}
    {h : X ⟶ S} (hB : B ≫ s = s) (hψ : ψ ≫ s = h) (hA : A ≫ h = h) :
    (ψ ≫ B) ≫ s = (A ≫ ψ) ≫ s := by
  rw [Category.assoc, hB, hψ, Category.assoc, hψ, hA]

/-- **Site-level compatibility of the actions**: under `katoLCGPsi`, `1 × act γ` on
`(W ×_Y Y_n) ×_Y U` corresponds to `1 × act γ` on `(W ×_Y U) ×_U U_n`. -/
theorem katoLCGPsi_act (γ : katoTowG n) (W : katoTowY.Etale) :
    (katoLCGPsi n M).hom.app W ≫
        (etaleBaseChange (katoFullOpen ℚ M)).map ((etaleGalAct (katoTowCover n) γ).app W) =
      (etaleGalAct (katoTowCoverFull n M) γ).app ((etaleBaseChange (katoFullOpen ℚ M)).obj W) ≫
        (katoLCGPsi n M).hom.app W := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact katoLCG_auxA (etaleFBC_bc_map_fst (katoFullOpen ℚ M) _)
        (etaleGalActLeft_fst (katoTowCover n) γ W) (katoLCGPsi_fst_fst n M W)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst W.hom (katoFullOpen ℚ M))
          (etaleGalActLeft_fst (katoTowCoverFull n M) γ ((etaleBaseChange (katoFullOpen ℚ M)).obj W))))
    · exact katoLCG_auxB (etaleFBC_bc_map_fst (katoFullOpen ℚ M) _)
        (etaleGalActLeft_snd (katoTowCover n) γ W) (katoLCGPsi_fst_snd n M W)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ katoFullOpen (Kn n) M)
          (etaleGalActLeft_snd (katoTowCoverFull n M) γ
            ((etaleBaseChange (katoFullOpen ℚ M)).obj W)))).trans
          ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (katoLCG_act_comm n M γ))))
  · exact katoLCG_auxC
      (MorphismProperty.Over.w ((etaleBaseChange (katoFullOpen ℚ M)).map
        ((etaleGalAct (katoTowCover n) γ).app W)))
      (MorphismProperty.Over.w ((katoLCGPsi n M).hom.app W))
      (MorphismProperty.Over.w ((etaleGalAct (katoTowCoverFull n M) γ).app
        ((etaleBaseChange (katoFullOpen ℚ M)).obj W)))

/-- **Concrete form of `π_{Y*} π_Y^{-1} j_* ≅ j_* π_{U*} π_U^{-1}`**: restriction along
`katoLCGPsi`. -/
def katoLCGInducedJIsoC :
    etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}) ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} :=
  Functor.sheafPushforwardContinuousIso (katoLCGPsi n M).symm AddCommGrpCat.{0} _ _

theorem katoLCGInducedJIsoC_hom_app (G : EtaleAb (katoTowU M)) (W : katoTowY.Etale) :
    ((katoLCGInducedJIsoC n M).hom.app G).hom.app (op W) =
      G.obj.map ((katoLCGPsi n M).hom.app W).op :=
  rfl

/-- **(R3), Galois-action compatibility of the base change step**: the action of `γ ∈ G_n` on
`π_{Y*} π_Y^{-1} (j_* G)` corresponds to `j_*` of the action on `π_{U*} π_U^{-1} G`. -/
theorem katoLCGInducedJIsoC_action (γ : katoTowG n) (G : EtaleAb (katoTowU M)) :
    etaleGalSheafAct (katoTowCover n) γ ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj G) ≫
        (katoLCGInducedJIsoC n M).hom.app G =
      (katoLCGInducedJIsoC n M).hom.app G ≫ (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
        (etaleGalSheafAct (katoTowCoverFull n M) γ G) := by
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  change G.obj.map ((etaleBaseChange (katoFullOpen ℚ M)).map
        ((etaleGalAct (katoTowCover n) γ).app W)).op ≫ G.obj.map ((katoLCGPsi n M).hom.app W).op =
      G.obj.map ((katoLCGPsi n M).hom.app W).op ≫ G.obj.map ((etaleGalAct (katoTowCoverFull n M) γ).app
        ((etaleBaseChange (katoFullOpen ℚ M)).obj W)).op
  rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, katoLCGPsi_act]

/-- **(R3) The global coefficient form on `Y`, concrete version**:
`π_{Y*} π_Y^{-1} (j_* galoisSheaf N) ≅ j_* galoisSheaf (N ⊗ ℤ[G_n])`, natural in `N`. -/
def katoLCGlobalIsoC :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} :=
  NatIso.ofComponents
    (fun N => (katoLCGInducedJIsoC n M).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≪≫
      (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).mapIso
        ((katoGBInducedIsoTower n M).app N))
    (fun {N N'} f => by
      have h1 := (katoLCGInducedJIsoC n M).hom.naturality
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)
      have h2 := congrArg (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
        ((katoGBInducedIsoTower n M).hom.naturality f)
      simp only [Functor.map_comp] at h2
      dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 ⊢
      simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [reassoc_of% h1, h2, Category.assoc])

theorem katoLCGlobalIsoC_hom_app (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoLCGlobalIsoC n M).hom.app N =
      (katoLCGInducedJIsoC n M).hom.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
          ((katoGBInducedIsoTower n M).hom.app N) :=
  rfl

/-- **(R3) The global coefficient form is `G_n`-equivariant**: the action of `γ ∈ G_n` on
`π_{Y*} π_Y^{-1} (j_* galoisSheaf N)` corresponds to `j_* galoisSheaf` of the translation by `γ`
on `N ⊗ ℤ[G_n]`. -/
theorem katoLCGlobalIsoC_action (γ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCover n) γ ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫ (katoLCGlobalIsoC n M).hom.app N =
      (katoLCGlobalIsoC n M).hom.app N ≫ (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) γ).app N)) := by
  rw [katoLCGlobalIsoC_hom_app, ← Category.assoc, katoLCGInducedJIsoC_action, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, katoGBCTower_action n M γ N]

end Concrete

end ZInQ.Manuscript.RC.KatoSupport
