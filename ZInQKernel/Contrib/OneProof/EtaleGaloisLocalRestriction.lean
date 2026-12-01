import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2Lim
import ZInQKernel.Contrib.OneProof.KatoEtaleLerayDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisEquivariance
import ZInQKernel.Contrib.OneProof.KatoEtaleLocalSquare
import ZInQKernel.Contrib.OneProof.KatoK16HqUSheafH

/-! # The restriction `R_U` to the `ℚ₂`-point of `U` and its compatibility with the K16 global map

Notation: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`, `j : U ⟶ Y`, `η : Spec ℚ ⟶ U` the generic point,
`ε : Spec ℚ₂ ⟶ Spec ℚ`, `g : Spec ℚ₂ ⟶ Y` (`katoGPg`) and `g_U = η ∘ ε : Spec ℚ₂ ⟶ U` (`katoRUg`).
The square `𝟙 ≫ g = g_U ≫ j` is a pullback (`katoRU_isPullback`, as `j` is a monomorphism).

* `katoRUBeta : g^* j_* ⟶ g_U^*`: the sheaf-level base change around this square, followed by
  `(𝟙)_* = 𝟭`.
* `katoRU M q : katoK16HqU ℚ M q ⟶ katoRUTerm M q`: `R_U : H^q(U, F) → H^q(Spec ℚ₂, g_U^* F)`, the
  restriction of derived sections along `g_U` (`etaleLocalSquareHom₂`), natural in `F`; on `Sheaf.H`,
  `katoRUSheafH` (through `katoK16HqU_equiv_sheafH`), with `katoRUSheafH_natural`.
* `katoRU_core` and its degree-`q` form `etaleGaloisRU_globalNat`:
  `R_U ∘ (H^q(Y, j_* F) → H^q(U, F)) = H^q(β) ∘ katoGPLocResNat`, i.e. restriction to `U` and then to
  `Spec ℚ₂` is the local restriction at `2` on `Y` followed by `β`.

Proof of the core identity: Leray–restriction compatibility (`etaleLerayRestriction_app`) for the
square, naturality of restriction on the localization arrow, Leray for `𝟙` (`etaleGEqIdLeray`), and
derived base change on a sheaf in degree zero (`etaleFBC_derivedBaseChange_degreeZero`); the
remaining degree-zero identity is `katoRU_idComplex`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (M : ℕ) [NeZero M]

/-- `g_U = η ∘ ε : Spec ℚ₂ ⟶ U`. -/
abbrev katoRUg : Spec (CommRingCat.of ℚ_[2]) ⟶ katoTowU M :=
  katoGPEps ≫ katoGTEtaQ M

theorem katoRU_sq : 𝟙 _ ≫ katoGPg = katoRUg M ≫ katoFullOpen ℚ M := by
  rw [Category.id_comp, katoGP_g_eq, Category.assoc, katoGP_etaQ_comp]

theorem katoRU_isPullback :
    IsPullback (katoRUg M) (𝟙 _) (katoFullOpen ℚ M) katoGPg :=
  IsPullback.of_vert_isIso_mono ⟨(katoRU_sq M).symm⟩

/-- `β : g^* j_* ⟶ g_U^*`: base change around `g = g_U ≫ j`, then `(𝟙)_* = 𝟭`. -/
def katoRUBeta :
    etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙ etaleInverseImage katoGPg ⟶
      etaleInverseImage (katoRUg M) :=
  etaleBaseChangeMap (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M) (katoRU_isPullback M).w.symm ≫
    Functor.whiskerLeft (etaleInverseImage (katoRUg M)) (etaleGEqIdDirectImage (Spec (CommRingCat.of ℚ_[2])))

/-- `(𝟙)_*(G[0]) ⟶ G[0]` is the identification in degree zero. -/
theorem katoRU_idComplex (G : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    (etaleDirectImageDegreeZeroIso (𝟙 (Spec (CommRingCat.of ℚ_[2]))) G).inv ≫
        etaleGEqIdComplex (Spec (CommRingCat.of ℚ_[2])) (etaleSheafInDegreeZero (Spec (CommRingCat.of ℚ_[2])) G) =
      etaleSheafInDegreeZeroMap (Spec (CommRingCat.of ℚ_[2])) ((etaleGEqIdDirectImage (Spec (CommRingCat.of ℚ_[2]))).app G) := by
  apply (CochainComplex.Plus.fullyFaithfulι _).map_injective
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    simp only [etaleDirectImageDegreeZeroIso, etaleSheafInDegreeZeroMap, ObjectProperty.ι_map,
      ObjectProperty.FullSubcategory.comp_hom, HomologicalComplex.comp_f, etaleGEqIdComplex,
      ObjectProperty.homMk_hom, Functor.mapCochainComplexSingleFunctor]
    erw [etaleFBC_preimageIso_inv_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      HomologicalComplex.single_map_f_self]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((etaleGEqIdDirectImage (Spec (CommRingCat.of ℚ_[2]))).naturality _))
  · apply IsZero.eq_of_tgt
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn


/-- The degree-zero part of the core identity, in `D⁺(Spec ℚ₂)`. -/
theorem katoRU_inner (F : EtaleAb (katoTowU M)) :
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        ((etaleInverseImage katoGPg).rightDerivedFunctorPlus.map (etaleLocalizationArrow (katoFullOpen ℚ M) F) ≫
          (etaleDerivedBaseChange (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M) (katoRU_isPullback M).w.symm).app
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ≫
          (etaleDirectImage (𝟙 (Spec (CommRingCat.of ℚ_[2]))) AddCommGrpCat.{0}).rightDerivedFunctorPlus.map
            (etaleFBCInverseImageDegreeZero (katoRUg M) F).hom) ≫
      (etaleLeray (𝟙 (Spec (CommRingCat.of ℚ_[2])))).hom.app (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero _ ((etaleInverseImage (katoRUg M)).obj F))) =
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      ((etaleFBCInverseImageDegreeZero katoGPg
          ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj F)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoRUBeta M).app F))) := by
  have hDZ := etaleFBC_derivedBaseChange_degreeZero (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M)
    (katoRU_isPullback M) F
  have hC := etaleGEqIdLeray (X := (Spec (CommRingCat.of ℚ_[2])))
    (etaleSheafInDegreeZero _ ((etaleInverseImage (katoRUg M)).obj F))
  have hI := katoRU_idComplex ((etaleInverseImage (katoRUg M)).obj F)
  have hDZ' : (etaleInverseImage katoGPg).rightDerivedFunctorPlus.map (etaleLocalizationArrow (katoFullOpen ℚ M) F) ≫
          (etaleDerivedBaseChange (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M) (katoRU_isPullback M).w.symm).app
            (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ≫
          (etaleDirectImage (𝟙 (Spec (CommRingCat.of ℚ_[2]))) AddCommGrpCat.{0}).rightDerivedFunctorPlus.map
            (etaleFBCInverseImageDegreeZero (katoRUg M) F).hom =
        (etaleFBCInverseImageDegreeZero katoGPg ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj F)).hom ≫
          DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((etaleBaseChangeMap (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M) (katoRU_isPullback M).w.symm).app F)) ≫
          DerivedCategory.Plus.Q.map
            (etaleDirectImageDegreeZeroIso (𝟙 (Spec (CommRingCat.of ℚ_[2]))) ((etaleInverseImage (katoRUg M)).obj F)).inv ≫
          (etaleDirectImage (𝟙 (Spec (CommRingCat.of ℚ_[2]))) AddCommGrpCat.{0}).rightDerivedFunctorPlusUnit.app
            (etaleSheafInDegreeZero _ ((etaleInverseImage (katoRUg M)).obj F)) := by
    rw [← hDZ, etaleLocalizationArrow, etaleDirectImageToDerived]
    exact (congrArg (· ≫ _) ((etaleInverseImage katoGPg).rightDerivedFunctorPlus.map_comp _ _)).trans
      (Category.assoc _ _ _)
  rw [hDZ']
  simp only [Functor.map_comp, Category.assoc]
  rw [hC, katoRUBeta, NatTrans.comp_app, Functor.whiskerLeft_app, etaleSheafInDegreeZeroMap_comp,
    ← hI]
  simp only [Functor.map_comp]

theorem katoRU_localSquareHom₂ (F : EtaleAb (katoTowU M)) :
    etaleLocalSquareHom₂ (katoRUg M) F =
      (etaleDerivedPullbackSections (katoRUg M)).app
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map (etaleFBCInverseImageDegreeZero (katoRUg M) F).hom :=
  rfl

/-- **The core identity of the local restriction**: `RΓ(Y, j_* F) → RΓ(U, F) → RΓ(Spec ℚ₂, g_U^* F)`
is the restriction along `g` followed by `β : g^* j_* F ⟶ g_U^* F`. -/
theorem katoRU_core (F : EtaleAb (katoTowU M)) :
    etaleK16GlobalArrow (katoFullOpen ℚ M) F ≫ etaleLocalSquareHom₂ (katoRUg M) F =
      katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj F) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoRUBeta M).app F))) := by
  have hL := etaleLerayRestriction_app (katoFullOpen ℚ M) katoGPg (𝟙 _) (katoRUg M) (katoRU_isPullback M).w.symm
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F))
  have hP := etaleDerivedPullbackSections_naturality katoGPg (etaleLocalizationArrow (katoFullOpen ℚ M) F)
  have hN := (etaleLeray (𝟙 (Spec (CommRingCat.of ℚ_[2])))).hom.naturality (etaleFBCInverseImageDegreeZero (katoRUg M) F).hom
  have hIn := katoRU_inner M F
  rw [katoRU_localSquareHom₂, etaleK16GlobalArrow, katoGPDerivedLoc, Category.assoc,
    ← Functor.map_comp, ← hIn, ← hL]
  simp only [Functor.comp_map] at hN
  dsimp only [Functor.comp_obj, etaleDerivedDirectImage, etaleDerivedInverseImage] at hN hP ⊢
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% hP, ← hN]
  simp only [Functor.map_comp, Category.assoc]

/-- Naturality of the derived restriction along `g_U`. -/
theorem katoRU_localSquareHom₂_naturality {F F' : EtaleAb (katoTowU M)} (a : F ⟶ F') :
    (etaleGamma (katoTowU M)).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a)) ≫
        etaleLocalSquareHom₂ (katoRUg M) F' =
      etaleLocalSquareHom₂ (katoRUg M) F ≫ (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((etaleInverseImage (katoRUg M)).map a))) := by
  have h1 := etaleDerivedPullbackSections_naturality (katoRUg M)
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a))
  have h2 := etaleFBCInverseImageDegreeZero_naturality (katoRUg M) a
  rw [katoRU_localSquareHom₂, katoRU_localSquareHom₂, reassoc_of% h1, ← Functor.map_comp, h2,
    Functor.map_comp, Category.assoc]

/-- `F ↦ H^q(Spec ℚ₂, g_U^* F)`. -/
abbrev katoRUTerm (q : ℕ) : EtaleAb (katoTowU M) ⥤ AddCommGrpCat.{0} :=
  etaleInverseImage (katoRUg M) ⋙ etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ))

/-- **`R_U`**: restriction `H^q(U, F) → H^q(Spec ℚ₂, g_U^* F)` along `g_U = η ∘ ε`, natural in `F`. -/
def katoRU (q : ℕ) : katoK16HqU ℚ M q ⟶ katoRUTerm M q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoRUg M) F))
  naturality {F F'} a := by
    have h := congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map φ))
      (katoRU_localSquareHom₂_naturality M a)
    simp only [Functor.map_comp] at h
    exact h

/-- **`etaleGaloisRU_globalNat` (β-form)**: `R_U ∘ (H^q(Y, j_* F) → H^q(U, F))` is the local
restriction at `2` on `Y` followed by `H^q(β)`, `β : g^* j_* F ⟶ g_U^* F`. -/
theorem etaleGaloisRU_globalNat (q : ℕ) (F : EtaleAb (katoTowU M)) :
    (katoK16GlobalNatQ ℚ M q).app F ≫ (katoRU M q).app F =
      (katoGPLocResNat M q).app F ≫ (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map
        ((etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoRUBeta M).app F))))) := by
  have h := congrArg (fun φ => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map φ)) (katoRU_core M F)
  simp only [Functor.map_comp] at h
  exact h

/-- `R_U` on `Sheaf.H`, through `katoK16HqU_equiv_sheafH`. -/
def katoRUSheafH (q : ℕ) (F : EtaleAb (katoTowU M)) :
    Sheaf.H F q →+ Sheaf.H ((etaleInverseImage (katoRUg M)).obj F) q :=
  (etaleHqEquivSheafH (Spec (CommRingCat.of ℚ_[2])) q ((etaleInverseImage (katoRUg M)).obj F)).toAddMonoidHom.comp
    (((katoRU M q).app F).hom.comp (katoK16HqU_equiv_sheafH M q F).symm.toAddMonoidHom)

theorem katoRUSheafH_apply (q : ℕ) (F : EtaleAb (katoTowU M)) (x : (katoK16HqU ℚ M q).obj F) :
    katoRUSheafH M q F (katoK16HqU_equiv_sheafH M q F x) =
      etaleHqEquivSheafH (Spec (CommRingCat.of ℚ_[2])) q _ (((katoRU M q).app F).hom x) :=
  congrArg (fun z => etaleHqEquivSheafH (Spec (CommRingCat.of ℚ_[2])) q _ (((katoRU M q).app F).hom z))
    ((katoK16HqU_equiv_sheafH M q F).symm_apply_apply x)

/-- Naturality of `R_U` on `Sheaf.H`. -/
theorem katoRUSheafH_natural (q : ℕ) {F F' : EtaleAb (katoTowU M)} (a : F ⟶ F') (y : Sheaf.H F q) :
    katoRUSheafH M q F' (Sheaf.H.map a q y) =
      Sheaf.H.map ((etaleInverseImage (katoRUg M)).map a) q (katoRUSheafH M q F y) := by
  obtain ⟨x, rfl⟩ := (katoK16HqU_equiv_sheafH M q F).surjective y
  rw [← katoK16HqU_equiv_sheafH_natural, katoRUSheafH_apply, katoRUSheafH_apply]
  refine Eq.trans ?_ (etaleHqEquivSheafH_natural _ q ((etaleInverseImage (katoRUg M)).map a) _)
  exact congrArg _ (ConcreteCategory.congr_hom ((katoRU M q).naturality a) x)

end ZInQ.Manuscript.RC.KatoSupport
