import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Loc
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalR1

/-! # Kato's restriction along `Spec L'_n ⟶ Y_n` and the coefficient-form level map

Notation as in `KatoEtaleKatoR1Loc`. `g'_n = katoR1gn n : Spec L'_n ⟶ Y_n` is the base change of
`g : Spec ℚ₂ ⟶ Y` along `π_n : Y_n ⟶ Y` (`katoLCPadic_isPullback`).

* `katoR1GeoSheaf M n N`: `g'^* j_{n*} π_n^{-1} Ñ ⟶ ε_n^{-1} (Res_ι N)~`, composed of the base change
  `π_Y^{-1} j_* ≅ j_{n*} π_U^{-1}` (`katoLCGBaseChange`), `g'^* π^{-1} ⟶ ε^{-1} g^*`
  (`etaleFBCInverseImageMap`) and `g^* j_* Ñ ≅ (Res_ι N)~` (`katoGPSheafIso`).
* `katoR1GeoLevelHom M q A n m`: **Kato's restriction on his levels**,
  `H^q(Y_n, j_{n*} π_n^{-1} Ã_m) ⟶ H^q(Spec L'_n, ε_n^{-1} B̃_m)`: restriction of derived sections
  along `g'_n` (`etaleDerivedPullbackSections`), then `katoR1GeoSheaf`.
* `katoR1GeoHyp M q A τ` (the levelwise identity R1, as a hypothesis): under `katoKOPsiIso` and
  `katoKLPsiIso`, Kato's restriction is `katoR1LocT` followed by the translation by `τ n`.
* `katoR1Geo_eq_of_hyp`: under it, Kato's restriction is the level map `katoR1LevelHom` followed by
  the natural action of `(τ n)⁻¹`; `katoR1Geo_eq_of_hyp_one`, `katoR1LocGen_geo`: for `τ = 1`,
  Kato's restriction is `katoR1LevelHom`, so `katoR1LocGen` is induced by Kato's restriction. -/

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

section Geo

variable (M : ℕ) [NeZero M]

/-- `g'_n : Spec L'_n ⟶ Y_n`, the base change of `g : Spec ℚ₂ ⟶ Y` along `π_n`. -/
abbrev katoR1gn (n : ℕ) :=
  (katoLCThetaIso n).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap
    (Localization.Away (2 : 𝓞 (Kn n))) (katoLCPadicA n)))

/-- The coefficient sheaf `j_{n*} π_n^{-1} Ñ` of Kato's level, on `Y_n`. -/
abbrev katoR1GeoG (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  (etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0}).obj
    ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj ((katoKOSheaf M).obj N))

/-- **The sheaf part of Kato's restriction**: `g'^* j_{n*} π_n^{-1} Ñ ⟶ ε_n^{-1} (Res_ι N)~`. -/
def katoR1GeoSheaf (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleInverseImage (katoR1gn n)).obj (katoR1GeoG M n N) ⟶
      (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N)) :=
  (etaleInverseImage (katoR1gn n)).map ((katoLCGBaseChange n M).inv.app ((katoKOSheaf M).obj N)) ≫
    (etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
      (katoLCPadic_isPullback n)).app
        ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((katoKOSheaf M).obj N)) ≫
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((katoGPSheafIso M).hom.app N)

/-- **Kato's restriction in derived form**: restriction of derived sections along `g'_n`, then
`katoR1GeoSheaf`. -/
def katoR1GeoDer (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero (katoTowYn n) (katoR1GeoG M n N))) ⟶
      (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
            ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj N))))) :=
  (etaleDerivedPullbackSections (katoR1gn n)).app _ ≫
    (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.map
      ((etaleFBCInverseImageDegreeZero (katoR1gn n) (katoR1GeoG M n N)).hom ≫
        DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoR1GeoSheaf M n N)))

variable (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))

/-- **Kato's restriction on his levels**:
`H^q(Y_n, j_{n*} π_n^{-1} Ã_m) ⟶ H^q(Spec L'_n, ε_n^{-1} B̃_m)`. -/
def katoR1GeoLevelHom (n m : ℕ) : katoKOLevel M q A n m ⟶ katoKLLevel q (katoR1B A) n m :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoR1GeoDer M n (A m)))

/-- **The levelwise identity R1, as a hypothesis**: under `katoKOPsiIso` and `katoKLPsiIso`, Kato's
restriction is the coefficient-form local restriction `katoR1LocT` followed by the translation by
`τ n`. -/
def katoR1GeoHyp (τ : ∀ n, katoTowG n) : Prop :=
  ∀ n m, katoR1GeoLevelHom M q A n m ≫ (katoKLPsiIso q n (katoR1B A m)).hom =
    (katoKOPsiIso M q n (A m)).hom ≫ katoR1LocT M q n (A m) ≫
      (katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (τ n)).app
        (katoR1B A m))

/-- **Under R1, Kato's restriction is the level map followed by the natural action of
`(τ n)⁻¹`.** -/
theorem katoR1Geo_eq_of_hyp (τ : ∀ n, katoTowG n) (h : katoR1GeoHyp M q A τ) (n m : ℕ) :
    katoR1GeoLevelHom M q A n m = katoR1LevelHom M q A n m ≫
      katoKLActK q n (τ n)⁻¹ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) := by
  rw [← cancel_mono (katoKLPsiIso q n (katoR1B A m)).hom, h n m, Category.assoc,
    katoKLPsiIso_action, inv_inv, katoR1LevelHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The natural action of `1` is the identity. -/
theorem katoR1_actK_one (n : ℕ) (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLActK q n 1 F = 𝟙 _ := by
  rw [katoKLActK, inv_one, etaleGalSheafAct_one, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id]

/-- **Under R1 with `τ = 1`, Kato's restriction is the level map `katoR1LevelHom`.** -/
theorem katoR1Geo_eq_of_hyp_one (h : katoR1GeoHyp M q A (fun _ => 1)) (n m : ℕ) :
    katoR1GeoLevelHom M q A n m = katoR1LevelHom M q A n m := by
  rw [katoR1Geo_eq_of_hyp M q A _ h n m, inv_one, katoR1_actK_one, Category.comp_id]

variable {A} (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **Under R1 with `τ = 1`, `katoR1LocGen` is induced by Kato's restriction** along
`Spec L'_n ⟶ Y_n` on every level. -/
theorem katoR1LocGen_geo (h : katoR1GeoHyp M q A (fun _ => 1)) (x : katoNAHMod M q t hA)
    (n m : ℕ) :
    ((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 n m =
      (katoR1GeoLevelHom M q A n m).hom ((x : katoKOH M q A t).1 n m) := by
  rw [katoR1Geo_eq_of_hyp_one M q A h n m]
  rfl

end Geo

end ZInQ.Manuscript.RC.KatoSupport
