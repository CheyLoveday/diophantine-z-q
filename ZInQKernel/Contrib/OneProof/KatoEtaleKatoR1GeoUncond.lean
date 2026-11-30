import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1GeoR1
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Final

/-! # Kato's geometric restriction, unconditionally

Notation as in `KatoEtaleKatoR1Geo` and `KatoEtaleKatoR1GeoR1`. With the uniform translation
`katoR1Tau n` of R1 (`katoR1_R1_tau`):

* `katoR1GeoHyp_tau`: `katoR1GeoHyp` holds for the translation `(katoKOC n)⁻¹ * katoR1Tau n`;
* `katoR1Geo_eq_tau`: Kato's restriction on his levels is the level map `katoR1LevelHom` followed by
  the natural action of `((katoKOC n)⁻¹ * katoR1Tau n)⁻¹`;
* `katoR1LevelHom_eq_tau`, `katoR1LocGen_geo_tau`: conversely the level map, hence `katoR1LocGen`, is
  Kato's restriction followed by the natural action of `(katoKOC n)⁻¹ * katoR1Tau n`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

/-- The natural actions of `σ⁻¹` and `σ` on Kato's local level are inverse to each other. -/
theorem katoR1GU_actK_inv (q n : ℕ) (σ : katoTowG n)
    (B : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLActK q n σ⁻¹ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) = 𝟙 _ := by
  rw [← cancel_mono (katoKLPsiIso q n B).hom, Category.assoc, katoKLPsiIso_action,
    ← Category.assoc, katoKLPsiIso_action, Category.assoc, ← Functor.map_comp,
    ← NatTrans.comp_app, ← galCoindTensorTranslate_mul, inv_inv, mul_inv_cancel,
    galCoindTensorTranslate_one, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

variable (M : ℕ) [NeZero M] (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))

/-- **`katoR1GeoHyp`, unconditionally**, for the translation `(katoKOC n)⁻¹ * katoR1Tau n`. -/
theorem katoR1GeoHyp_tau : katoR1GeoHyp M q A (fun n => (katoKOC n)⁻¹ * katoR1Tau n) :=
  katoR1GeoHyp_of_R1 M q A katoR1Tau (fun n N => katoR1_R1_tau M n N)

/-- **Kato's restriction is the level map followed by the natural action of
`((katoKOC n)⁻¹ * katoR1Tau n)⁻¹`.** -/
theorem katoR1Geo_eq_tau (n m : ℕ) :
    katoR1GeoLevelHom M q A n m = katoR1LevelHom M q A n m ≫
      katoKLActK q n ((katoKOC n)⁻¹ * katoR1Tau n)⁻¹
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) :=
  katoR1Geo_eq_of_hyp M q A _ (katoR1GeoHyp_tau M q A) n m

/-- **The level map is Kato's restriction followed by the natural action of
`(katoKOC n)⁻¹ * katoR1Tau n`.** -/
theorem katoR1LevelHom_eq_tau (n m : ℕ) :
    katoR1LevelHom M q A n m = katoR1GeoLevelHom M q A n m ≫
      katoKLActK q n ((katoKOC n)⁻¹ * katoR1Tau n)
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) := by
  rw [katoR1Geo_eq_tau, Category.assoc, katoR1GU_actK_inv, Category.comp_id]

variable {A} (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **`katoR1LocGen` through Kato's restriction**: on every level, `katoR1LocGen` is Kato's
restriction along `Spec L'_n ⟶ Y_n` followed by the natural action of
`(katoKOC n)⁻¹ * katoR1Tau n`. -/
theorem katoR1LocGen_geo_tau (x : katoNAHMod M q t hA) (n m : ℕ) :
    ((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 n m =
      (katoKLActK q n ((katoKOC n)⁻¹ * katoR1Tau n)
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m))).hom
        ((katoR1GeoLevelHom M q A n m).hom ((x : katoKOH M q A t).1 n m)) := by
  rw [katoR1LocGen_apply, katoR1Level, katoR1LevelHom_eq_tau]
  rfl

end ZInQ.Manuscript.RC.KatoSupport
