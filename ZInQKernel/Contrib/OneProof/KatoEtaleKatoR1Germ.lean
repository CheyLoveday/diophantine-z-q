import ZInQKernel.Contrib.OneProof.KatoEtaleGenericPointAt2
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Base

/-! # Germs under the generic-point comparison at the `ℚ₂`-point

Notation as in `KatoEtaleGenericPointAt2`: `Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`, `j : U ⟶ Y`,
`η : Spec ℚ ⟶ U`, `η_Y = η ≫ j`, `g : Spec ℚ₂ ⟶ Y`, `ε : Spec ℚ₂ ⟶ Spec ℚ`, `g = ε ≫ η_Y`.

* `katoR1GP_globalStep_unit`: the adjoint of `katoGPGlobalStep : g^* j_* η_* ≅ ε^*` is `η_{Y*}` of
  the unit of `ε` (after `j_* η_* ≅ η_{Y*}` and `η_{Y*} ε_* ≅ g_*`).
* `katoR1GPPt`: the `ℚ̄`-point of `W ×_Y U ×_U Spec ℚ` attached to an `Ω₂`-point of `W ×_Y Spec ℚ₂`.
* `katoR1GP_germ` **(germ formula for `katoGPIso`)**: for a section `a` of `j_* Ñ` over an étale
  `Y`-scheme `W` and an `Ω₂`-point `w` of `W ×_Y Spec ℚ₂`, the stalk map of `katoGPIso` sends the
  germ at `w` of the unit image of `a` to `a(katoR1GPPt w)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleGenericStalk

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable katoLCPadicAlgebraR

variable (M : ℕ) [NeZero M]

theorem katoR1GP_inverseComp_eq : katoGPInverseComp =
    eqToIso (congrArg etaleInverseImage katoGP_g_eq) ≪≫
      (etaleInverseImageComp katoGPEps katoGPEtaY).symm :=
  rfl

theorem katoR1GP_inverseComp_app (P : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    katoGPInverseComp.hom.app P =
      (eqToIso (congrArg etaleInverseImage katoGP_g_eq)).hom.app P ≫
        (etaleInverseImageComp katoGPEps katoGPEtaY).inv.app P := by
  rw [katoR1GP_inverseComp_eq]
  rfl

theorem katoR1GP_genericCounit_eq :
    katoGPGenericCounit.hom = (etaleInverseImageAdjunction katoGPEtaY).counit :=
  rfl

theorem katoR1GP_globalStep_eq : katoGPGlobalStep M =
    (Functor.associator (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0})
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}) (etaleInverseImage katoGPg)).symm ≪≫
      Functor.isoWhiskerRight (katoGPDirectComp M) (etaleInverseImage katoGPg) ≪≫
      Functor.isoWhiskerLeft (etaleDirectImage katoGPEtaY AddCommGrpCat.{0}) katoGPInverseComp ≪≫
      (Functor.associator (etaleDirectImage katoGPEtaY AddCommGrpCat.{0})
        (etaleInverseImage katoGPEtaY) (etaleInverseImage katoGPEps)).symm ≪≫
      Functor.isoWhiskerRight katoGPGenericCounit (etaleInverseImage katoGPEps) ≪≫
      Functor.leftUnitor (etaleInverseImage katoGPEps) :=
  rfl

theorem katoR1GP_globalStep_app
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :
    (katoGPGlobalStep M).hom.app G =
      (etaleInverseImage katoGPg).map ((katoGPDirectComp M).hom.app G) ≫
        katoGPInverseComp.hom.app ((etaleDirectImage katoGPEtaY AddCommGrpCat.{0}).obj G) ≫
        (etaleInverseImage katoGPEps).map ((etaleInverseImageAdjunction katoGPEtaY).counit.app G) := by
  rw [katoR1GP_globalStep_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_hom_app, Category.id_comp,
    katoR1GP_genericCounit_eq]
  congr 2

/-- **The adjoint of `katoGPGlobalStep`.** -/
theorem katoR1GP_globalStep_unit
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M)
        AddCommGrpCat.{0}).obj ((etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0}).obj G)) ≫
      (etaleDirectImage katoGPg AddCommGrpCat.{0}).map ((katoGPGlobalStep M).hom.app G) =
    (katoGPDirectComp M).hom.app G ≫
      (etaleDirectImage katoGPEtaY AddCommGrpCat.{0}).map
        ((etaleInverseImageAdjunction katoGPEps).unit.app G) ≫
      (etaleDirectImageComp katoGPEps katoGPEtaY AddCommGrpCat.{0}).hom.app
        ((etaleInverseImage katoGPEps).obj G) ≫
      (eqToIso (congrArg (fun k => etaleDirectImage k AddCommGrpCat.{0}) katoGP_g_eq)).inv.app
        ((etaleInverseImage katoGPEps).obj G) := by
  rw [katoR1GP_globalStep_app]
  refine (katoR1_unit_nat_comp (etaleInverseImageAdjunction katoGPg) _ _).trans ?_
  refine congrArg (fun k => (katoGPDirectComp M).hom.app G ≫ k) ?_
  rw [katoR1GP_inverseComp_app, Category.assoc]
  exact katoR1_unit_counit katoGPEtaY katoGPEps katoGPg katoGP_g_eq G

theorem katoR1GP_iso_eq : katoGPIso M =
    Functor.associator (etaleSheafEquiv ℚ katoGTOmega).inverse
        (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0})
        (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
          etaleInverseImage katoGPg ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor) ≪≫
      Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse
        (Functor.isoWhiskerLeft (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0})
            (Functor.associator (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
              (etaleInverseImage katoGPg) (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor).symm ≪≫
          (Functor.associator (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0})
            (etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙ etaleInverseImage katoGPg)
            (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor).symm ≪≫
          Functor.isoWhiskerRight (katoGPGlobalStep M) (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor) ≪≫
      katoGPFieldIso :=
  rfl

theorem katoR1GP_iso_app (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGPIso M).hom.app N =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map
          ((katoGPGlobalStep M).hom.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N)) ≫
        katoGPFieldIso.hom.app N := by
  rw [katoR1GP_iso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]
  congr 1

theorem katoR1GP_fieldIso_eq : katoGPFieldIso =
    Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse katoGPStalkIso.symm ≪≫
      (Functor.associator (etaleSheafEquiv ℚ katoGTOmega).inverse
        (etaleSheafEquiv ℚ katoGTOmega).functor katoLCResDecomp).symm ≪≫
      Functor.isoWhiskerRight (etaleSheafEquiv ℚ katoGTOmega).counitIso katoLCResDecomp ≪≫
      Functor.leftUnitor katoLCResDecomp :=
  rfl

theorem katoR1GP_fieldIso_app (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoGPFieldIso.hom.app N =
      katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj N) ≫
        katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app N) := by
  rw [katoR1GP_fieldIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.leftUnitor_hom_app,
    Category.id_comp]
  congr 2

theorem katoR1GP_directComp_eq :
    katoGPDirectComp M = etaleDirectImageComp (katoGTEtaQ M) (katoFullOpen ℚ M) AddCommGrpCat.{0} ≪≫
      eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) (katoGP_etaQ_comp M)) :=
  rfl

/-- `j_* η_* ≅ η_{Y*}` on sections over `W`: restriction along
`W ×_Y Spec ℚ ⟶ (W ×_Y U) ×_U Spec ℚ`. -/
theorem katoR1GP_directComp_app
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) (W : katoTowY.Etale) :
    ((katoGPDirectComp M).hom.app G).hom.app (op W) =
      G.obj.map (katoR1BCCongr (katoGP_etaQ_comp M) W ≫
        (etaleBaseChangeComp (katoGTEtaQ M) (katoFullOpen ℚ M)).hom.app W).op := by
  rw [katoR1GP_directComp_eq]
  exact katoR1_compCongr_app (katoGTEtaQ M) (katoFullOpen ℚ M) _ (katoGP_etaQ_comp M) G W

theorem katoR1GP_directComp_split
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :
    (katoGPDirectComp M).hom.app G =
      (etaleDirectImageComp (katoGTEtaQ M) (katoFullOpen ℚ M) AddCommGrpCat.{0}).hom.app G ≫
        (eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0})
          (katoGP_etaQ_comp M))).hom.app G :=
  (congrArg (fun e => e.hom.app G) (katoR1GP_directComp_eq M)).trans
    (NatTrans.comp_app (etaleDirectImageComp (katoGTEtaQ M) (katoFullOpen ℚ M) AddCommGrpCat.{0}).hom
      (eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) (katoGP_etaQ_comp M))).hom G)

end ZInQ.Manuscript.RC.KatoSupport
