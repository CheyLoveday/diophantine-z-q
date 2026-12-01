import ZInQKernel.Contrib.OneProof.EtaleGaloisLocBeta
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocRUPrime

/-! # `KatoRUBetaThetaAgree`: the base change `β` followed by `θ_X` is the tree's sheaf isomorphism

`betaThetaAgree_generic` is stated over arbitrary `U`, `Y` (`η : Spec ℚ ⟶ U`, `j : U ⟶ Y`,
`g : Spec ℚ₂ ⟶ Y`, `η_Y : Spec ℚ ⟶ Y`) with every ingredient of the target (`β`, the counits, `Ψ`,
`θ_X`, `j_* η_* ≅ η_{Y*}`, `g^* ≅ ε^* η_Y^*`, the global step, `katoGPIso`, `katoGPSheafIso`) as a
variable together with its defining equation at the level of isomorphisms / natural transformations.
The proof substitutes these equations, computes components generically and uses `betaS0` and the
naturality of the unit of `E₂`. In `katoRUBetaThetaAgree_proof` the defining equations of the
concrete ingredients hold by `rfl` at the isomorphism level (the counits: by unfolding), so no
component-level composite is compared across different spellings of the same scheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois KatoGaloisCoinduction

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ

/-- Generic form of `KatoRUBetaThetaAgree` (see the module docstring). -/
theorem betaThetaAgree_generic {U Y : Scheme.{0}} (η : Spec (CommRingCat.of ℚ) ⟶ U) (j : U ⟶ Y)
    (g : Spec (CommRingCat.of ℚ_[2]) ⟶ Y) (ηY : Spec (CommRingCat.of ℚ) ⟶ Y)
    (hY : η ≫ j = ηY) (hg : g = katoGPEps ≫ ηY) (hsq : 𝟙 _ ≫ g = (katoGPEps ≫ η) ≫ j)
    (β : etaleDirectImage j AddCommGrpCat.{0} ⋙ etaleInverseImage g ⟶ etaleInverseImage (katoGPEps ≫ η))
    (hβ : β = etaleBaseChangeMap j g (𝟙 _) (katoGPEps ≫ η) hsq ≫
      Functor.whiskerLeft (etaleInverseImage (katoGPEps ≫ η)) (etaleGEqIdDirectImage (Spec (CommRingCat.of ℚ_[2]))))
    (LC : etaleDirectImage η AddCommGrpCat.{0} ⋙ etaleInverseImage η ≅
      𝟭 (Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}))
    (hLC : LC.hom = (etaleInverseImageAdjunction η).counit)
    (Psi : galoisSheaf η katoGTOmega ⋙ etaleInverseImage (katoGPEps ≫ η) ⋙
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅ galCoindRes katoLCIota katoLCIota_continuous)
    (hPsi : Psi = Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse
        (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
            (etaleInverseImageComp katoGPEps η).symm _ ≪≫ Functor.associator _ _ _) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight LC _ ≪≫ Functor.leftUnitor _) ≪≫
      katoGPFieldIso)
    (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (θ : (etaleInverseImage (katoGPEps ≫ η)).obj ((galoisSheaf η katoGTOmega).obj X) ≅
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoLCResDecomp.obj X))
    (hθ : θ = (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app _ ≪≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.mapIso (Psi.app X))
    (DC : etaleDirectImage η AddCommGrpCat.{0} ⋙ etaleDirectImage j AddCommGrpCat.{0} ≅
      etaleDirectImage ηY AddCommGrpCat.{0})
    (hDC : DC = etaleDirectImageComp _ _ _ ≪≫
      eqToIso (congrArg (fun f => etaleDirectImage f AddCommGrpCat.{0}) hY))
    (IC : etaleInverseImage g ≅ etaleInverseImage ηY ⋙ etaleInverseImage katoGPEps)
    (hIC : IC = eqToIso (congrArg etaleInverseImage hg) ≪≫ (etaleInverseImageComp katoGPEps ηY).symm)
    (CN : etaleDirectImage ηY AddCommGrpCat.{0} ⋙ etaleInverseImage ηY ≅
      𝟭 (Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}))
    (hCN : CN.hom = (etaleInverseImageAdjunction ηY).counit)
    (GS : etaleDirectImage η AddCommGrpCat.{0} ⋙ etaleDirectImage j AddCommGrpCat.{0} ⋙
      etaleInverseImage g ≅ etaleInverseImage katoGPEps)
    (hGS : GS = (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight DC _ ≪≫
      Functor.isoWhiskerLeft _ IC ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight CN _ ≪≫ Functor.leftUnitor _)
    (KI : galoisSheaf η katoGTOmega ⋙ etaleDirectImage j AddCommGrpCat.{0} ⋙
        etaleInverseImage g ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor ≅
      galCoindRes katoLCIota katoLCIota_continuous)
    (hKI : KI = Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (etaleSheafEquiv ℚ katoGTOmega).inverse
        (Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight GS _) ≪≫
      katoGPFieldIso)
    (SI : galoisSheaf η katoGTOmega ⋙ etaleDirectImage j AddCommGrpCat.{0} ⋙
        etaleInverseImage g ≅ katoLCResDecomp ⋙ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse)
    (hSI : SI = (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫ KI) _) :
    β.app ((galoisSheaf η katoGTOmega).obj X) ≫ θ.hom = SI.hom.app X := by
  have key : β.app ((galoisSheaf η katoGTOmega).obj X) ≫
      (etaleInverseImageComp katoGPEps η).inv.app ((galoisSheaf η katoGTOmega).obj X) ≫
      (etaleInverseImage katoGPEps).map (LC.hom.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj X)) =
      GS.hom.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj X) := by
    subst hGS hDC hIC hβ hY hg
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.comp_id, eqToIso_refl, Iso.refl_hom, Functor.id_obj,
      Functor.comp_obj, Category.assoc, hLC, hCN]
    exact betaS0 katoGPEps η j _
  subst hSI hKI hθ hPsi
  unfold galoisSheaf at key ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_inv_app, Iso.app_hom, Functor.mapIso_hom,
    Category.id_comp, Category.comp_id, Functor.id_obj, Functor.comp_obj, Functor.comp_map,
    Category.assoc]
  rw [← key]
  simp only [Functor.map_comp, Category.assoc]
  have hn : ∀ {Z : Sheaf (Spec (CommRingCat.of ℚ_[2])).smallEtaleTopology AddCommGrpCat.{0}} (h : _ ⟶ Z),
      β.app ((etaleDirectImage η AddCommGrpCat.{0}).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj X)) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.app _ ≫ h =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.app _ ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map
          (β.app ((etaleDirectImage η AddCommGrpCat.{0}).obj
            ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj X)))) ≫ h :=
    fun h => (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.naturality_assoc _ h
  rw [hn]
  rfl

variable (M : ℕ) [NeZero M]

/-- The generic counit at `U` is the counit of `η^* ⊣ η_*`. -/
theorem etaleGaloisLocCounit_hom_eq : (etaleGaloisLocCounit M).hom = (etaleInverseImageAdjunction (katoGTEtaQ M)).counit := by
  unfold etaleGaloisLocCounit ZInQ.Contrib.EtaleGenericStalk.etaleGenericCounitIso
  rfl

/-- The generic counit at `Y` is the counit of `η_Y^* ⊣ η_{Y*}`. -/
theorem katoGPGenericCounit_hom_eq : katoGPGenericCounit.hom = (etaleInverseImageAdjunction katoGPEtaY).counit := by
  unfold katoGPGenericCounit ZInQ.Contrib.EtaleGenericStalk.etaleGenericCounitIso
  rfl

/-- **`KatoRUBetaThetaAgree`** holds for every discrete `Gal(ℚ̄/ℚ)`-module `X`. -/
theorem katoRUBetaThetaAgree_proof (X : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    KatoRUBetaThetaAgree M X :=
  betaThetaAgree_generic (U := katoTowU M) (Y := katoTowY) (katoGTEtaQ M) (katoFullOpen ℚ M) katoGPg katoGPEtaY
    (katoGP_etaQ_comp M) katoGP_g_eq (katoRU_isPullback M).w.symm (katoRUBeta M) rfl
    (etaleGaloisLocCounit M) (etaleGaloisLocCounit_hom_eq M) (etaleGaloisLocPsi M) rfl X (etaleGaloisLocThetaX M X) rfl
    (katoGPDirectComp M) rfl katoGPInverseComp rfl katoGPGenericCounit katoGPGenericCounit_hom_eq
    (katoGPGlobalStep M) rfl (katoGPIso M) rfl (katoGPSheafIso M) rfl

end ZInQ.Contrib.EtaleGaloisComparison
