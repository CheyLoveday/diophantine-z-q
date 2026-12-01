import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Local
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1GermIso

/-! # Values of the right side of the R1 sheaf identity

Notation as in `KatoEtaleGenericPointAt2` and `KatoEtaleLocalCoefficientGlobal`:
`Y = Spec ℤ[1/2]`, `U = Spec ℤ[1/(2M)]`, `j : U ⟶ Y`, `η : Spec ℚ ⟶ U`, `g : Spec ℚ₂ ⟶ Y`,
`π : Y_n ⟶ Y`, `π_U : U_n ⟶ U`, `G_n = katoTowG n`, `σ_y = surjInv y` for `y ∈ G_n`.

* `katoR1SR_sheafIso_app`: components of `katoGPSheafIso`; `katoR1SR_unit_apply`: values of the
  unit of the field-package equivalence are germs.
* `katoR1SR_jIso_app`: on sections over `W`, `katoLCGInducedJIso` is restriction along the
  canonical isomorphism `katoLCGPsi : (W ×_Y U) ×_U U_n ≅ (W ×_Y Y_n) ×_Y U`.
* `katoR1SR_global`: the value at a point `p` and at `y ∈ G_n` of a section `b` of
  `j_* galoisSheaf (N ⊗ ℤ[G_n])` is `σ_y⁻¹ • b''(v)`, `b''` the image of `b` under the inverse
  of `katoLCGlobalIso`, `v` the point `katoGBCIndPt p σ_y` transported along `katoLCGPsi`.
* `katoR1SR_lhs`: by the germ formula `katoR1GP_germ`, the left side of `katoR1S_right` is the
  value `b(u)(τ x)` of `b` itself.
* `katoR1S_right`: values of the right side.

The section computations are proved for variables in place of the isomorphisms involved
(`katoR1SR_jIsoG_app`, `katoR1SR_globalI`) and instantiated once. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Field

universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- Values of the unit of the field-package equivalence: germs. -/
theorem katoR1SR_unit_apply (P : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (V : (Spec (.of K)).Etale) (s : P.obj.obj (op V)) (w : Fib K Ω V) :
    (((((etaleSheafEquiv K Ω).unitIso.hom.app P).hom.app (op V)).hom s :
      (galAction K Ω).equivariantMaps ((etaleSheafEquiv K Ω).functor.obj P).obj V).1 w) =
      ((point K Ω).toPresheafFiber V w P.obj).hom s := by
  rw [katoR1_unit_eq]
  rfl

end Field

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- `katoGPSheafIso` on components: the unit of the field-package equivalence followed by
`E₂^{-1}` of `katoGPIso`. -/
theorem katoR1SR_sheafIso_app (N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGPSheafIso M).hom.app N' =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.hom.app ((etaleInverseImage katoGPg).obj
        ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N'))) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoGPIso M).hom.app N') := by
  simp only [katoGPSheafIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.rightUnitor_inv_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.id_comp, Functor.map_comp]
  congr 1

section GenericJ

/-- Sections of a `katoLCGInducedJIso`-shaped isomorphism, generic in the schemes. -/
theorem katoR1SR_jIsoG_app {Y Yn U Un : Scheme.{0}}
    (π : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0} (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Yn Y) [Etale π] (j : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0} (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) U Y) (πU : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0} (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Un U) [Etale πU] (jn : @Quiver.Hom Scheme.{0} (@CategoryStruct.toQuiver Scheme.{0} (@Category.toCategoryStruct Scheme.{0} Scheme.instCategory)) Un Yn)
    (hsq : jn ≫ π = πU ≫ j)
    (E : etaleBaseChange jn ⋙ etalePostcompose πU ≅ etalePostcompose π ⋙ etaleBaseChange j)
    (BC : etaleDirectImage j AddCommGrpCat.{0} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{0} ≅
      etaleOrdinaryRestriction πU AddCommGrpCat.{0} ⋙ etaleDirectImage jn AddCommGrpCat.{0})
    (G : Sheaf U.smallEtaleTopology AddCommGrpCat.{0})
    (hBC : ∀ V : Yn.Etale, (BC.hom.app G).hom.app (op V) = G.obj.map (E.hom.app V).op)
    (JI : etaleDirectImage j AddCommGrpCat.{0} ⋙ etaleOrdinaryRestriction π AddCommGrpCat.{0} ⋙
          etaleDirectImage π AddCommGrpCat.{0} ≅
      (etaleOrdinaryRestriction πU AddCommGrpCat.{0} ⋙ etaleDirectImage πU AddCommGrpCat.{0}) ⋙
        etaleDirectImage j AddCommGrpCat.{0})
    (hJ : JI = (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight BC _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (etaleDirectImageComp jn π AddCommGrpCat.{0} ≪≫
        katoGTDirectImageCongr hsq ≪≫ (etaleDirectImageComp πU j AddCommGrpCat.{0}).symm) ≪≫
      (Functor.associator _ _ _).symm)
    (Psi : etaleBaseChange j ⋙ etaleBaseChange πU ⋙ etalePostcompose πU ≅
      etaleBaseChange π ⋙ etalePostcompose π ⋙ etaleBaseChange j)
    (W : Y.Etale)
    (hPsi : Psi.hom.app W =
      (etalePostcompose πU).map ((etaleBaseChangeComp πU j).inv.app W) ≫
        (etalePostcompose πU).map ((katoGBCBCCongr hsq.symm).hom.app W) ≫
        (etalePostcompose πU).map ((etaleBaseChangeComp jn π).hom.app W) ≫
        E.hom.app ((etaleBaseChange π).obj W)) :
    (JI.hom.app G).hom.app (op W) = G.obj.map (Psi.hom.app W).op := by
  subst hJ
  rw [hPsi]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
    ObjectProperty.FullSubcategory.comp_hom]
  rw [katoGBC_directImageCongr_app, katoGBC_directImageComp_hom_app,
    katoGBC_directImageComp_inv_app, op_comp, op_comp, op_comp, G.obj.map_comp,
    G.obj.map_comp, G.obj.map_comp, katoGBCCongr_eq]
  change (BC.hom.app G).hom.app (op ((etaleBaseChange π).obj W)) ≫ _ = _
  rw [hBC]
  rfl

end GenericJ

/-- On sections, `katoLCGBaseChange` is restriction along `katoLCGE`. -/
theorem katoR1SR_baseChange_app (G : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0})
    (V : (katoTowYn n).Etale) :
    ((katoLCGBaseChange n M).hom.app G).hom.app (op V) =
      G.obj.map ((katoLCGE n M).hom.app V).op := by
  change (𝟙 _ ≫ G.obj.map ((katoLCGE n M).hom.app V).op) ≫ (G.obj.map (𝟙 _).op ≫ 𝟙 _) = _
  rw [op_id, G.obj.map_id, Category.id_comp, Category.id_comp, Category.comp_id]

/-- On sections over `W`, `katoLCGInducedJIso` is restriction along `katoLCGPsi`. -/
theorem katoR1SR_jIso_app (G : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0})
    (W : katoTowY.Etale) :
    ((katoLCGInducedJIso n M).hom.app G).hom.app (op W) =
      G.obj.map ((katoLCGPsi n M).hom.app W).op :=
  katoR1SR_jIsoG_app (katoTowPi n) (katoFullOpen ℚ M) (katoTowPiU n M) (katoFullOpen (Kn n) M)
    (katoCyc_hsq n M) (katoLCGE n M) (katoLCGBaseChange n M) G (katoR1SR_baseChange_app M n G)
    (katoLCGInducedJIso n M) rfl (katoLCGPsi n M) W
    ((katoLCGPsi_hom_app n M W).trans (katoLCGPsiApp_hom n M W))

theorem katoR1SR_tower_apply (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (V' : (katoTowU M).Etale)
    (s : ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj N).obj.obj (op V'))
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V')) (x : katoTowG n) :
    (((((katoGBInducedIsoTower n M).hom.app N).hom.app (op V')).hom s :
      (galAction ℚ katoGTOmega).equivariantMaps
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj _).1 p) x =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) x)⁻¹).asHom.hom
        ((s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1
          (katoGBCIndPt n M V' p (Function.surjInv (katoGBQ_surjective n) x))) := by
  rw [← katoGBCInducedIsoTower_eq]
  exact katoGBCInducedIsoTower_apply n M N V' s p x

/-- Values of the inverse of a `katoLCGlobalIso`-shaped isomorphism, generic in the
isomorphisms `JI`, `T`, `GI` and `Psi`. -/
theorem katoR1SR_globalI (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (JI : etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}) ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
    (T : galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega)
    (GI : galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙ etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0} ⋙
        etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0})
    (hGI : GI = Functor.isoWhiskerLeft _ JI ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫ T) _ ≪≫
      Functor.associator _ _ _)
    (Psi : katoLCGPhi2 n M ≅ katoLCGPhi1 n M)
    (hJ : ∀ G : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0},
      (JI.hom.app G).hom.app (op W) = G.obj.map (Psi.hom.app W).op)
    (hT : ∀ (s : ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj N).obj.obj (op ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W)))
      (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))) (x : katoTowG n),
      ((((T.hom.app N).hom.app (op ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).hom s :
        (galAction ℚ katoGTOmega).equivariantMaps
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj _).1 p) x =
        (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) x)⁻¹).asHom.hom
          ((s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1
            (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) p (Function.surjInv (katoGBQ_surjective n) x))))
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W))
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W)))
    (y : katoTowG n) :
    ((b : (galAction ℚ katoGTOmega).equivariantMaps ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj
        ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).1 p) y =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) y)⁻¹).asHom.hom
        ((((GI.inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))))).1 ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map (Psi.hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) p (Function.surjInv (katoGBQ_surjective n) y)))) := by
  have hbc := congrArg (fun f : (galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
      galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj N ⟶
      (galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
      galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj N =>
        (f.hom.app (op W)).hom b) (GI.inv_hom_id_app N)
  change ((GI.hom.app N).hom.app (op W)).hom (((GI.inv.app N).hom.app (op W)).hom b) = b at hbc
  generalize ((GI.inv.app N).hom.app (op W)).hom b = c at hbc ⊢
  subst hbc
  subst hGI
  change (((((T.hom.app N).hom.app (op ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).hom
      (((JI.hom.app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom.app (op W)).hom c)) :
        (galAction ℚ katoGTOmega).equivariantMaps
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj _).1 p) y = _
  refine (hT _ p y).trans ?_
  have h2 := congrArg (fun f => AddCommGrpCat.Hom.hom f c)
    (hJ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))
  exact congrArg (fun z => (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) y)⁻¹).asHom.hom
    ((z : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1
      (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) p (Function.surjInv (katoGBQ_surjective n) y)))) h2

/-- **Values of the inverse of `katoLCGlobalIso`.** For a section `b` of
`j_* galoisSheaf (N ⊗ ℤ[G_n])` over `W`, a `ℚ̄`-point `p` of `(W ×_Y U) ×_U Spec ℚ` and `y ∈ G_n`:
`b(p)(y) = σ_y⁻¹ • b''(v)`, `b''` the image of `b` under the inverse of `katoLCGlobalIso`,
`v` the point `katoGBCIndPt p σ_y` transported along `katoLCGPsi`. -/
theorem katoR1SR_global (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W))
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W)))
    (y : katoTowG n) :
    ((b : (galAction ℚ katoGTOmega).equivariantMaps ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj
        ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).1 p) y =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) y)⁻¹).asHom.hom
        (((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))))).1 ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) p (Function.surjInv (katoGBQ_surjective n) y)))) :=
  katoR1SR_globalI M n N W (katoLCGInducedJIso n M) (katoGBInducedIsoTower n M)
    (katoLCGlobalIso n M) rfl (katoLCGPsi n M) (fun G => katoR1SR_jIso_app M n G W)
    (fun s p x => katoR1SR_tower_apply M n N _ s p x) b p y

/-- The left-hand side of `katoR1S_right` is a value of the section `b` itself. -/
theorem katoR1SR_lhs (τ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    ((((((katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)))).hom.app (op ((etaleBaseChange katoGPg).obj W))).hom ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b) :
        (galAction ℚ_[2] katoLCOmega2).equivariantMaps ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCResDecomp.obj N)).obj ((etaleBaseChange katoGPg).obj W)).1 w) x =
      ((b : (galAction ℚ katoGTOmega).equivariantMaps ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj
        ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W))).1
        ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w)))) (τ * x) := by
  have hu := katoR1SR_unit_apply (K := ℚ_[2]) (Ω := katoLCOmega2)
    ((etaleInverseImage katoGPg).obj ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))) ((etaleBaseChange katoGPg).obj W)
    ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b) w
  have hg := katoR1GP_germ M ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) W b w
  rw [katoR1SR_sheafIso_app]
  exact (congrArg (fun t => (((katoGPIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)).hom.hom.hom t) (τ * x)) hu).trans
    (congrArg (fun f => f (τ * x)) hg)

/-- Values of the right side. -/
theorem katoR1S_right (τ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (W : katoTowY.Etale)
    (b : ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))).obj.obj (op W))
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n) :
    ((((((katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)))).hom.app (op ((etaleBaseChange katoGPg).obj W))).hom ((((etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))).hom.app (op W)).hom b) :
        (galAction ℚ_[2] katoLCOmega2).equivariantMaps ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCResDecomp.obj N)).obj ((etaleBaseChange katoGPg).obj W)).1 w) x =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹).asHom.hom
        (((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))))).1 ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x))))) :=
  (katoR1SR_lhs M n τ N W b w x).trans (katoR1SR_global M n N W b _ (τ * x))

end ZInQ.Manuscript.RC.KatoSupport
