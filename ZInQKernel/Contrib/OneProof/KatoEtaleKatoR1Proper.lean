import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalR1

/-! # R1 from the sheaf identity on `Spec ℚ₂`

Notation as in `KatoEtaleKatoLocalR1`.

* `katoR1_right_eq_gen`: the right normal form, for an arbitrary map `h` out of
  `RΓ(Spec ℚ₂, E^{-1}((Res_ι N) ⊗ ℤ[G_n]))`: `katoGPLocResT` is `katoGPDerivedLoc` followed by
  `RΓ(Spec ℚ₂, -)` of `katoGPSheafIso` and of `Res_ι (N ⊗ ℤ[G_n]) = (Res_ι N) ⊗ ℤ[G_n]`.
* `katoR1_of_sheaf`: R1 (agreement of the Shapiro-route local restriction with `katoGPLocResT`
  up to the translation by `τ`) follows from the corresponding identity of sheaf maps on `Spec ℚ₂`;
  `katoR1_of_sheaf_exists`: the existential form. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

universe u v

/-- Re-association with an equation for the first factor (abstract form). -/
theorem katoR1_assoc_gen {C : Type u} [Category.{v} C] {A B D E W : C} (L : A ⟶ D) (d : A ⟶ B)
    (s : B ⟶ D) (hL : L = d ≫ s) (c : D ⟶ E) (h : E ⟶ W) :
    (L ≫ c) ≫ h = d ≫ s ≫ c ≫ h := by
  rw [hL, Category.assoc, Category.assoc]

/-- `katoLCCoeffFun.map f` is `RΓ(Spec ℚ₂, -)` of `E^{-1} f` in degree zero. -/
theorem katoR1_coeffFun_map {X Y : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (f : X ⟶ Y) :
    katoLCCoeffFun.map f = (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map f))) :=
  rfl

/-- A sheaf map into `E^{-1} X` followed by a coefficient map, in degree zero. -/
theorem katoR1_sheaf_coeff {A : EtaleAb (Spec (CommRingCat.of ℚ_[2]))}
    {X Y : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : A ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj X) (f : X ⟶ Y) :
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a)) ≫ katoLCCoeffFun.map f =
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          (a ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map f))) ≫
        𝟙 (katoLCCoeffFun.obj Y) := by
  refine Eq.trans ?_ (Category.comp_id _).symm
  rw [etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- A sheaf map into `E^{-1} X` followed by two coefficient maps, in degree zero. -/
theorem katoR1_sheaf_coeff₂ {A : EtaleAb (Spec (CommRingCat.of ℚ_[2]))}
    {X Y Z : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : A ⟶ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          (a ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map f ≫
            (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map g))) ≫
        𝟙 (katoLCCoeffFun.obj Z) =
      (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a)) ≫
        katoLCCoeffFun.map f ≫ katoLCCoeffFun.map g := by
  refine Eq.trans (Category.comp_id _) ?_
  rw [etaleSheafInDegreeZeroMap_comp, etaleSheafInDegreeZeroMap_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- `katoGPLocRes` followed by an arbitrary map, through `katoGPDerivedLoc`. -/
theorem katoR1_gpLocRes_comp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    {W : DerivedCategory.Plus AddCommGrpCat.{0}}
    (c : katoLCCoeffFun.obj (katoLCResDecomp.obj N) ⟶ W) :
    katoGPLocRes M N ≫ c =
      katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ ((katoGPSheafIso M).hom.app N))) ≫
        c :=
  (congrArg (fun k => k ≫ c) (katoKLGPLocRes_eq M N)).trans (Category.assoc _ _ _)

/-- `katoGPLocResT` unfolded. -/
theorem katoR1_locResT_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoGPLocResT M n N =
      katoGPLocRes M ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N) :=
  rfl

/-- **The right normal form**, for an arbitrary map `h` out of
`RΓ(Spec ℚ₂, E^{-1}((Res_ι N) ⊗ ℤ[G_n]))`. -/
theorem katoR1_right_eq_gen (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    {W : DerivedCategory.Plus AddCommGrpCat.{0}}
    (h : katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
      (katoLCResDecomp.obj N)) ⟶ W) :
    katoGPLocResT M n N ≫ h =
      katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))) ≫
        katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N) ≫ h :=
  Eq.trans (congrArg (fun k => k ≫ h) (katoR1_locResT_eq M n N))
    (Eq.trans (Category.assoc _ _ _)
      (katoR1_gpLocRes_comp M ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)
        (katoLCCoeffFun.map ((katoLCResTensorIso n).inv.app N) ≫ h)))

/-- **R1 from the sheaf identity.** If the sheaf map `katoKLR1Left` followed by `katoGPIso ⊗ ℤ[G_n]`
agrees on `Spec ℚ₂` with `katoGPSheafIso`, `Res_ι (N ⊗ ℤ[G_n]) = (Res_ι N) ⊗ ℤ[G_n]` and the
translation by `τ`, then the Shapiro-route local restriction agrees with `katoGPLocResT` up to
the translation by `τ`. -/
theorem katoR1_of_sheaf (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (τ : katoTowG n)
    (hS : katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
      (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
            (katoLCResDecomp.obj N))) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
      katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
      katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
        ((katoGPIso M).hom.app N)) =
    katoGPLocResT M n N ≫ katoLCCoeffFun.map
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
        (katoLCResDecomp.obj N)) :=
  (katoKLR1_left_eq M n N).trans
    ((congrArg (fun k => katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M)
          AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
            ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫ k)
        (katoR1_sheaf_coeff (katoKLR1Left M n N)
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
            ((katoGPIso M).hom.app N)))).trans
      ((congrArg (fun k => katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M)
            AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
              ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫
            (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
              (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ k)) ≫
            𝟙 (katoLCCoeffFun.obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj
              (katoLCResDecomp.obj N)))) hS).trans
        ((congrArg (fun k => katoGPDerivedLoc ((etaleDirectImage (katoFullOpen ℚ M)
              AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
                ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))) ≫ k)
            (katoR1_sheaf_coeff₂
              ((katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))
              ((katoLCResTensorIso n).inv.app N)
              ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
                (katoLCResDecomp.obj N)))).trans
          (katoR1_right_eq_gen M n N (katoLCCoeffFun.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)))).symm)))

/-- **R1 from the sheaf identity, existential form.** -/
theorem katoR1_of_sheaf_exists (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (hS : ∃ τ : katoTowG n,
      katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
        (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N))) :
    ∃ τ : katoTowG n,
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
          (etaleSheafInDegreeZeroMap katoTowY ((katoLCGlobalIso n M).inv.app N))) ≫
        katoLCLocalRes n ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        katoLCCoeffFun.map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map
          ((katoGPIso M).hom.app N)) =
      katoGPLocResT M n N ≫ katoLCCoeffFun.map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
          (katoLCResDecomp.obj N)) :=
  hS.imp fun τ h => katoR1_of_sheaf M n N τ h

end ZInQ.Manuscript.RC.KatoSupport
