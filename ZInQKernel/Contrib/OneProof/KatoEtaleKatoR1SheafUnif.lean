import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Sheaf

/-! # The R1 sheaf identity with a translation independent of the coefficients

Notation as in `KatoEtaleKatoR1Sheaf`.

* `katoR1Tau n : G_n`: the inverse of the element `δ ∈ G_n = Gal(K_n/ℚ)` that compares the two
  embeddings `K_n ⟶ Ω₂`, through `ℚ̄` (composed with `δ`) and through `L'_n` (`katoLCKnHom`);
  `katoR1Tau_spec` is this characterising identity.
* `katoR1Tau_rho`: for every `x ∈ G_n`, `ρ_x = ι(σ'_x) σ_{τx}⁻¹` with `τ = katoR1Tau n` carries the
  first embedding to the second.
* `katoR1S_point_of`: the point identity of `katoR1S_point` for any `τ` with this property.
* `katoR1_sheaf_of`: the R1 sheaf identity for any `τ` satisfying the point identity, for every
  coefficient module `N`.
* `katoR1_sheaf_tau`, `katoR1_sheaf_unif` **(uniform R1 sheaf identity)**: one `τ` for all `N`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Tau

variable (n : ℕ)

/-- The translation of the R1 sheaf identity: the inverse of the element of `G_n` comparing the
embeddings `K_n ⟶ ℚ̄ ⟶ Ω₂` and `K_n ⟶ L'_n ⟶ Ω₂`. -/
noncomputable def katoR1Tau : katoTowG n :=
  (Classical.choose (katoR1SP_emb n))⁻¹

/-- **Characterisation of `katoR1Tau`.** -/
theorem katoR1Tau_spec : ∀ y : Kn n,
    algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega ((katoR1Tau n)⁻¹ y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  intro y
  rw [katoR1Tau, inv_inv]
  exact Classical.choose_spec (katoR1SP_emb n) y

/-- The embedding identity for `ρ_x` with the translation `δ⁻¹`, for any comparing `δ`. -/
theorem katoR1T_rho_of (δ : katoTowG n) (hδ : ∀ y : Kn n,
    algebraMap katoGTOmega katoLCOmega2 (algebraMap (Kn n) katoGTOmega (δ y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y)) :
    ∀ (x : katoTowG n) (y : Kn n),
    algebraMap katoGTOmega katoLCOmega2
      ((katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (δ⁻¹ * x))⁻¹) (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  intro x y
  generalize hσdef : Function.surjInv (katoGBQ_surjective n) (δ⁻¹ * x) = σ
  have hσ : katoGBQ n σ = δ⁻¹ * x := hσdef ▸ Function.surjInv_eq (katoGBQ_surjective n) _
  have hs : katoLCQ2 n (Function.surjInv (katoLCQ2_surjective n) x) = x :=
    Function.surjInv_eq (katoLCQ2_surjective n) x
  have h1 : σ⁻¹ (algebraMap (Kn n) katoGTOmega y) =
      algebraMap (Kn n) katoGTOmega ((σ⁻¹).restrictNormal (Kn n) y) :=
    (AlgEquiv.restrictNormal_commutes σ⁻¹ (Kn n) y).symm
  have h1' : (σ⁻¹).restrictNormal (Kn n) = (δ⁻¹ * x)⁻¹ := by
    rw [← hσ, ← map_inv]
    rfl
  have h2 : ∀ z, katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)
      (algebraMap (Kn n) katoGTOmega z) = algebraMap (Kn n) katoGTOmega (x z) := by
    intro z
    have h := (AlgEquiv.restrictNormal_commutes
      (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)) (Kn n) z).symm
    refine h.trans ?_
    change algebraMap (Kn n) katoGTOmega
      (katoGBQ n (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x)) z) = _
    rw [katoLCQ2_eq_comp, hs]
  have h3 : x * (δ⁻¹ * x)⁻¹ = δ := by
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [AlgEquiv.mul_apply, h1, h1', h2, ← AlgEquiv.mul_apply, h3]
  exact hδ y


/-- The embedding identity for `ρ_x` with `τ = katoR1Tau n`. -/
theorem katoR1Tau_rho : ∀ (x : katoTowG n) (y : Kn n),
    algebraMap katoGTOmega katoLCOmega2
      ((katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (katoR1Tau n * x))⁻¹) (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) :=
  katoR1T_rho_of n (Classical.choose (katoR1SP_emb n)) (Classical.choose_spec (katoR1SP_emb n))

end Tau

section Point

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- The point identity of `katoR1S_point` for a given `τ` with the embedding identity. -/
theorem katoR1S_point_of (τ : katoTowG n) (hτ : ∀ (x : katoTowG n) (y : Kn n),
    algebraMap katoGTOmega katoLCOmega2
      ((katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) (algebraMap (Kn n) katoGTOmega y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y)) :
    ∀ (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n),
    ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))))))) =
      (galAction ℚ katoGTOmega).smul (X := Opposite.unop ((@etaleBaseChange (Spec (@CommRingCat.of ℚ (@Field.toCommRing ℚ Rat.instField))) (katoTowU M) (katoGTEtaQ M)).op.obj ((etaleBaseChange (katoFullOpen ℚ M)).op.obj ((etalePostcompose (katoTowPi n)).op.obj ((etaleBaseChange (katoTowPi n)).op.obj (op W)))))) (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x)))) :=
  fun W w x => katoR1SP_pt_ext (Y := katoTowY) (U := katoTowU M) (Yn := katoTowYn n)
    (katoFullOpen ℚ M) (katoGTEtaQ M) (katoTowPi n) W _ _
    ((katoR1SP_left_fst M n W w x).trans (katoR1SP_rightPt_fst M n τ W w x).symm)
    ((katoR1SP_left_snd M n W w x).trans (katoR1SP_rightPt_snd M n τ W w x (hτ x)).symm)

/-- **The R1 sheaf identity for a given translation** satisfying the point identity. -/
theorem katoR1_sheaf_of (τ : katoTowG n) (hτ : ∀ (W : katoTowY.Etale)
    (w : Fib ℚ_[2] katoLCOmega2 ((etaleBaseChange katoGPg).obj W)) (x : katoTowG n),
    ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W))) ((point ℚ_[2] katoLCOmega2).fiber.map
          ((etalePostcompose (katoLCEps ℚ_[2] (katoLCLn n))).map
              ((etaleBaseChangeSquareIso (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
                (katoLCPadic_isPullback n).w.symm).hom.app W) ≫
            (etaleR1BaseChangePostcomposeIso katoGPg (katoTowPi n) (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n).flip).hom.app ((etaleBaseChange (katoTowPi n)).obj W))
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) ((etaleBaseChange katoGPg).obj W)
            ((galAction ℚ_[2] katoLCOmega2).smul (Function.surjInv (katoLCQ2_surjective n) x) w))))))) =
      (galAction ℚ katoGTOmega).smul (X := Opposite.unop ((@etaleBaseChange (Spec (@CommRingCat.of ℚ (@Field.toCommRing ℚ Rat.instField))) (katoTowU M) (katoGTEtaQ M)).op.obj ((etaleBaseChange (katoFullOpen ℚ M)).op.obj ((etalePostcompose (katoTowPi n)).op.obj ((etaleBaseChange (katoTowPi n)).op.obj (op W)))))) (katoLCIota (Function.surjInv (katoLCQ2_surjective n) x) *
        (Function.surjInv (katoGBQ_surjective n) (τ * x))⁻¹) ((point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map ((katoLCGPsi n M).hom.app W))
        (katoGBCIndPt n M ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj W) ((point ℚ katoGTOmega).fiber.map
        (@katoR1BCCongr (Spec (CommRingCat.of ℚ)) katoTowY
            (@CategoryStruct.comp Scheme.{0} _ (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY
              (katoGTEtaQ M) (katoFullOpen ℚ M)) katoGPEtaY (katoGP_etaQ_comp M) (W) ≫
          (@etaleBaseChangeComp (Spec (CommRingCat.of ℚ)) (katoTowU M) katoTowY (katoGTEtaQ M)
            (katoFullOpen ℚ M)).hom.app (W))
        (katoGPFibIso'.inv.app ((etaleBaseChange katoGPEtaY).obj (W))
          ((point ℚ_[2] katoLCOmega2).fiber.map
            (katoR1BCCongr katoGP_g_eq.symm (W) ≫
              (etaleBaseChangeComp katoGPEps katoGPEtaY).hom.app (W)) w))) (Function.surjInv (katoGBQ_surjective n) (τ * x)))))
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
      katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
        (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)) := by
  refine katoR1S_ext katoGPg _ _ _ _ (fun W b w => funext fun x => ?_)
  refine (katoR1S_left M n N W b w x).trans ?_
  refine Eq.trans ?_ (katoR1S_right M n τ N W b w x).symm
  rw [hτ W w x]
  refine katoR1S_equiv N.obj _
    (fun σ t => Subtype.prop (((((katoLCGlobalIso n M).inv.app N).hom.app (op W)).hom b :
        (galAction ℚ katoGTOmega).equivariantMaps N.obj
          ((etaleBaseChange (katoGTEtaQ M)).obj ((@etaleBaseChange (katoTowU M) katoTowY (katoFullOpen ℚ M)).obj ((etalePostcompose (katoTowPi n)).obj ((etaleBaseChange (katoTowPi n)).obj W)))))) σ t) _ _ _ _ ?_
  rw [map_inv, inv_mul_cancel_left]


/-- **The R1 sheaf identity with the translation `katoR1Tau n`.** -/
theorem katoR1_sheaf_tau (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
      katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
        (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (katoR1Tau n)).app
              (katoLCResDecomp.obj N)) :=
  katoR1_sheaf_of M n (katoR1Tau n) (katoR1S_point_of M n (katoR1Tau n) (katoR1Tau_rho n)) N

/-- **Uniform R1 sheaf identity**: one translation for all coefficient modules. -/
theorem katoR1_sheaf_unif : ∃ τ : katoTowG n, ∀ N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega),
      katoKLR1Left M n N ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map ((katoGPIso M).hom.app N)) =
        (katoGPSheafIso M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoLCResTensorIso n).inv.app N) ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map
            ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) τ).app
              (katoLCResDecomp.obj N)) :=
  ⟨katoR1Tau n, katoR1_sheaf_tau M n⟩

end Point

end ZInQ.Manuscript.RC.KatoSupport
