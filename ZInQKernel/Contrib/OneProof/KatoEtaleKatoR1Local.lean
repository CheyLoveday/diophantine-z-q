import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalR1
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Base

/-! # The left side of R1: base change on units and values of the local coefficient form

Notation as in `KatoEtaleKatoLocalR1`: `π = katoTowPi n : Y_n ⟶ Y`, `g = katoGPg : Spec ℚ₂ ⟶ Y`,
`ε : Spec L'_n ⟶ Spec ℚ₂`. For an abelian sheaf `F` on `Y`:

* `katoR1_unit_eq`: the unit of the field-package equivalence `etaleSheafEquiv K Ω` is the germ map
  `unitApp` (for any field `K` and separable closure `Ω`).
* `katoR1L_localCoeff_apply`: values of the local coefficient isomorphism `katoLCLocalCoeffIso`:
  at a `ℚ₂`-point `p` and `x ∈ G_n`, a section `t` of `ε_* ε^{-1} g^* F` goes to
  `σ_x⁻¹ • [t]_{(σ_x • p, x̄')}` (germ at the induced geometric point of `Spec L'_n`),
  `σ_x = surjInv x`.
* `katoR1L_unit`: the adjoint (under `g^* ⊣ g_*`) of finite base change followed by
  `g'^* π^{-1} ⟶ ε^{-1} g^*` is `π_*` of `π^{-1}` of the unit of `g`, followed by the base change of
  direct images and the composition square (instance of `katoR1_fbc_unit`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Unit

universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- The unit of the field-package equivalence is the germ map `unitApp`. -/
theorem katoR1_unit_eq (Y : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleSheafEquiv K Ω).unitIso.hom.app Y = (galAction K Ω).unitApp Y := by
  apply (etaleSheafEquiv K Ω).functor.map_injective
  refine (Iso.cancel_iso_hom_right _ _ ((etaleSheafEquiv K Ω).counitIso.app _)).1 ?_
  refine (Equivalence.functor_unit_comp _ Y).trans ?_
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact ((galAction K Ω).sheafFiber_map_unitApp_comp_counitHom Y).symm

end Unit

variable (n : ℕ)

theorem katoR1L_localCoeffIso_eq (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    katoLCLocalCoeffIso n F =
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}) ⋙
        (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0})).mapIso
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).unitIso.app ((etaleInverseImage
            (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)) ≪≫
        (katoLCPadicInducedIso n).app (katoLCLocalModule F) :=
  rfl

/-- **Values of the local coefficient isomorphism.** -/
theorem katoR1L_localCoeff_apply (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0})
    (V : (Spec (CommRingCat.of ℚ_[2])).Etale)
    (t : ((etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F))).obj.obj (op V))
    (p : Fib ℚ_[2] katoLCOmega2 V) (x : katoTowG n) :
    (((((katoLCLocalCoeffIso n F).hom.hom.app (op V)).hom t) :
      (galAction ℚ_[2] katoLCOmega2).equivariantMaps
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (katoLCLocalModule F)).obj V).1 p) x =
      ((katoLCLocalModule F).obj.ρ (Function.surjInv (katoLCQ2_surjective n) x)⁻¹).asHom.hom
        (((point ℚ_[2] katoLCOmega2).toPresheafFiber _
          (etaleFRι _ (katoGBCLift (K' := katoLCLn n) V ((galAction ℚ_[2] katoLCOmega2).smul
            (Function.surjInv (katoLCQ2_surjective n) x) p)))
          ((etaleInverseImage (Spec.map (CommRingCat.ofHom
            (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F).obj).hom t) := by
  have hu := katoR1_unit_eq (K := ℚ_[2]) (Ω := katoLCOmega2) ((etaleInverseImage (Spec.map
    (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 ℚ)) ℚ_[2])))).obj F)
  rw [katoR1L_localCoeffIso_eq]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, hu]
  rfl

/-- **Finite base change at `2` on units.** -/
theorem katoR1L_unit (F : Sheaf katoTowY.smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleInverseImageAdjunction katoGPg).unit.app ((etaleDirectImage (katoTowPi n)
        AddCommGrpCat.{0}).obj ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)) ≫
      (etaleDirectImage katoGPg AddCommGrpCat.{0}).map
        ((etaleFBCDirect (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
          (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
            (S := Localization.Away (2 : 𝓞 (Kn n))))
          (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n))).hom.app
            ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F) ≫
          (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
            ((etaleFBCInverseImageMap (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
              (katoLCPadic_isPullback n)).app F)) =
    (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).map
            ((etaleInverseImageAdjunction katoGPg).unit.app F) ≫
          (etaleFBCStar (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
            (katoLCPadic_isPullback n)).hom.app ((etaleInverseImage katoGPg).obj F)) ≫
      (etaleDirectImageSquare (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _
        (katoLCPadic_isPullback n).w.symm).app
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
          ((etaleInverseImage katoGPg).obj F)) :=
  katoR1_fbc_unit (katoTowPi n) katoGPg (katoLCEps ℚ_[2] (katoLCLn n)) _ (katoLCPadic_isPullback n)
    (katoC2ShriekToStar_isIso (R := Localization.Away (2 : 𝓞 ℚ))
      (S := Localization.Away (2 : 𝓞 (Kn n))))
    (katoC2ShriekToStar_isIso (R := ℚ_[2]) (S := katoLCLn n)) F

end ZInQ.Manuscript.RC.KatoSupport
