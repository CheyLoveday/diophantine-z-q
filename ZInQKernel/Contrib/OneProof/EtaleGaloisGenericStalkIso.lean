import ZInQKernel.Contrib.OneProof.EtaleGaloisExactE
import ZInQKernel.Contrib.OneProof.KatoEtaleGenericCounit

/-! # The generic stalk of `F_N` is the inflation of `N`

`U = Spec 𝓞_ℚ[1/(2M)]` (`katoTowU M`) with generic point `η = katoGTEtaQ M` (the spectrum of the
lift `𝓞_ℚ[1/(2M)] → ℚ`). For a discrete `G_S`-module `N`, `F_N = η_* Ñ` with `Ñ` the sheaf on
`Spec ℚ` of the inflation of `N`, and the generic stalk is `η^*` followed by the equivalence of
sheaves on `Spec ℚ` with discrete Galois modules. The counit `η^* η_* ⟶ 𝟭` is an isomorphism
(`etaleGenericCounit_isIso`, for a domain and its fraction field), so

  `genericStalk F_N ≅ inflation N` (`k16GenericStalkIso`).

The ring `𝓞_ℚ[1/(2M)]` is given the `ℚ`-algebra structure of the lift; it is a domain with
fraction field `ℚ` (`katoGTEtaQ_counit_isIso`). -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.EtaleFieldGalois

/-- The counit of the étale inverse-image/direct-image adjunction along the generic point
`katoGTEtaQ M` is an isomorphism. -/
theorem katoGTEtaQ_counit_isIso (M : ℕ) [NeZero M]
    (G : Sheaf (Spec (CommRingCat.of ℚ)).smallEtaleTopology AddCommGrpCat.{0}) :
    IsIso ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app G) := by
  let _ : Algebra (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ :=
    (IsLocalization.Away.lift ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))
      (k16_isUnit_twoM ℚ M (NeZero.ne M))).toAlgebra
  have : IsScalarTower (𝓞 ℚ) (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq _ _ x).symm
  have : IsDomain (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) := katoCycIsDomainBaseFull M
  have : IsFractionRing (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) _ ℚ
  exact ZInQ.Contrib.EtaleGenericStalk.etaleGenericCounit_isIso
    (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) ℚ G

/-- **The generic stalk of `F_N`.** For every discrete `G_S`-module `N`, the generic stalk of
`F_N = k16SModuleSheaf M N` is isomorphic to the inflation of `N` to `Gal(ℚ̄/ℚ)`. -/
def k16GenericStalkIso (M : ℕ) [NeZero M] (N : DiscreteModCat (GS (k16S M))) :
    (genericStalk (katoGTEtaQ M) katoGTOmega).obj ((k16SModuleSheaf M).obj N) ≅
      (k16Infl M).obj N :=
  (etaleSheafEquiv ℚ katoGTOmega).functor.mapIso
      (@asIso _ _ _ _ ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((k16Infl M).obj N)))
        (katoGTEtaQ_counit_isIso M
          ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((k16Infl M).obj N)))) ≪≫
    (etaleSheafEquiv ℚ katoGTOmega).counitIso.app ((k16Infl M).obj N)

/-- The generic stalk identification, as the datum `M = F_η̄` of the printed leaf. -/
theorem k16GenericStalk_nonempty (M : ℕ) [NeZero M] (N : DiscreteModCat (GS (k16S M))) :
    Nonempty ((genericStalk (katoGTEtaQ M) katoGTOmega).obj ((k16SModuleSheaf M).obj N) ≅
      (k16Infl M).obj N) :=
  ⟨k16GenericStalkIso M N⟩

end ZInQ.Contrib.EtaleGaloisComparison
