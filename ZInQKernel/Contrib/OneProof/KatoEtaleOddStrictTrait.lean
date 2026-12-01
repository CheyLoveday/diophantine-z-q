import ZInQKernel.Contrib.OneProof.KatoEtaleOddTrait
import ZInQKernel.Contrib.OneProof.StrictHenselizationDVR

/-! The punctured strict henselian trait at a deleted odd place.

At an original deleted odd prime `v`, the strict henselization `R^{sh}` of the local ring
`R = 𝓞_K_v` is a DVR with uniformizer the image of a uniformizer of `R`. Its generic point is
exactly its fiber product with the full-support open `Spec 𝓞_K[1/(2M)]` over
`Spec 𝓞_K[1/2]`, and its map to the dyadic open factors through the local trait at `v`. -/

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

/-- The strict henselization at the deleted odd place `v`, formed with the field `Ω` over the
residue field (a separable closure in the intended use). -/
abbrev katoOddPlaceStrict := StrictHenselization (katoOddPlaceLocalRing K v) Ω

/-- The ring of integers acts on the strict henselization through the local ring at `v`. -/
noncomputable instance katoOddPlaceStrict.instAlgebra : Algebra (𝓞 K) (katoOddPlaceStrict K v Ω) :=
  ((algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω)).comp
    (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v))).toAlgebra

instance katoOddPlaceStrict.instIsScalarTower :
    IsScalarTower (𝓞 K) (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem katoOddPlaceStrict_two_isUnit :
    IsUnit (algebraMap (𝓞 K) (katoOddPlaceStrict K v Ω) 2) :=
  ((StrictHenselization.algebraMap_ne_zero_and_isUnit_iff (O := 𝓞 K) (K := Ω) 2).2).mpr
    (katoOddPlace_two_isUnit K v)

theorem katoOddPlaceStrict_modulus_ne_zero :
    algebraMap (𝓞 K) (katoOddPlaceStrict K v Ω) ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0 :=
  ((StrictHenselization.algebraMap_ne_zero_and_isUnit_iff (O := 𝓞 K) (K := Ω) _).1).mpr
    (katoOddPlace_modulus_ne_zero K v)

theorem katoOddPlaceStrict_modulus_not_isUnit :
    ¬ IsUnit (algebraMap (𝓞 K) (katoOddPlaceStrict K v Ω) ((2 : 𝓞 K) * (M : 𝓞 K))) :=
  fun h => katoOddPlace_modulus_not_isUnit K v
    (((StrictHenselization.algebraMap_ne_zero_and_isUnit_iff (O := 𝓞 K) (K := Ω) _).2).mp h)

/-- The punctured strict henselian trait at `v` is exactly the fiber product of
`Spec R^{sh}` with the full-support open over the dyadic open. -/
theorem katoOddPlaceStrict_isPullback :
    IsPullback
      (katoTraitGenericToFull K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)))))
      (katoFullOpen K M) (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v Ω)) :=
  katoTrait_isPullback K _ (katoOddPlaceStrict_two_isUnit K v Ω)
    (katoOddPlaceStrict_modulus_ne_zero K v Ω) (katoOddPlaceStrict_modulus_not_isUnit K v Ω)

/-- The strict henselian trait maps to the dyadic open through the local trait at `v`. -/
theorem katoOddPlaceStrict_toDyadic_eq :
    katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v Ω) =
      Spec.map (CommRingCat.ofHom (algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω))) ≫
        katoTraitToDyadic K (katoOddPlace_two_isUnit K v) := by
  rw [katoTraitToDyadic, katoTraitToDyadic, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 K))
  ext a
  simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    IsLocalization.Away.lift_eq]
  rfl

end ZInQ.Manuscript.RC.KatoSupport
