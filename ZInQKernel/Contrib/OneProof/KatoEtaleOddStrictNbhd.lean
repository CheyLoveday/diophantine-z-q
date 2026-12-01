import ZInQKernel.Contrib.OneProof.KatoEtaleStrictLocalize
import ZInQKernel.Contrib.OneProof.KatoEtaleOddStrictTrait

/-! The étale neighbourhoods of a geometric point over a deleted odd place.

Let `X = Spec 𝓞_K[1/2]`, `v` an original deleted odd prime, `R = 𝓞_{K,v}` and `Ω` a field over
`R` (a separable closure of `κ(v)` in the intended use). The pointed étale neighbourhoods of the
geometric point `Spec Ω → X` are the objects of `StrictHenselization.Nbhd 𝓞_K[1/2] Ω` (affine
étale `X`-schemes `Spec B` with a lift of the point), and the colimit of their rings is
`StrictHenselization 𝓞_K[1/2] Ω`. This file identifies it with the strict henselization
`R^{sh} = StrictHenselization R Ω` of the local ring at `v` (Stacks 04HX), compatibly with the
maps from `𝓞_K[1/2]` and `R` and with the points, and records the cocartesian square
`𝓞_K[1/2] → 𝓞_K[1/(2M)]`, `𝓞_K[1/2] → R^{sh}`, with corner `Frac(R^{sh})`. -/

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

/-- The dyadic localization maps to the local ring at `v` (the local trait map at `v`). -/
noncomputable instance katoOddPlaceLocalRing.instAlgebraDyadic :
    Algebra (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) :=
  (IsLocalization.Away.lift (2 : 𝓞 K) (katoOddPlace_two_isUnit K v)).toAlgebra

instance katoOddPlaceLocalRing.instIsScalarTowerDyadic :
    IsScalarTower (𝓞 K) (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) :=
  IsScalarTower.of_algebraMap_eq
    (fun a => (IsLocalization.Away.lift_eq (2 : 𝓞 K) (katoOddPlace_two_isUnit K v) a).symm)

/-- The elements of `𝓞_K[1/2]` coming from `𝓞_K ∖ v`. -/
noncomputable def katoDyadicOddSubmonoid : Submonoid (Localization.Away (2 : 𝓞 K)) :=
  v.1.asIdeal.primeCompl.map (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)))

omit [NumberField K] [NeZero M] in
lemma katoDyadic_powers_le_primeCompl :
    Submonoid.powers (2 : 𝓞 K) ≤ v.1.asIdeal.primeCompl :=
  (Submonoid.powers_le (P := v.1.asIdeal.primeCompl)).mpr v.2.2

/-- The local ring at `v` is a localization of `𝓞_K[1/2]`. -/
instance katoOddPlaceLocalRing.isLocalization_dyadic :
    IsLocalization (katoDyadicOddSubmonoid K v) (katoOddPlaceLocalRing K v) :=
  IsLocalization.isLocalization_of_submonoid_le (S := Localization.Away (2 : 𝓞 K))
    (T := katoOddPlaceLocalRing K v) (M := Submonoid.powers (2 : 𝓞 K))
    (N := v.1.asIdeal.primeCompl) (h := katoDyadic_powers_le_primeCompl K v)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]

/-- Target 1 (Stacks 04HX at a deleted odd place): the colimit of the rings of the pointed affine
étale neighbourhoods of the geometric point `Spec Ω → Spec 𝓞_K[1/2]` is the strict
henselization of the local ring at `v`. -/
noncomputable def katoDyadicStrictEquiv :
    StrictHenselization (Localization.Away (2 : 𝓞 K)) Ω ≃+*
      StrictHenselization (katoOddPlaceLocalRing K v) Ω :=
  strictLocalizationEquiv (katoDyadicOddSubmonoid K v) Ω

/-- The same identification, as an isomorphism with the colimit in `CommRingCat`. -/
noncomputable def katoNbhdColimitIso :
    Limits.colimit (Nbhd.diagram (A := Localization.Away (2 : 𝓞 K)) (K := Ω)) ≅
      CommRingCat.of (StrictHenselization (katoOddPlaceLocalRing K v) Ω) :=
  (katoDyadicStrictEquiv K v Ω).toCommRingCatIso

omit [NumberField K] [NeZero M] in
/-- Compatibility with the maps from `𝓞_K[1/2]`. -/
lemma katoDyadicStrictEquiv_algebraMap (a : Localization.Away (2 : 𝓞 K)) :
    katoDyadicStrictEquiv K v Ω (algebraMap _ (StrictHenselization _ Ω) a) =
      algebraMap (katoOddPlaceLocalRing K v) (StrictHenselization (katoOddPlaceLocalRing K v) Ω)
        (algebraMap _ (katoOddPlaceLocalRing K v) a) :=
  strictLocalizationEquiv_algebraMap (katoDyadicOddSubmonoid K v) Ω a

omit [NumberField K] [NeZero M] in
/-- Compatibility with the maps from `R = 𝓞_{K,v}` (which acts on the neighbourhood colimit
because the elements of `𝓞_K ∖ v` become units there). -/
lemma katoDyadicStrictEquiv_strictLocMap (r : katoOddPlaceLocalRing K v) :
    katoDyadicStrictEquiv K v Ω (strictLocMap (katoDyadicOddSubmonoid K v) Ω r) =
      algebraMap (katoOddPlaceLocalRing K v) (StrictHenselization (katoOddPlaceLocalRing K v) Ω) r :=
  strictLocalizationEquiv_strictLocMap (katoDyadicOddSubmonoid K v) Ω r

omit [NumberField K] [NeZero M] in
/-- Compatibility with the geometric points `→ Ω`. -/
lemma toK_katoDyadicStrictEquiv (x : StrictHenselization (Localization.Away (2 : 𝓞 K)) Ω) :
    toK (katoDyadicStrictEquiv K v Ω x) = toK x :=
  toK_strictLocalizationEquiv (katoDyadicOddSubmonoid K v) Ω x

/-- The full-support localization as an algebra over the dyadic one. -/
@[instance_reducible]
noncomputable def katoFullAlgebra (M : ℕ) :
    Algebra (Localization.Away (2 : 𝓞 K)) (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) :=
  (katoFullRingMap K M).toAlgebra

section Pushout

/-- The ring map underlying `katoTraitGenericToFull`. -/
noncomputable def katoTraitGenericRingMap {B : Type u} [CommRing B] [IsDomain B]
    [Algebra (𝓞 K) B] (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]
    (ht : algebraMap (𝓞 K) B ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0) :
    Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)) →+* L :=
  IsLocalization.Away.lift ((2 : 𝓞 K) * (M : 𝓞 K))
    (g := (algebraMap B L).comp (algebraMap (𝓞 K) B))
    (isUnit_iff_ne_zero.mpr (fun h => ht (IsFractionRing.injective B L
      (h.trans (map_zero (algebraMap B L)).symm))))

omit [NumberField K] [NeZero M] in
lemma katoTraitGenericToFull_eq {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra (𝓞 K) B] (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]
    (ht : algebraMap (𝓞 K) B ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0) :
    katoTraitGenericToFull K L ht = Spec.map (CommRingCat.ofHom (katoTraitGenericRingMap K L ht)) :=
  rfl

variable [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω] in
/-- The ring-level cocartesian square of the punctured strict henselian trait:
`Frac(R^{sh}) = 𝓞_K[1/(2M)] ⊗_{𝓞_K[1/2]} R^{sh}` (from `katoOddPlaceStrict_isPullback`, since
`Spec` is fully faithful). -/
theorem katoOddPlaceStrict_isPushout :
    IsPushout (CommRingCat.ofHom (katoFullRingMap K M))
      (CommRingCat.ofHom (IsLocalization.Away.lift (2 : 𝓞 K) (katoOddPlaceStrict_two_isUnit K v Ω)))
      (CommRingCat.ofHom (katoTraitGenericRingMap K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω)))
      (CommRingCat.ofHom (algebraMap (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω)))) := by
  have h := katoOddPlaceStrict_isPullback K v Ω
  have h' := IsPullback.of_map_of_faithful (F := Scheme.Spec)
    (f := (CommRingCat.ofHom (katoTraitGenericRingMap K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω))).op)
    (g := (CommRingCat.ofHom (algebraMap (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω)))).op)
    (h := (CommRingCat.ofHom (katoFullRingMap K M)).op)
    (i := (CommRingCat.ofHom
      (IsLocalization.Away.lift (2 : 𝓞 K) (katoOddPlaceStrict_two_isUnit K v Ω))).op) h
  exact h'.unop.flip

attribute [local instance] katoFullAlgebra

/-- The square in the form used for the pro-étale presentation: the corner `Frac(R^{sh})` is the
pushout of `𝓞_K[1/(2M)]` and the neighbourhood colimit `StrictHenselization 𝓞_K[1/2] Ω` over
`𝓞_K[1/2]`. -/
theorem katoDyadicStrict_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 K))
        (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))
      (CommRingCat.ofHom (algebraMap (Localization.Away (2 : 𝓞 K))
        (StrictHenselization (Localization.Away (2 : 𝓞 K)) Ω)))
      (CommRingCat.ofHom (katoTraitGenericRingMap K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω)))
      (CommRingCat.ofHom ((algebraMap (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω))).comp
          (katoDyadicStrictEquiv K v Ω).toRingHom)) := by
  refine (katoOddPlaceStrict_isPushout K v Ω).of_iso (Iso.refl _) (Iso.refl _)
    (katoDyadicStrictEquiv K v Ω).toCommRingCatIso.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rfl
  · rw [Iso.refl_hom, Category.id_comp]
    ext1
    apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 K))
    ext a
    change (katoDyadicStrictEquiv K v Ω).symm
      (IsLocalization.Away.lift (2 : 𝓞 K) (katoOddPlaceStrict_two_isUnit K v Ω)
        (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)) a)) =
      algebraMap (Localization.Away (2 : 𝓞 K)) (StrictHenselization (Localization.Away (2 : 𝓞 K)) Ω)
        (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)) a)
    rw [RingEquiv.symm_apply_eq, katoDyadicStrictEquiv_algebraMap, IsLocalization.Away.lift_eq]
    change algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω)
      (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v) a) = _
    rw [IsScalarTower.algebraMap_apply (𝓞 K) (Localization.Away (2 : 𝓞 K))
      (katoOddPlaceLocalRing K v) a]
  · rfl
  · rw [Iso.refl_hom, Category.comp_id]
    ext1
    ext y
    change _ = algebraMap _ _ ((katoDyadicStrictEquiv K v Ω) ((katoDyadicStrictEquiv K v Ω).symm y))
    rw [RingEquiv.apply_symm_apply]
    rfl

end Pushout

end ZInQ.Manuscript.RC.KatoSupport
