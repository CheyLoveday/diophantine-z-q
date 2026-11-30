import ZInQKernel.Contrib.OneProof.KatoEtaleOddStrictStalk

/-! The henselian trait at the closed point of a deleted odd place.

Let `R = 𝓞_{K,v}` be the local ring at an original deleted odd prime `v`, `κ` its residue field,
and `R^h = StrictHenselization R κ` its henselization (a henselian DVR), with
`T = Spec R^h` and the open immersion `j_T : Spec Frac(R^h) ⟶ T` of the generic point.

* `katoHens_closedPoint_of_not_mem_range`: a point of `T` outside the image of `j_T` is the
  closed point.
* `katoHensClosedResidueMap`, `etaleResiduePoint_katoHens_eq`: at that point, the geometric point
  given by a separable closure of the residue field factors through `R^h → κ`.
* `katoHens_geomPoint_comp`: compatibility of geometric points with the map to the dyadic open.
* `katoHensGenericMap`, `katoHens_isPushout`, `katoHensGeneric_comp`: for a field `Ω` over `κ`
  and an identification of `StrictHenselization R^h Ω` with `StrictHenselization R Ω`, the
  generic points of the two traits form a cocartesian square, compatibly with the maps to the
  full-support open. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField IsLocalRing
  StrictHenselization

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section D

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)

/-- The henselization `R^h = StrictHenselization R κ` of `R = 𝓞_{K,v}`. -/
abbrev katoHensRing := katoOddPlaceStrict K v (ResidueField (katoOddPlaceLocalRing K v))

/-- The open immersion `j_T : Spec Frac(R^h) ⟶ Spec R^h`. -/
noncomputable abbrev katoHensOpen :
    Spec (CommRingCat.of (FractionRing (katoHensRing K v))) ⟶ Spec (CommRingCat.of (katoHensRing K v)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (katoHensRing K v) (FractionRing (katoHensRing K v))))

omit [NumberField K] in
/-- The puncture `Spec Frac(R^h) ⟶ Spec R^h` is an open immersion: `Frac(R^h)` is `R^h` with the
(nonzero, nonunit) image of `2M` inverted, since `R^h` is a discrete valuation ring. -/
instance katoHensOpen_isOpenImmersion : IsOpenImmersion (katoHensOpen K v) := by
  have : IsLocalization.Away (algebraMap (𝓞 K) (katoHensRing K v) ((2 : 𝓞 K) * (M : 𝓞 K)))
      (FractionRing (katoHensRing K v)) :=
    isLocalizationAway_fractionRing_of_dvr _
      (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v)))
      (katoOddPlaceStrict_modulus_not_isUnit K v (ResidueField (katoOddPlaceLocalRing K v)))
  exact IsOpenImmersion.of_isLocalization
    (algebraMap (𝓞 K) (katoHensRing K v) ((2 : 𝓞 K) * (M : 𝓞 K)))

omit [NumberField K] [NeZero M] in
/-- The point `R^h → κ` is surjective. -/
theorem katoHens_toK_surjective :
    Function.Surjective
      (toK : katoHensRing K v →+* ResidueField (katoOddPlaceLocalRing K v)) := by
  intro a
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
  exact ⟨algebraMap _ _ r, by rw [toK_algebraMap]; rfl⟩

/-- A point of `Spec R^h` outside the generic point is the closed point. -/
theorem katoHens_closedPoint_of_not_mem_range (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) :
    y.asIdeal = maximalIdeal (katoHensRing K v) := by
  by_cases h0 : y.asIdeal = ⊥
  · exfalso
    apply hy
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change Ideal.comap (algebraMap (katoHensRing K v) (FractionRing (katoHensRing K v))) ⊥ =
      y.asIdeal
    rw [h0, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
  · have : y.asIdeal.IsMaximal := y.isPrime.isMaximal h0
    exact IsLocalRing.eq_maximalIdeal this

/-- The same statement in terms of the closed point. -/
theorem katoHens_eq_closedPoint_of_not_mem_range (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) :
    y = IsLocalRing.closedPoint (katoHensRing K v) :=
  PrimeSpectrum.ext (katoHens_closedPoint_of_not_mem_range K v y hy)

/-- The evaluation `R^h → κ(y)` at a point of `Spec R^h`. -/
noncomputable def katoHensResidueAux (y : Spec (CommRingCat.of (katoHensRing K v))) :
    katoHensRing K v →+* (Spec (CommRingCat.of (katoHensRing K v))).residueField y :=
  haveI : y.asIdeal.IsPrime := y.isPrime
  (Scheme.Spec.residueFieldIso _ y).inv.hom.comp
    (algebraMap (katoHensRing K v) y.asIdeal.ResidueField)

theorem katoHensResidueAux_eq_zero (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) (a : katoHensRing K v)
    (ha : a ∈ RingHom.ker (toK : katoHensRing K v →+* ResidueField (katoOddPlaceLocalRing K v))) :
    katoHensResidueAux K v y a = 0 := by
  have : y.asIdeal.IsPrime := y.isPrime
  have hmem : a ∈ y.asIdeal := by
    rw [katoHens_closedPoint_of_not_mem_range K v y hy, StrictHenselization.maximalIdeal_eq_ker]
    exact ha
  simp only [katoHensResidueAux, RingHom.comp_apply,
    Ideal.algebraMap_residueField_eq_zero.mpr hmem, map_zero]

/-- At the closed point `y` of `Spec R^h`, the embedding of `κ` into a separable closure of the
residue field `κ(y)`: `κ ≅ R^h / 𝔪 ≅ κ(y) ⊆ κ(y)^{sep}`. -/
noncomputable def katoHensClosedResidueMap (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) :
    ResidueField (katoOddPlaceLocalRing K v) →+*
      SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y) :=
  (algebraMap _ _).comp ((Ideal.Quotient.lift
    (RingHom.ker (toK : katoHensRing K v →+* ResidueField (katoOddPlaceLocalRing K v)))
    (katoHensResidueAux K v y) (katoHensResidueAux_eq_zero K v y hy)).comp
      (RingHom.quotientKerEquivOfSurjective (katoHens_toK_surjective K v)).symm.toRingHom)

theorem katoHensClosedResidueMap_toK (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) (x : katoHensRing K v) :
    katoHensClosedResidueMap K v y hy (toK x) = algebraMap _ _ (katoHensResidueAux K v y x) := by
  have hq : (RingHom.quotientKerEquivOfSurjective (katoHens_toK_surjective K v)).symm (toK x) =
      Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  simp only [katoHensClosedResidueMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, hq, Ideal.Quotient.lift_mk]

/-- The geometric point of `Spec R^h` at a point outside the generic point factors through the
point `R^h → κ`. -/
theorem etaleResiduePoint_katoHens_eq (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v)) :
    etaleResiduePoint _ y =
      Spec.map (CommRingCat.ofHom ((katoHensClosedResidueMap K v y hy).comp toK)) := by
  have : y.asIdeal.IsPrime := y.isPrime
  change Spec.map (CommRingCat.ofHom (algebraMap
      ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)
      (SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)))) ≫
    (Spec (CommRingCat.of (katoHensRing K v))).fromSpecResidueField y = _
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    katoHensClosedResidueMap_toK]
  rfl

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [Algebra (katoHensRing K v) Ω]
  (hpt : ∀ x : katoHensRing K v, algebraMap _ Ω x =
    algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω (toK x))

include hpt in
/-- A geometric point of `Spec R^h` lying over its closed point maps to the dyadic open as the
corresponding geometric point. -/
theorem katoHens_geomPoint_comp :
    nbhdGeomPoint (katoHensRing K v) Ω ≫ katoTraitToDyadic K
        (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))) =
      nbhdGeomPoint (Localization.Away (2 : 𝓞 K)) Ω := by
  rw [nbhdGeomPoint, nbhdGeomPoint, katoTraitToDyadic, ← Spec.map_comp]
  congr 1
  ext1
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 K))
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    IsLocalization.Away.lift_eq]
  rw [hpt]
  change algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω
    (toK (algebraMap (katoOddPlaceLocalRing K v) (katoHensRing K v)
      (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v) a))) = _
  rw [toK_algebraMap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (Localization.Away (2 : 𝓞 K))
      (katoOddPlaceLocalRing K v)]

variable (ψ : katoHensRing K v →+* katoOddPlaceStrict K v Ω)
  (hψ : ∀ r, ψ (algebraMap (katoOddPlaceLocalRing K v) _ r) =
    algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) r)
  (e : StrictHenselization (katoHensRing K v) Ω ≃+* katoOddPlaceStrict K v Ω)
  (he : ∀ x, e (algebraMap (katoHensRing K v) _ x) = ψ x)

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (katoHensRing K v) Ω] in
/-- A ring map `R^h → R^{sh}` over `R` is injective. -/
theorem katoHens_psi_injective
    (hψ : ∀ r, ψ (algebraMap (katoOddPlaceLocalRing K v) _ r) =
      algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) r) :
    Function.Injective ψ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (katoOddPlaceLocalRing K v)
  refine (injective_iff_map_eq_zero ψ).mpr fun x hx => ?_
  rcases eq_zero_or_associated (K := ResidueField (katoOddPlaceLocalRing K v)) hϖ x with
    h | ⟨n, w, rfl⟩
  · exact h
  · exfalso
    rw [map_mul, map_pow, hψ] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact algebraMap_pow_ne_zero (K := Ω) hϖ.ne_zero n h
    · exact (w.isUnit.map ψ).ne_zero h

/-- The map of generic points `Frac(R^h) → Frac(R^{sh})` induced by `ψ`. -/
noncomputable def katoHensGenericMap
    (hψ : ∀ r, ψ (algebraMap (katoOddPlaceLocalRing K v) _ r) =
      algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω) r) :
    FractionRing (katoHensRing K v) →+* FractionRing (katoOddPlaceStrict K v Ω) :=
  IsFractionRing.map (katoHens_psi_injective K v Ω ψ hψ)

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (katoHensRing K v) Ω] in
theorem katoHensGenericMap_algebraMap (x : katoHensRing K v) :
    katoHensGenericMap K v Ω ψ hψ (algebraMap _ _ x) = algebraMap _ _ (ψ x) := by
  unfold katoHensGenericMap IsFractionRing.map
  exact IsLocalization.map_eq _ _

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω] in
include he in
/-- The generic point of `R^{sh}` is the pushout of the generic point of `R^h` along
`R^h → StrictHenselization R^h Ω ≅ R^{sh}`. -/
theorem katoHens_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap (katoHensRing K v) (FractionRing (katoHensRing K v))))
      (CommRingCat.ofHom (algebraMap (katoHensRing K v) (StrictHenselization (katoHensRing K v) Ω)))
      (CommRingCat.ofHom (katoHensGenericMap K v Ω ψ hψ))
      (CommRingCat.ofHom ((algebraMap (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω))).comp e.toRingHom)) := by
  let t : katoHensRing K v := algebraMap (𝓞 K) _ ((2 : 𝓞 K) * (M : 𝓞 K))
  let t' : katoOddPlaceStrict K v Ω := algebraMap (𝓞 K) _ ((2 : 𝓞 K) * (M : 𝓞 K))
  let f : katoHensRing K v →+* StrictHenselization (katoHensRing K v) Ω := algebraMap _ _
  have hψt : ψ t = t' := hψ _
  have hft : f t = e.symm t' := by
    rw [RingEquiv.eq_symm_apply]
    exact (he t).trans hψt
  have : IsLocalization (Submonoid.powers t) (FractionRing (katoHensRing K v)) :=
    isLocalizationAway_fractionRing_of_dvr t
      (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v)))
      (katoOddPlaceStrict_modulus_not_isUnit K v (ResidueField (katoOddPlaceLocalRing K v)))
  have : IsLocalization (Submonoid.powers t') (FractionRing (katoOddPlaceStrict K v Ω)) :=
    isLocalizationAway_fractionRing_of_dvr t' (katoOddPlaceStrict_modulus_ne_zero K v Ω)
      (katoOddPlaceStrict_modulus_not_isUnit K v Ω)
  let : Algebra (StrictHenselization (katoHensRing K v) Ω)
      (FractionRing (katoOddPlaceStrict K v Ω)) :=
    ((algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))).comp
      e.toRingHom).toAlgebra
  have : IsLocalization ((Submonoid.powers t).map f) (FractionRing (katoOddPlaceStrict K v Ω)) := by
    rw [Submonoid.map_powers, hft, ← Submonoid.map_powers]
    exact IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers t') _ e.symm
  have H : (katoHensGenericMap K v Ω ψ hψ).comp (algebraMap _ _) =
      (algebraMap (StrictHenselization (katoHensRing K v) Ω)
        (FractionRing (katoOddPlaceStrict K v Ω))).comp f := by
    ext x
    rw [RingHom.comp_apply, katoHensGenericMap_algebraMap, RingHom.comp_apply,
      RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    change _ = algebraMap _ _ (e (algebraMap _ _ x))
    rw [he]
  exact (CommRingCat.isPushout_of_isLocalization f (katoHensGenericMap K v Ω ψ hψ) H
    (Submonoid.powers t)).flip

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (katoHensRing K v) Ω] in
/-- The map of generic points is compatible with the maps to the full-support open. -/
theorem katoHensGeneric_comp :
    Spec.map (CommRingCat.ofHom (katoHensGenericMap K v Ω ψ hψ)) ≫
        katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))) =
      katoTraitGenericToFull K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω) := by
  rw [katoTraitGenericToFull, katoTraitGenericToFull, ← Spec.map_comp]
  congr 1
  ext1
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : 𝓞 K) * (M : 𝓞 K)))
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    IsLocalization.Away.lift_eq]
  rw [katoHensGenericMap_algebraMap]
  exact congrArg _ (hψ _)

end D

end ZInQ.Manuscript.RC.KatoSupport
