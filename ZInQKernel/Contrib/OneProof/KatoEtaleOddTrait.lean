module

public import ZInQKernel.Contrib.OneProof.KatoEtaleArithmeticOpen
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! The actual pullback of the full-support open to a deleted odd trait.
The construction keeps the two maps to the arithmetic opens, not just an
abstract identification of the punctured trait with a field. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Inverting a nonzero nonunit in a DVR gives its fraction field. -/
theorem isLocalizationAway_fractionRing_of_dvr {B L : Type u}
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field L] [Algebra B L]
    [IsFractionRing B L] (t : B) (ht : t ≠ 0) (hnu : ¬ IsUnit t) :
    IsLocalization.Away t L := by
  rw [IsLocalization.Away, isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, ⟨n, rfl⟩⟩
    exact isUnit_iff_ne_zero.mpr (fun h => pow_ne_zero _ ht (IsFractionRing.injective B L
      (h.trans (map_zero (algebraMap B L)).symm)))
  · intro z
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors B) z
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero b.property) hπ
    obtain ⟨m, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hπ
    have hm : m ≠ 0 := by
      rintro rfl
      apply hnu
      simpa only [hw, pow_zero, mul_one] using w.isUnit
    have hp : π ∣ t := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact ⟨(w : B) * π ^ l, by rw [hw, pow_succ]; ac_rfl⟩
    have hbd : (b : B) ∣ π ^ n := by
      refine ⟨(↑(u⁻¹) : B), ?_⟩
      rw [hu]
      calc
        π ^ n = ((u : B) * (↑(u⁻¹) : B)) * π ^ n := by simp
        _ = _ := by ac_rfl
    have hb : (b : B) ∣ t ^ n := hbd.trans (pow_dvd_pow_of_dvd hp n)
    obtain ⟨c, hc⟩ := hb
    refine ⟨⟨a * c, ⟨t ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap B L (t ^ n) = algebraMap B L (a * c)
    rw [hc, map_mul, ← mul_assoc, hz, map_mul]
  · intro x y h
    exact ⟨1, by simpa only [OneMemClass.coe_one, one_mul] using IsFractionRing.injective B L h⟩

variable (K : Type u) [Field K] [NumberField K]
variable {M : ℕ} [NeZero M]

/-- Local ring of the original deleted prime. Since `2` is inverted at that
prime, the same ring is the local ring on the dyadic open. -/
abbrev katoOddPlaceLocalRing (v : oddClosedSupport K M) :=
  Localization.AtPrime v.1.asIdeal

instance katoOddPlaceLocalRing_isDVR (v : oddClosedSupport K M) :
    IsDiscreteValuationRing (katoOddPlaceLocalRing K v) := by
  apply IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (P := v.1.asIdeal)
  intro h
  have hm : (M : 𝓞 K) = 0 := by simpa [h] using v.2.1
  exact NeZero.ne M (by exact_mod_cast hm)

section Trait

variable {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra (𝓞 K) B]
variable (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L]

/-- Canonical map from a trait over the integers on which `2` is invertible,
for example the local trait or a henselian trait at a deleted odd place. -/
def katoTraitToDyadic (h2 : IsUnit (algebraMap (𝓞 K) B 2)) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (2 : 𝓞 K) h2))

/-- The punctured trait is mapped to the actual full-support open by its
fraction-field map, using the original localization coordinate `2*M`. -/
def katoTraitGenericToFull (ht : algebraMap (𝓞 K) B ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0) :
    Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift ((2 : 𝓞 K) * (M : 𝓞 K))
    (g := (algebraMap B L).comp (algebraMap (𝓞 K) B))
    (isUnit_iff_ne_zero.mpr (fun h => ht (IsFractionRing.injective B L
      (h.trans (map_zero (algebraMap B L)).symm))))))

omit [NumberField K] [NeZero M] in
/-- The actual punctured-trait square over `Spec 𝓞_K[1/2]` is cartesian.
`B` may be a henselian or strictly henselian trait, once its DVR and
coefficient maps have been identified; the plain local trait is supplied below. -/
theorem katoTrait_isPullback (h2 : IsUnit (algebraMap (𝓞 K) B 2))
    (ht : algebraMap (𝓞 K) B ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0)
    (hnu : ¬ IsUnit (algebraMap (𝓞 K) B ((2 : 𝓞 K) * (M : 𝓞 K)))) :
    IsPullback (katoTraitGenericToFull K L ht)
      (Spec.map (CommRingCat.ofHom (algebraMap B L))) (katoFullOpen K M)
      (katoTraitToDyadic K h2) := by
  let t : 𝓞 K := (2 : 𝓞 K) * (M : 𝓞 K)
  let f : 𝓞 K →+* B := algebraMap (𝓞 K) B
  let g : B →+* L := algebraMap B L
  have hgt : g (f t) ≠ 0 := by
    intro h
    exact ht (IsFractionRing.injective B L (h.trans (map_zero g).symm))
  have hgu : IsUnit ((g.comp f) t) := isUnit_iff_ne_zero.mpr hgt
  let l : Localization.Away t →+* L := IsLocalization.Away.lift t hgu
  have hl : l.comp (algebraMap (𝓞 K) (Localization.Away t)) = g.comp f := by
    ext a
    exact IsLocalization.Away.lift_eq t hgu a
  let a := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))
  have ha : katoTraitToDyadic K h2 ≫ a = Spec.map (CommRingCat.ofHom f) := by
    rw [katoTraitToDyadic, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact IsLocalization.Away.lift_eq (2 : 𝓞 K) h2 x
  have : IsLocalization ((Submonoid.powers t).map f) L := by
    rw [Submonoid.map_powers]
    exact isLocalizationAway_fractionRing_of_dvr (f t) ht hnu
  have houter : IsPullback (katoTraitGenericToFull K L ht)
      (Spec.map (CommRingCat.ofHom g)) (katoFullOpen K M ≫ a) (katoTraitToDyadic K h2 ≫ a) := by
    rw [ha]
    change IsPullback _ _ (katoFullOpen K M ≫
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))) _
    rw [katoFullOpen_comp]
    exact (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isLocalization f l hl (Submonoid.powers t))).flip
  have hc : katoTraitGenericToFull K L ht ≫ katoFullOpen K M =
      Spec.map (CommRingCat.ofHom g) ≫ katoTraitToDyadic K h2 := by
    rw [← cancel_mono a, Category.assoc, Category.assoc, houter.w]
  have hright : IsPullback (𝟙 _) (katoFullOpen K M) (katoFullOpen K M ≫ a) a :=
    IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  exact IsPullback.of_right (by simpa only [Category.comp_id] using houter) hc hright

end Trait

variable (v : oddClosedSupport K M)

omit [NumberField K] [NeZero M] in
/-- The original dyadic localization maps to the localization at this odd
prime, since `2` belongs to the complement of the prime. -/
theorem katoOddPlace_two_isUnit : IsUnit (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v) 2) :=
  IsLocalization.map_units _ (⟨2, v.2.2⟩ : v.1.asIdeal.primeCompl)

/-- The full inverted modulus has nonzero image in the local ring. -/
theorem katoOddPlace_modulus_ne_zero :
    algebraMap (𝓞 K) (katoOddPlaceLocalRing K v) ((2 : 𝓞 K) * (M : 𝓞 K)) ≠ 0 := by
  intro h
  have hM : (M : 𝓞 K) ≠ 0 := by exact_mod_cast NeZero.ne M
  exact (mul_ne_zero (by norm_num) hM)
    (IsLocalization.injective _ v.1.asIdeal.primeCompl_le_nonZeroDivisors
      (h.trans (map_zero (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v))).symm))

omit [NumberField K] [NeZero M] in
/-- The full inverted modulus is in the original deleted prime and is
not a unit in the local ring. -/
theorem katoOddPlace_modulus_not_isUnit :
    ¬ IsUnit (algebraMap (𝓞 K) (katoOddPlaceLocalRing K v) ((2 : 𝓞 K) * (M : 𝓞 K))) := by
  intro h
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (katoOddPlaceLocalRing K v) v.1.asIdeal _).mp h
    (v.1.asIdeal.mul_mem_left _ v.2.1)

/-- Puncture the local spectrum at the original deleted odd prime. The
upper-left object is the fraction field of that exact local ring. -/
theorem katoOddPlace_isPullback :
    IsPullback
      (katoTraitGenericToFull K (FractionRing (katoOddPlaceLocalRing K v))
        (katoOddPlace_modulus_ne_zero K v))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)))))
      (katoFullOpen K M) (katoTraitToDyadic K (katoOddPlace_two_isUnit K v)) :=
  katoTrait_isPullback K _ (katoOddPlace_two_isUnit K v)
    (katoOddPlace_modulus_ne_zero K v) (katoOddPlace_modulus_not_isUnit K v)

end ZInQ.Manuscript.RC.KatoSupport
