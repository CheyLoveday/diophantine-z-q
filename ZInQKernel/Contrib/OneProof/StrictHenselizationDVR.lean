import ZInQKernel.Contrib.OneProof.StrictHenselizationHenselian
import ZInQKernel.Contrib.OneProof.StrictHenselizationDVRLocal

/-!
# The strict henselization of a discrete valuation ring

If `A` is a discrete valuation ring with uniformizer `ϖ`, then `A^{sh}` is a discrete valuation
ring and the image of `ϖ` is a uniformizer (Stacks, Lemma 15.46.10, tag 06LN, and Lemma 15.46.6,
tag 06DI, for regularity and normality of `A^{sh}`).

The proof is direct.  For a pointed étale neighbourhood `(B, pt)` with `𝔮 = ker pt` (a prime over
the closed point), the local ring `B_𝔮` is Noetherian with maximal ideal `ϖ B_𝔮` (unramifiedness,
Stacks 00UW), so every element of `B_𝔮` is `0` or a unit times a power of `ϖ`
(`StrictHenselization.DVRLocal.eq_zero_or_eq_unit_mul_pow`).  Since `A^{sh}` is also the colimit
of the `B_𝔮` (Stacks 04GW) and elements outside `𝔮` become units in `A^{sh}`, every element of
`A^{sh}` is `0` or associated to a power of `ϖ`.  Flatness keeps the powers of `ϖ` nonzero.
-/

universe u

open IsLocalRing

namespace StrictHenselization

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  {K : Type u} [Field K] [Algebra A K] [Algebra (ResidueField A) K]
  [IsScalarTower A (ResidueField A) K]

/-- Every element of `A^{sh}` is zero or a unit times a power of the uniformizer. -/
theorem eq_zero_or_associated {ϖ : A} (hϖ : Irreducible ϖ) (x : StrictHenselization A K) :
    x = 0 ∨ ∃ n : ℕ, Associated (algebraMap A (StrictHenselization A K) ϖ ^ n) x := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  let q := RingHom.ker X.pt
  have : q.IsPrime := RingHom.ker_isPrime _
  have hq : ∀ s : X.Ring, s ∈ q.primeCompl → IsUnit (ι X s) := fun s hs =>
    (isUnit_ι_iff X s).mpr hs
  rcases DVRLocal.eq_zero_or_eq_unit_mul_pow q (comap_ker_pt X) hϖ
      (algebraMap X.Ring (Localization.AtPrime q) b) with h | ⟨u, n, h⟩
  · left
    obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ b).mp h
    have := congrArg (ι X) hsb
    rw [map_mul, map_zero] at this
    exact ((hq s hs).mul_right_eq_zero).mp this
  · right
    refine ⟨n, ?_⟩
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective q.primeCompl (u : Localization.AtPrime q)
    have hc : c ∈ q.primeCompl := by
      rw [← IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime q) q c s]
      simp only at hcs
      rw [hcs]
      exact u.isUnit
    have h2 : algebraMap X.Ring (Localization.AtPrime q) (s * b) =
        algebraMap X.Ring (Localization.AtPrime q) (c * algebraMap A X.Ring ϖ ^ n) := by
      rw [map_mul, h, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
      simp only at hcs
      rw [← hcs, ← mul_assoc, mul_comm _ (IsLocalization.mk' _ c s), IsLocalization.mk'_spec]
    obtain ⟨⟨t, ht⟩, hts⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h2
    have h3 := congrArg (ι X) hts
    simp only [map_mul, map_pow, ι_algebraMap] at h3
    -- `ι t * (ι s * x) = ι t * (ι c * ϖ ^ n)` with `ι t`, `ι s`, `ι c` units.
    have hts' : ι X s * ι X b = ι X c * algebraMap A (StrictHenselization A K) ϖ ^ n :=
      (hq t ht).mul_left_cancel h3
    refine ⟨(hq c hc).unit * ((hq s s.2).unit)⁻¹, ?_⟩
    rw [Units.val_mul, ← mul_assoc, mul_comm (algebraMap A _ ϖ ^ n) (hq c hc).unit.val,
      IsUnit.unit_spec, ← hts', mul_comm (ι X s) (ι X b), mul_assoc, IsUnit.mul_val_inv,
      mul_one]

omit [IsDiscreteValuationRing A] [Algebra (ResidueField A) K]
  [IsScalarTower A (ResidueField A) K] in
lemma algebraMap_pow_ne_zero {ϖ : A} (hϖ : ϖ ≠ 0) (n : ℕ) :
    algebraMap A (StrictHenselization A K) ϖ ^ n ≠ 0 := by
  intro h
  rw [← map_pow, ← ι_algebraMap Nbhd.base, ← map_zero (ι Nbhd.base), ι_eq_iff] at h
  obtain ⟨Z, f, g, hfg⟩ := h
  rw [map_zero, AlgHom.commutes] at hfg
  have : Nontrivial Z.Ring := Z.pt.toRingHom.domain_nontrivial
  exact DVRLocal.pow_ne_zero_of_nontrivial (B := Z.Ring) hϖ n (by rw [← map_pow]; exact hfg)

instance isDomain : IsDomain (StrictHenselization A K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have h0 : ϖ ≠ 0 := hϖ.ne_zero
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  obtain ⟨hx, hy⟩ := not_or.mp hne
  rcases eq_zero_or_associated (K := K) hϖ x with h | ⟨n, u, hu⟩
  · exact hx h
  rcases eq_zero_or_associated (K := K) hϖ y with h | ⟨m, v, hv⟩
  · exact hy h
  apply algebraMap_pow_ne_zero (K := K) h0 (n + m)
  have : x * y = algebraMap A (StrictHenselization A K) ϖ ^ (n + m) * (u * v : _) := by
    rw [← hu, ← hv, pow_add, Units.val_mul]; ring
  rw [hxy] at this
  exact (Units.mul_left_eq_zero (u * v)).mp this.symm

/-- The image of a uniformizer generates the maximal ideal of `A^{sh}`. -/
theorem maximalIdeal_eq_span {ϖ : A} (hϖ : Irreducible ϖ) :
    maximalIdeal (StrictHenselization A K) =
      Ideal.span {algebraMap A (StrictHenselization A K) ϖ} := by
  apply le_antisymm
  · intro x hx
    rcases eq_zero_or_associated (K := K) hϖ x with h | ⟨n, u, rfl⟩
    · rw [h]; exact Ideal.zero_mem _
    · cases n with
      | zero =>
        exact absurd (by simp : IsUnit ((algebraMap A (StrictHenselization A K) ϖ) ^ 0 *
          (u : StrictHenselization A K))) ((mem_nonunits_iff).mp hx)
      | succ n =>
        rw [Ideal.mem_span_singleton]
        exact ⟨algebraMap A _ ϖ ^ n * u, by ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact map_nonunit (algebraMap A (StrictHenselization A K)) ϖ
      ((mem_maximalIdeal ϖ).mp ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ ▸
        Ideal.mem_span_singleton_self ϖ))

/-- Target 3: the image of a uniformizer of `A` is a uniformizer of `A^{sh}`. -/
theorem irreducible_algebraMap {ϖ : A} (hϖ : Irreducible ϖ) :
    Irreducible (algebraMap A (StrictHenselization A K) ϖ) := by
  have h0 : algebraMap A (StrictHenselization A K) ϖ ≠ 0 := by
    simpa using algebraMap_pow_ne_zero (K := K) hϖ.ne_zero 1
  apply Prime.irreducible
  rw [← Ideal.span_singleton_prime h0, ← maximalIdeal_eq_span hϖ]
  exact (maximalIdeal.isMaximal _).isPrime

/-- Target 3 (Stacks 06LN, 06DI): the strict henselization of a discrete valuation ring is a
discrete valuation ring. -/
instance isDiscreteValuationRing : IsDiscreteValuationRing (StrictHenselization A K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, irreducible_algebraMap (K := K) hϖ, fun {x} hx => ?_⟩
  rcases eq_zero_or_associated (K := K) hϖ x with h | h
  · exact absurd h hx
  · exact h

/-- `A → A^{sh}` is injective (`A` is a domain and the powers of `ϖ` survive). -/
theorem algebraMap_injective : Function.Injective (algebraMap A (StrictHenselization A K)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  by_contra h0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
  rw [map_mul, map_pow, mul_eq_zero] at ha
  rcases ha with h | h
  · exact (u.isUnit.map (algebraMap A (StrictHenselization A K))).ne_zero h
  · exact algebraMap_pow_ne_zero (K := K) hϖ.ne_zero n h

/-- Transfer of the hypotheses of a trait statement along `A → A^{sh}`: for any base ring `O`
mapping compatibly to `A` and `A^{sh}`, an element of `O` is nonzero, resp. a unit, in `A^{sh}`
exactly when it is so in `A`. -/
theorem algebraMap_ne_zero_and_isUnit_iff {O : Type*} [CommRing O] [Algebra O A]
    [Algebra O (StrictHenselization A K)] [IsScalarTower O A (StrictHenselization A K)] (t : O) :
    (algebraMap O (StrictHenselization A K) t ≠ 0 ↔ algebraMap O A t ≠ 0) ∧
      (IsUnit (algebraMap O (StrictHenselization A K) t) ↔ IsUnit (algebraMap O A t)) := by
  rw [IsScalarTower.algebraMap_apply O A (StrictHenselization A K)]
  refine ⟨?_, isUnit_map_iff _ _⟩
  rw [Ne, Ne, ← map_zero (algebraMap A (StrictHenselization A K)),
    (algebraMap_injective (K := K)).eq_iff]

end StrictHenselization
