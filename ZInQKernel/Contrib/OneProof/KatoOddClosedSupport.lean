module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The reduced odd complement for the dyadic/all-support comparison.
The residue labels are the actual closed primes of the number-field ring
of integers, not a replacement finite set of the same cardinality. -/

@[expose] public section

open NumberField

namespace ZInQ.Manuscript.RC.KatoSupport

variable (K : Type*) [Field K] [NumberField K]

/-- The deleted places in `D(2)` when passing to `D(2 M)` in the spectrum of
integers. In the Kato application `M = N*d`. -/
def oddClosedSupport (M : ℕ) : Set (PrimeSpectrum (𝓞 K)) :=
  {v | (M : 𝓞 K) ∈ v.asIdeal ∧ (2 : 𝓞 K) ∉ v.asIdeal}

omit [NumberField K] in
/-- This is precisely the complement of the full-support open inside the
dyadic open. In particular it has no dyadic or generic point. -/
theorem oddClosedSupport_eq_sdiff (M : ℕ) :
    oddClosedSupport K M = ((PrimeSpectrum.basicOpen (2 : 𝓞 K)) : Set _) \
      (PrimeSpectrum.basicOpen ((2 : 𝓞 K) * (M : 𝓞 K)) : Set _) := by
  ext v
  classical
  change ((M : 𝓞 K) ∈ v.asIdeal ∧ (2 : 𝓞 K) ∉ v.asIdeal) ↔
    (2 : 𝓞 K) ∉ v.asIdeal ∧ ¬ ((2 : 𝓞 K) * (M : 𝓞 K) ∉ v.asIdeal)
  rw [not_not]
  constructor
  · rintro ⟨hm, h2⟩
    exact ⟨h2, v.asIdeal.mul_mem_left _ hm⟩
  · rintro ⟨h2, hmul⟩
    exact ⟨(v.isPrime.mem_or_mem hmul).resolve_left h2, h2⟩

/-- Every deleted prime is a maximal ideal, so its quotient is its residue
field and not just its residue domain. -/
instance oddClosedSupport_isMaximal {M : ℕ} [NeZero M] (v : oddClosedSupport K M) :
    v.1.asIdeal.IsMaximal := by
  have hm : (M : 𝓞 K) ≠ 0 := by exact_mod_cast NeZero.ne M
  apply Ring.DimensionLEOne.maximalOfPrime _ v.1.isPrime
  intro h
  exact hm (by simpa [h] using v.2.1)

/-- Finiteness uses the number-field quotient by the nonzero ideal `(M)`.
The empty-support case, for example `M=1`, is allowed. -/
theorem oddClosedSupport_finite (M : ℕ) [NeZero M] : (oddClosedSupport K M).Finite := by
  let I : Ideal (𝓞 K) := Ideal.span {(M : 𝓞 K)}
  have hM : (M : 𝓞 K) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hI : I ≠ ⊥ := fun h => hM (Ideal.span_singleton_eq_bot.mp h)
  let _ : Finite (𝓞 K ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let _ : Finite (PrimeSpectrum (𝓞 K ⧸ I)) :=
    Finite.of_injective (fun p => (p.asIdeal : Set (𝓞 K ⧸ I))) (fun _ _ h =>
      PrimeSpectrum.ext (SetLike.coe_injective h))
  have h : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      PrimeSpectrum.zeroLocus ({(M : 𝓞 K)} : Set (𝓞 K)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
  have hr := (Set.finite_range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))
  rw [h] at hr
  apply hr.subset
  intro v hv
  exact (PrimeSpectrum.mem_zeroLocus v _).mpr (Set.singleton_subset_iff.mpr hv.1)

instance oddClosedSupport.instFinite (M : ℕ) [NeZero M] : Finite (oddClosedSupport K M) :=
  (oddClosedSupport_finite K M).to_subtype

/-- The deleted points are closed even before passing to `D(2)`. -/
theorem oddClosedSupport_isClosed (M : ℕ) [NeZero M] : IsClosed (oddClosedSupport K M) := by
  have he : oddClosedSupport K M = ⋃ v : oddClosedSupport K M, ({v.1} : Set _) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · exact fun hx => ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨v, hv⟩
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      exact v.2
  rw [he]
  exact isClosed_iUnion_of_finite (fun v =>
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal v.1).mpr inferInstance)

/-- The reduced ideal cutting out exactly the omitted odd places. -/
def oddClosedIdeal (M : ℕ) : Ideal (𝓞 K) :=
  ⨅ v : oddClosedSupport K M, v.1.asIdeal

omit [NumberField K] in
/-- The vanishing ideal of this specific closed set is the intersection of
its actual maximal ideals. -/
theorem oddClosedIdeal_eq_vanishingIdeal (M : ℕ) :
    oddClosedIdeal K M = PrimeSpectrum.vanishingIdeal (oddClosedSupport K M) := by
  unfold oddClosedIdeal PrimeSpectrum.vanishingIdeal
  exact iInf_subtype

omit [NumberField K] in
/-- The complement has reduced structure. -/
theorem oddClosedIdeal_isRadical (M : ℕ) : (oddClosedIdeal K M).IsRadical := by
  rw [oddClosedIdeal_eq_vanishingIdeal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

/-- The reduced closed spectrum has exactly the required underlying support. -/
theorem oddClosedIdeal_zeroLocus (M : ℕ) [NeZero M] :
    PrimeSpectrum.zeroLocus (oddClosedIdeal K M : Set (𝓞 K)) = oddClosedSupport K M := by
  rw [oddClosedIdeal_eq_vanishingIdeal, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    (oddClosedSupport_isClosed K M).closure_eq]

/-- Distinct deleted primes are comaximal, as needed for the reduced
closed complement to be the product of all, not a choice of one, residue rings. -/
theorem oddClosedSupport_pairwise (M : ℕ) [NeZero M] :
    Pairwise (Function.onFun IsCoprime (fun v : oddClosedSupport K M => v.1.asIdeal)) := by
  intro v w hvw
  apply Ideal.isCoprime_of_isMaximal
  intro he
  exact hvw (Subtype.ext (PrimeSpectrum.ext he))

/-- The coordinate rings of the closed components, together with the
original quotient maps from the ring of integers. -/
noncomputable def oddClosedResidueEquiv (M : ℕ) [NeZero M] :
    (𝓞 K ⧸ oddClosedIdeal K M) ≃+* ∀ v : oddClosedSupport K M, (𝓞 K ⧸ v.1.asIdeal) := by
  classical
  let _ := Fintype.ofFinite (oddClosedSupport K M)
  exact Ideal.quotientInfRingEquivPiQuotient _ (oddClosedSupport_pairwise K M)

@[simp] theorem oddClosedResidueEquiv_mk_apply (M : ℕ) [NeZero M] (a : 𝓞 K)
    (v : oddClosedSupport K M) :
    oddClosedResidueEquiv K M (Ideal.Quotient.mk (oddClosedIdeal K M) a) v =
      Ideal.Quotient.mk v.1.asIdeal a := by
  classical
  let _ := Fintype.ofFinite (oddClosedSupport K M)
  exact Ideal.quotientInfRingEquivPiQuotient_mk_apply (oddClosedSupport_pairwise K M) a v

/-- The integer `2` is invertible on the reduced complement, since it is
nonzero in every actual residue field. -/
theorem oddClosedResidue_two_isUnit (M : ℕ) [NeZero M] :
    IsUnit (Ideal.Quotient.mk (oddClosedIdeal K M) 2) := by
  let e := oddClosedResidueEquiv K M
  let t := Ideal.Quotient.mk (oddClosedIdeal K M) 2
  have h : IsUnit (e t) := by
    apply Pi.isUnit_iff.mpr
    intro v
    change IsUnit (oddClosedResidueEquiv K M (Ideal.Quotient.mk (oddClosedIdeal K M) 2) v)
    rw [oddClosedResidueEquiv_mk_apply]
    let _ := Ideal.Quotient.field v.1.asIdeal
    exact isUnit_iff_ne_zero.mpr (fun h0 => v.2.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hu := h.map e.symm.toRingHom
  change IsUnit (e.symm (e t)) at hu
  simpa only [RingEquiv.symm_apply_apply] using hu

/-- The actual closed complement quotient map on the dyadic localization. -/
noncomputable def oddClosedQuotientMap (M : ℕ) [NeZero M] :
    Localization.Away (2 : 𝓞 K) →+* (𝓞 K ⧸ oddClosedIdeal K M) :=
  IsLocalization.Away.lift (2 : 𝓞 K) (oddClosedResidue_two_isUnit K M)

@[simp] theorem oddClosedQuotientMap_algebraMap (M : ℕ) [NeZero M] (a : 𝓞 K) :
    oddClosedQuotientMap K M (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K)) a) =
      Ideal.Quotient.mk (oddClosedIdeal K M) a :=
  IsLocalization.Away.lift_eq _ _ _

/-- The reduced complement maps by a closed immersion into the dyadic open,
since its coordinate ring map is surjective. -/
theorem oddClosedQuotientMap_surjective (M : ℕ) [NeZero M] :
    Function.Surjective (oddClosedQuotientMap K M) := by
  intro y
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap _ _ a, (oddClosedQuotientMap_algebraMap K M a).trans ha⟩

/-- The composite from the closed complement into the original spectrum
has precisely the intended odd-place image. -/
theorem oddClosedQuotientMap_range (M : ℕ) [NeZero M] :
    Set.range (PrimeSpectrum.comap ((oddClosedQuotientMap K M).comp
        (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))))) = oddClosedSupport K M := by
  have hcomp : (oddClosedQuotientMap K M).comp
      (algebraMap (𝓞 K) (Localization.Away (2 : 𝓞 K))) = Ideal.Quotient.mk (oddClosedIdeal K M) := by
    ext a
    exact oddClosedQuotientMap_algebraMap K M a
  rw [hcomp, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
    oddClosedIdeal_zeroLocus]

open AlgebraicGeometry CategoryTheory in
/-- The closed immersion of the reduced odd complement into the actual
scheme obtained by inverting `2` in the number-field ring of integers. -/
noncomputable def oddClosedImmersion (M : ℕ) [NeZero M] :
    Spec (CommRingCat.of (𝓞 K ⧸ oddClosedIdeal K M)) ⟶
      Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))) :=
  Spec.map (CommRingCat.ofHom (oddClosedQuotientMap K M))

open AlgebraicGeometry in
instance oddClosedImmersion_isClosedImmersion (M : ℕ) [NeZero M] :
    IsClosedImmersion (oddClosedImmersion K M) :=
  IsClosedImmersion.spec_of_surjective _ (oddClosedQuotientMap_surjective K M)

end ZInQ.Manuscript.RC.KatoSupport
