import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceClosedFiber

/-! The henselian traits at distinct odd places do not meet.

For original deleted odd primes `v ≠ w` of `oddClosedSupport K M`, no point of the henselian
trait `T v = Spec R^h_v` (`katoOddPlaceHensel K v`) maps under `t v = katoOddPlaceHenselToDyadic K v`
into the range of `oddPlaceImmersion K M w`.

Every prime of `R^h_v` lies in its maximal ideal, whose contraction to `𝓞_K` is the maximal ideal
`v` (`katoOddPlaceHensel_maximalIdeal_eq_map`). So every point of `T v` lies over a prime of
`𝓞_K` contained in `v`; such a prime equals the maximal ideal `w` only if `w = v`
(`mem_range_oddPlaceImmersion_iff`). -/

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- Over `Spec 𝓞_K`, the henselian trait maps by the structure map of `R^h_v`. -/
theorem katoOddPlaceHenselToDyadic_comp_dyadicToIntegers (v : oddClosedSupport K M) :
    katoOddPlaceHenselToDyadic K v ≫ dyadicToIntegers K =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (katoOddPlaceHensel K v))) := by
  rw [katoOddPlaceHenselToDyadic, katoTraitToDyadic, dyadicToIntegers, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]

/-- Every point of the henselian trait at `v` lies over a prime of `𝓞_K` contained in `v`. -/
theorem katoOddPlaceHenselToDyadic_le (v : oddClosedSupport K M)
    (y : Spec (CommRingCat.of (katoOddPlaceHensel K v))) :
    (dyadicToIntegers K (katoOddPlaceHenselToDyadic K v y)).asIdeal ≤ v.1.asIdeal := by
  have h2 : dyadicToIntegers K (katoOddPlaceHenselToDyadic K v y) =
      PrimeSpectrum.comap (algebraMap (𝓞 K) (katoOddPlaceHensel K v)) y :=
    congrArg (fun φ => φ y) (katoOddPlaceHenselToDyadic_comp_dyadicToIntegers K v)
  have hne : (maximalIdeal (katoOddPlaceHensel K v)).comap
      (algebraMap (𝓞 K) (katoOddPlaceHensel K v)) ≠ ⊤ :=
    ((maximalIdeal.isMaximal _).isPrime.comap _).ne_top
  have hv : v.1.asIdeal = (maximalIdeal (katoOddPlaceHensel K v)).comap
      (algebraMap (𝓞 K) (katoOddPlaceHensel K v)) := by
    refine (katoOddPlace_isMaximal K v).eq_of_le hne ?_
    rw [katoOddPlaceHensel_maximalIdeal_eq_map]
    exact Ideal.le_comap_map
  rw [h2]
  exact (Ideal.comap_mono (le_maximalIdeal y.isPrime.ne_top)).trans hv.symm.le

/-- Disjointness of the henselian traits from the other odd places, in the form
`hdisjT : ∀ v w, w ≠ v → ∀ y : T v, t v y ∉ Set.range (i w)` with
`T v = Spec R^h_v`, `t v = katoOddPlaceHenselToDyadic K v` and `i w = oddPlaceImmersion K M w`. -/
theorem katoOddPlaceHensel_disjoint :
    ∀ v w : oddClosedSupport K M, w ≠ v → ∀ y : Spec (CommRingCat.of (katoOddPlaceHensel K v)),
      katoOddPlaceHenselToDyadic K v y ∉ Set.range (oddPlaceImmersion K M w) := by
  intro v w hwv y hy
  rw [mem_range_oddPlaceImmersion_iff] at hy
  have hle := katoOddPlaceHenselToDyadic_le K v y
  rw [hy] at hle
  have hvw : w.1.asIdeal = v.1.asIdeal :=
    (katoOddPlace_isMaximal K w).eq_of_le (katoOddPlace_isMaximal K v).ne_top hle
  exact hwv (Subtype.ext (PrimeSpectrum.ext hvw))

end ZInQ.Manuscript.RC.KatoSupport

end
