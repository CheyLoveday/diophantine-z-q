import ZInQKernel.Contrib.OneProof.K16EtaPushClosed

/-! # `η_*` takes surjections of unramified modules to epimorphisms

`U = Spec A₀`, `A₀ = 𝓞_ℚ[1/(2M)]`, `η : Spec ℚ → U` the generic point, `Qb = AlgebraicClosure ℚ`,
`η_* = coeffFunctor Qb id`.

* `etaPts`: the geometric points `Spec Qb → Spec ℚ → U` (generic) and `Spec Ω_p → U` for the
  maximal ideals `p` of `A₀` (closed), which cover `U` (`etaPts_cover`);
* `etaPushEpiOfUnram : EtaPushEpiOfUnram M`: epimorphisms are detected on the stalks at these
  points (a conservative family, Mathlib `isConservative_pointSmallEtale`), where the stalk maps
  are surjective (`etaGeneric_stalk_surjective`, `etaClosed_stalk_surjective`).
-/

noncomputable section

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing NumberField
open StrictHenselization
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

attribute [local instance] etaAlgebra etaRpAlgebra etaAΩAlgebra

variable (M : ℕ) [NeZero M]

/-- The index of the points: `none` the generic point, `some p` the closed point `p`. -/
abbrev EtaIdx := Option (MaximalSpectrum (EtaA M))

/-- The separably closed field of each point. -/
def etaΩ : EtaIdx M → Type
  | none => EtaQb
  | some p => @etaΩp M p.asIdeal p.isMaximal

/-- Field structures. -/
instance etaΩ_field : ∀ i : EtaIdx M, Field (etaΩ M i)
  | none => inferInstanceAs (Field EtaQb)
  | some p => inferInstanceAs (Field (@etaΩp M p.asIdeal p.isMaximal))

/-- The fields are separably closed. -/
instance etaΩ_isSepClosed : ∀ i : EtaIdx M, IsSepClosed (etaΩ M i)
  | none => inferInstanceAs (IsSepClosed EtaQb)
  | some p => inferInstanceAs (IsSepClosed (@etaΩp M p.asIdeal p.isMaximal))

/-- The geometric points. -/
def etaPts : ∀ i : EtaIdx M, Spec (CommRingCat.of (etaΩ M i)) ⟶ Spec (CommRingCat.of (EtaA M))
  | none => etaGenPt M
  | some p => @nbhdGeomPoint (EtaA M) _ (@etaΩp M p.asIdeal p.isMaximal) _
      (@etaAΩAlgebra M p.asIdeal p.isMaximal)

/-- `Spec` of a ring map sends the point of a field to the kernel. -/
theorem etaSpec_map_default {R : Type} [CommRing R] (k : Type) [Field k] (φ : R →+* k) :
    ((Spec.map (CommRingCat.ofHom φ)) (default : Spec (CommRingCat.of k)) :
      PrimeSpectrum R).asIdeal = RingHom.ker φ := by
  have := ((default : Spec (CommRingCat.of k)) : PrimeSpectrum k).isPrime
  have h : ((default : Spec (CommRingCat.of k)) : PrimeSpectrum k).asIdeal = ⊥ :=
    Ideal.eq_bot_of_prime _
  show Ideal.comap φ ((default : Spec (CommRingCat.of k)) : PrimeSpectrum k).asIdeal = _
  rw [h]
  rfl

/-- **The points cover `U`.** -/
theorem etaPts_cover : ⋃ i, Set.range (etaPts M i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  have := (x : PrimeSpectrum (EtaA M)).isPrime
  rcases etaA_prime_eq_bot_or_maximal M (x : PrimeSpectrum (EtaA M)).asIdeal with h | h
  · refine ⟨none, default, ?_⟩
    apply PrimeSpectrum.ext
    change ((Spec.map (CommRingCat.ofHom ((algebraMap ℚ EtaQb).comp (algebraMap (EtaA M) ℚ)))).base
      default : PrimeSpectrum (EtaA M)).asIdeal = _
    rw [etaSpec_map_default, h, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    exact IsFractionRing.injective (EtaA M) ℚ ((algebraMap ℚ EtaQb).injective (by simpa using ha))
  · refine ⟨some ⟨_, h⟩, default, ?_⟩
    have hmax : ((x : PrimeSpectrum (EtaA M)).asIdeal).IsMaximal := h
    apply PrimeSpectrum.ext
    change ((Spec.map (CommRingCat.ofHom (algebraMap (EtaA M) (etaΩp M (x : PrimeSpectrum _).asIdeal)))).base
      default : PrimeSpectrum (EtaA M)).asIdeal = _
    rw [etaSpec_map_default]
    ext a
    rw [RingHom.mem_ker]
    change (algebraMap (ResidueField (etaRp M (x : PrimeSpectrum (EtaA M)).asIdeal)) (etaΩp M (x : PrimeSpectrum (EtaA M)).asIdeal))
      (residue (etaRp M (x : PrimeSpectrum (EtaA M)).asIdeal) (algebraMap (EtaA M) (etaRp M (x : PrimeSpectrum (EtaA M)).asIdeal) a)) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap (ResidueField (etaRp M (x : PrimeSpectrum (EtaA M)).asIdeal)) (etaΩp M (x : PrimeSpectrum (EtaA M)).asIdeal)).injective,
      residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ a

/-- **`EtaPushEpiOfUnram`** (the coefficient-sheaf statement): `η_*` takes
surjections of modules unramified at every closed point of `U` to epimorphisms. -/
theorem etaPushEpiOfUnram : EtaPushEpiOfUnram M := by
  intro N N' f hf hN _
  have hP := Scheme.isConservative_pointSmallEtale (etaPts M) (etaPts_cover M)
  rw [(hP.jointlyReflectEpimorphisms AddCommGrpCat.{0}).epi_iff]
  rintro ⟨_, ⟨i⟩⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  rcases i with _ | p
  · exact etaGeneric_stalk_surjective M f hf
  · exact @etaClosed_stalk_surjective M _ p.asIdeal p.isMaximal N N' f hf hN

end ZInQ.Contrib.K16EtaPush
