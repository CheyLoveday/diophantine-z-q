import ZInQKernel.Contrib.OneProof.EtaleGaloisCanonicalMap

/-! # Unramified number fields give finite étale covers of `Spec ℤ[1/a]`

Let `a ≠ 0` be an integer and `L` a number field such that every prime of `𝓞_L` over a rational
prime `p ∤ a` has ramification index `1` (`UnramOutsideInt a L`). Put
`B = 𝓞_L[1/a]` (`unramRing a L`, the localization of `𝓞_L` at the powers of `a`).

* `etale_unramRing`: `ℤ[1/a] → B` is étale. Proof: every prime `q` of `𝓞_L` not containing `a` is
  unramified over `ℤ` (`isUnramifiedAt_of_not_mem`, from `Ideal.ramificationIdx_eq_one_iff`), so
  `ℤ → B` is formally unramified; it is flat (a localization of the free `ℤ`-module `𝓞_L`) and of
  finite presentation, hence étale; base change to `ℤ[1/a]` (`FormallyEtale.localization_base`).
* `surjective_unramRing`: `Spec B → Spec ℤ[1/a]` is surjective (`B` is integral over `ℤ[1/a]` and
  the structure map is injective).
* `fix_of_fix_unramRing`: for `L ⊂ ℚ̄` finite and normal, if `σ ∈ Gal(ℚ̄/ℚ)` fixes the image of a
  ring map `B → ℚ̄` pointwise, then `σ` fixes `L` pointwise.
* `unramOutsideInt_of_unramifiedOutside`: the condition `ellUnramifiedOutsideField L S` of the
  tree gives `UnramOutsideInt a L` whenever every prime factor of `a` lies in `S`.
-/

open CategoryTheory AlgebraicGeometry NumberField

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

section Unram

variable (a : ℤ) (L : Type) [Field L] [NumberField L]

abbrev unramRing : Type :=
  Localization (Algebra.algebraMapSubmonoid (𝓞 L) (Submonoid.powers a))

def UnramOutsideInt : Prop :=
  ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a → ∀ P : Ideal (𝓞 L), P.IsPrime →
    P.LiesOver (Ideal.span {(p : ℤ)}) → P.ramificationIdx ℤ = 1

theorem int_prime_ideal (P : Ideal ℤ) [hP : P.IsPrime] (h : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ P = Ideal.span {(p : ℤ)} := by
  have hg0 := Ideal.span_singleton_generator P
  set g := Submodule.IsPrincipal.generator P
  have hg : g ≠ 0 := by
    rintro hg
    rw [hg, Ideal.span_singleton_eq_bot.2 rfl] at hg0
    exact h hg0.symm
  rw [← hg0] at hP
  have hpr : Prime g := (Ideal.span_singleton_prime hg).1 hP
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.1 hpr, ?_⟩
  rw [← hg0, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs g

variable {a L}

theorem isUnramifiedAt_of_not_mem (hL : UnramOutsideInt a L) (q : Ideal (𝓞 L)) [hq : q.IsPrime]
    (hqa : algebraMap ℤ (𝓞 L) a ∉ q) : Algebra.IsUnramifiedAt ℤ q := by
  rw [← Ideal.ramificationIdx_eq_one_iff]
  by_cases h0 : q = ⊥
  · subst h0
    exact Ideal.ramificationIdx_bot_eq_one ℤ
  · have hne : Ideal.under ℤ q ≠ ⊥ := fun h => h0 (Ideal.eq_bot_of_under_eq_bot h)
    obtain ⟨p, hp, hP⟩ := int_prime_ideal (Ideal.under ℤ q) hne
    refine hL p hp ?_ q hq ⟨hP.symm⟩
    intro hdvd
    apply hqa
    have : a ∈ Ideal.under ℤ q := by
      rw [hP]
      exact Ideal.mem_span_singleton.2 hdvd
    exact this

theorem formallyUnramified_away (hL : UnramOutsideInt a L) :
    Algebra.FormallyUnramified ℤ (Localization.Away (algebraMap ℤ (𝓞 L) a)) := by
  rw [← Algebra.basicOpen_subset_unramifiedLocus_iff]
  intro q hq
  exact isUnramifiedAt_of_not_mem hL q.asIdeal hq

variable (a L)

omit [NumberField L] in
theorem isLocalization_unramRing :
    IsLocalization (Submonoid.powers (algebraMap ℤ (𝓞 L) a)) (unramRing a L) := by
  rw [← Submonoid.map_powers]
  exact Localization.isLocalization


theorem unramSubmonoid_le (ha : a ≠ 0) :
    Algebra.algebraMapSubmonoid (𝓞 L) (Submonoid.powers a) ≤ nonZeroDivisors (𝓞 L) := by
  rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  exact powers_le_nonZeroDivisors_of_noZeroDivisors
    (by rwa [Ne, map_eq_zero_iff _ (algebraMap ℤ (𝓞 L)).injective_int])

theorem isDomain_unramRing (ha : a ≠ 0) : IsDomain (unramRing a L) := by
  exact IsLocalization.isDomain_localization (unramSubmonoid_le a L ha)

theorem flat_unramRing : Module.Flat ℤ (unramRing a L) := by
  have : Module.Flat (𝓞 L) (unramRing a L) := IsLocalization.flat _
    (Algebra.algebraMapSubmonoid (𝓞 L) (Submonoid.powers a))
  exact Module.Flat.trans ℤ (𝓞 L) (unramRing a L)

theorem finitePresentation_unramRing : Algebra.FinitePresentation ℤ (unramRing a L) := by
  have : Algebra.FinitePresentation ℤ (𝓞 L) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := isLocalization_unramRing a L
  have : Algebra.FiniteType (𝓞 L) (unramRing a L) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap ℤ (𝓞 L) a)) _
  have : Algebra.FinitePresentation (𝓞 L) (unramRing a L) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact Algebra.FinitePresentation.trans ℤ (𝓞 L) (unramRing a L)

variable {a L}

theorem etale_int_unramRing (hL : UnramOutsideInt a L) : Algebra.Etale ℤ (unramRing a L) := by
  have := isLocalization_unramRing a L
  have := formallyUnramified_away hL
  have : Algebra.FormallyUnramified ℤ (unramRing a L) := Algebra.FormallyUnramified.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers (algebraMap ℤ (𝓞 L) a))
      (Localization.Away (algebraMap ℤ (𝓞 L) a)) (unramRing a L)).restrictScalars ℤ)
  have := flat_unramRing a L
  have := finitePresentation_unramRing a L
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem etale_unramRing (hL : UnramOutsideInt a L) :
    Algebra.Etale (Localization.Away a) (unramRing a L) := by
  have := etale_int_unramRing hL
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away a)
    (A := unramRing a L) (RingHom.ext_int _ _)
  have : Algebra.FormallyEtale (Localization.Away a) (unramRing a L) :=
    Algebra.FormallyEtale.localization_base (Submonoid.powers a)
  have : Module.Finite (Localization.Away a) (unramRing a L) :=
    Module.Finite.of_isLocalization ℤ (𝓞 L) (Submonoid.powers a)
  have : Algebra.FinitePresentation (Localization.Away a) (unramRing a L) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  constructor <;> infer_instance

variable (a L)

theorem injective_unramRing (ha : a ≠ 0) :
    Function.Injective (algebraMap (Localization.Away a) (unramRing a L)) := by
  have := isDomain_unramRing a L ha
  have hZ : Function.Injective (algebraMap ℤ (unramRing a L)) := by
    rw [IsScalarTower.algebraMap_eq ℤ (𝓞 L) (unramRing a L), RingHom.coe_comp]
    exact (IsLocalization.injective (unramRing a L) (unramSubmonoid_le a L ha)).comp
      (algebraMap ℤ (𝓞 L)).injective_int
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x
  have h1 := IsLocalization.mk'_spec (Localization.Away a) r m
  have h2 : algebraMap ℤ (unramRing a L) r = 0 := by
    rw [IsScalarTower.algebraMap_apply ℤ (Localization.Away a) (unramRing a L), ← h1, map_mul, hx,
      zero_mul]
  rw [map_eq_zero_iff _ hZ] at h2
  subst h2
  exact IsLocalization.mk'_zero m

theorem surjective_unramRing (ha : a ≠ 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap (Localization.Away a) (unramRing a L))) := by
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Localization.Away a)
    (A := unramRing a L) (RingHom.ext_int _ _)
  have : Module.Finite (Localization.Away a) (unramRing a L) :=
    Module.Finite.of_isLocalization ℤ (𝓞 L) (Submonoid.powers a)
  intro P
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
    (⊥ : Ideal (unramRing a L)) (by
    change Ideal.comap (algebraMap (Localization.Away a) (unramRing a L)) ⊥ ≤ _
    rw [Ideal.comap_bot_of_injective (algebraMap (Localization.Away a) (unramRing a L))
      (injective_unramRing a L ha)]
    exact bot_le)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

variable {a L}

theorem etale_spec_unramRing (hL : UnramOutsideInt a L) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) (unramRing a L)))) := by
  have := etale_unramRing hL
  exact HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)

variable (a L)

theorem surjective_spec_unramRing (ha : a ≠ 0) :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) (unramRing a L)))) :=
  (surjective_iff _).2 (surjective_unramRing a L ha)

end Unram

section Fix

open ZInQ.Contrib.GaloisPT


theorem fix_of_fix_unramRing (a : ℤ) (L : IntermediateField ℚ Qbar) [FiniteDimensional ℚ L]
    [Normal ℚ L] [NumberField L] (χ : unramRing a L →+* Qbar) (σ : Qbar ≃ₐ[ℚ] Qbar)
    (hσ : ∀ b, σ (χ b) = χ b) (x : Qbar) (hx : x ∈ L) : σ x = x := by
  set ψ0 : 𝓞 L →+* Qbar := χ.comp (algebraMap (𝓞 L) (unramRing a L)) with hψ0
  have hinj : Function.Injective ψ0 := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hker : RingHom.ker ψ0 = ⊥ := by
      apply Ideal.eq_bot_of_under_eq_bot (R := ℤ)
      rw [eq_bot_iff]
      intro n hn
      change ψ0 (algebraMap ℤ (𝓞 L) n) = 0 at hn
      rw [eq_intCast (algebraMap ℤ (𝓞 L)) n, map_intCast, Int.cast_eq_zero] at hn
      rw [Ideal.mem_bot]
      exact hn
    exact (RingHom.injective_iff_ker_eq_bot ψ0).2 hker |>.eq_iff.1 (hy.trans (map_zero ψ0).symm)
  set ψ : L →+* Qbar := IsFractionRing.lift hinj with hψ
  have hext : (σ : Qbar →+* Qbar).comp ψ = ψ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 L))
    ext y
    simp only [RingHom.comp_apply, hψ, IsFractionRing.lift_algebraMap, hψ0]
    exact hσ _
  have hr := AlgHom.fieldRange_of_normal (E := L) ψ.toRatAlgHom
  rw [← hr] at hx
  obtain ⟨y, rfl⟩ := hx
  exact congrArg (fun f => f y) hext

/-- The tree's condition "unramified outside `S`" (`ellUnramifiedOutsideField`) gives
`UnramOutsideInt a L` when every prime of `S` divides `a`. -/
theorem unramOutsideInt_of_unramifiedOutside (a : ℤ) (S : Finset ℕ) (L : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ L] [NumberField L]
    (h : ZInQ.Manuscript.RC.Even.ellUnramifiedOutsideField L S)
    (hS : ∀ p ∈ S, (p : ℤ) ∣ a) : UnramOutsideInt a L :=
  fun p hp hpa P hP hPo => h p hp (fun hpS => hpa (hS p hpS)) P hP hPo

/-- Every prime of `k16S M` (the prime factors of `2M`) divides `2M` in `ℤ`. -/
theorem k16S_dvd (M : ℕ) (p : ℕ) (hp : p ∈ ZInQ.Contrib.MilneII29Printed.k16S M) :
    (p : ℤ) ∣ 2 * (M : ℤ) := by
  have h := Nat.dvd_of_mem_primeFactors hp
  exact_mod_cast h

end Fix

end ZInQ.Contrib.EtaleGaloisComparison
