import ZInQKernel.Contrib.OneProof.K16EtaPushLocalDefs
import ZInQKernel.Contrib.OneProof.StrictHenselizationDVR
import ZInQKernel.Contrib.OneProof.KatoEtaleOddTrait

/-! # `η_*` on unramified modules: the local algebra at a closed point of `U`

Proofs of the statements announced in `K16EtaPushLocalDefs`.  Notation: `A₀ = 𝓞_ℚ[1/(2M)]`,
`p` a maximal ideal of `A₀`, `R_p = (A₀)_p`, `Ω_p` a separable closure of its residue field,
`R_pˢʰ` the strict henselization and `Kˢʰ = Frac R_pˢʰ`, `Qb = AlgebraicClosure ℚ`.

* `etaA_isFractionRing`, `etaA_isDomain`, `etaA_prime_eq_bot_or_maximal`: `A₀` is a Dedekind
  domain with fraction field `ℚ`; it is not a field (`1/(2M+1) ∉ A₀`), so `p ≠ ⊥`.
* `etaRp_isDVR`, `etaShp_isDomain`, `etaShp_isDVR`: `R_p` and `R_pˢʰ` are discrete valuation rings.
* `etaqp`, `etagp`, `etaKshp_isPushout`: `Kˢʰ = ℚ ⊗_{A₀} A₀ˢʰ`, since inverting the image of one
  nonzero element of `p` in the discrete valuation ring `R_pˢʰ` already gives its fraction field.
* `etaιp`, `etaιp_comp_qp`, `etaιp_isSeparable`: `Kˢʰ` is algebraic over `ℚ`, so it embeds in `Qb`
  over `ℚ`; in characteristic `0` the extension `Qb / Kˢʰ` is separable.
* `etaUnram_trivial`: an element `σ` of `Gal(Qb/ℚ)` fixing `Kˢʰ` lies in the inertia group of the
  integral closure `O` of `R_pˢʰ` in `Qb` (T2).  With `ℓ` the residue characteristic of `p` and
  `P` the trace on the integral closure of `ℤ` of the maximal ideal of `O`, `σ` is in the
  inertia group at `P`, so it acts trivially on every module unramified outside `2M`.
-/

noncomputable section

namespace ZInQ.Contrib.K16EtaPush

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField StrictHenselization
open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.HochschildSerre ZInQ.Contrib.K16CoeffSheaf
open ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaAlgebra etaRpAlgebra etaAΩAlgebra

variable (M : ℕ) [NeZero M]

/-! ### The ring `A₀` -/

/-- `𝓞_ℚ → A₀ → ℚ` is the inclusion `𝓞_ℚ → ℚ`. -/
instance etaA_isScalarTower : IsScalarTower (𝓞 ℚ) (EtaA M) ℚ :=
  IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.Away.lift_eq _ _ x).symm)

instance etaA_isFractionRing : IsFractionRing (EtaA M) ℚ :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) _ _

instance etaA_isDomain : IsDomain (EtaA M) :=
  (IsFractionRing.injective (EtaA M) ℚ).isDomain _

theorem etaTwoM_ne_zero : ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) ≠ 0 := by
  intro h
  have h1 := congrArg (algebraMap (𝓞 ℚ) ℚ) h
  rw [map_mul, map_ofNat, map_natCast, map_zero] at h1
  exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M)) h1

/-- Every element of `𝓞_ℚ` is an integer. -/
theorem etaInt_surj (a : 𝓞 ℚ) : ∃ n : ℤ, (n : 𝓞 ℚ) = a :=
  ⟨Rat.ringOfIntegersEquiv a, (map_intCast Rat.ringOfIntegersEquiv.symm _).symm.trans
    (Rat.ringOfIntegersEquiv.symm_apply_apply a)⟩

omit [NeZero M] in
/-- Ring maps out of `A₀` are unique. -/
theorem etaA_ringHom_ext {T : Type*} [CommRing T] (f g : EtaA M →+* T) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
  ext a
  obtain ⟨n, rfl⟩ := etaInt_surj a
  simp only [map_intCast]

instance etaA_isDedekindDomain : IsDedekindDomain (EtaA M) :=
  IsLocalization.isDedekindDomain (𝓞 ℚ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (etaTwoM_ne_zero M)) (EtaA M)

theorem etaA_prime_eq_bot_or_maximal (q : Ideal (EtaA M)) [q.IsPrime] : q = ⊥ ∨ q.IsMaximal := by
  by_cases h : q = ⊥
  · exact Or.inl h
  · exact Or.inr (Ideal.IsPrime.isMaximal inferInstance h)

/-- `A₀` is not a field: `2M + 1` is not invertible in it. -/
theorem etaA_not_isField : ¬ IsField (EtaA M) := by
  intro hF
  have hu : ((2 * (M : ℤ) + 1 : ℤ) : EtaA M) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap (EtaA M) ℚ) h0
    rw [map_intCast, map_zero] at h1
    have h2 : (2 * (M : ℤ) + 1 : ℤ) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨v, hv⟩ := hF.mul_inv_cancel hu
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hav⟩ :=
    IsLocalization.surj (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) v
  change v * algebraMap (𝓞 ℚ) (EtaA M) (((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) ^ k) =
    algebraMap (𝓞 ℚ) (EtaA M) a at hav
  have h1 : algebraMap (𝓞 ℚ) (EtaA M) (((2 * (M : ℤ) + 1 : ℤ) : 𝓞 ℚ) * a) =
      algebraMap (𝓞 ℚ) (EtaA M) (((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) ^ k) := by
    rw [map_mul, ← hav, map_intCast, ← mul_assoc, hv, one_mul]
  have h2 := IsLocalization.injective (EtaA M)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (etaTwoM_ne_zero M)) h1
  have h3 := congrArg Rat.ringOfIntegersEquiv h2
  rw [map_mul, map_intCast, map_pow, map_mul, map_ofNat, map_natCast] at h3
  have hcop : IsCoprime (2 * (M : ℤ) + 1) ((2 * (M : ℤ)) ^ k) :=
    IsCoprime.pow_right ⟨1, -1, by ring⟩
  have hunit := hcop.isUnit_of_dvd' (dvd_refl _) ⟨_, h3.symm⟩
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases Int.isUnit_iff.mp hunit with h | h <;> omega

variable (p : Ideal (EtaA M)) [p.IsMaximal]

theorem etaA_maximal_ne_bot : p ≠ ⊥ := by
  rintro rfl
  exact etaA_not_isField M (Ring.isField_iff_maximal_bot.mpr ‹_›)

/-! ### `R_p` and `R_pˢʰ` -/

instance etaRp_isDomain : IsDomain (etaRp M p) :=
  IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors

instance etaRp_isDVR : IsDiscreteValuationRing (etaRp M p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (EtaA M)
    (etaA_maximal_ne_bot M p) _

instance etaRp_residueTower :
    IsScalarTower (etaRp M p) (ResidueField (etaRp M p)) (etaΩp M p) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance etaA_Rp_Ω_tower : IsScalarTower (EtaA M) (etaRp M p) (etaΩp M p) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance etaShp_isDomain : IsDomain (etaShp M p) := inferInstance

instance etaShp_isDVR : IsDiscreteValuationRing (etaShp M p) := inferInstance

/-- `A₀ → Kˢʰ` is injective. -/
theorem etaA_Ksh_injective :
    Function.Injective ((algebraMap (etaShp M p) (etaKshp M p)).comp
      ((algebraMap (etaRp M p) (etaShp M p)).comp (algebraMap (EtaA M) (etaRp M p)))) :=
  (IsFractionRing.injective (etaShp M p) (etaKshp M p)).comp
    ((StrictHenselization.algebraMap_injective (K := etaΩp M p)).comp
      (IsLocalization.injective (etaRp M p) p.primeCompl_le_nonZeroDivisors))

instance etaKshp_charZero : CharZero (etaKshp M p) :=
  have : CharZero (EtaA M) := (algebraMap (EtaA M) ℚ).charZero
  charZero_of_injective_ringHom (etaA_Ksh_injective M p)

/-! ### The pushout square -/

/-- `ℚ → Kˢʰ`. -/
def etaqp : ℚ →+* etaKshp M p := algebraMap ℚ (etaKshp M p)

/-- `A₀ˢʰ ≅ R_pˢʰ → Kˢʰ`. -/
def etagp : StrictHenselization (EtaA M) (etaΩp M p) →+* etaKshp M p :=
  (algebraMap (etaShp M p) (etaKshp M p)).comp
    (strictLocalizationEquiv (R := etaRp M p) p.primeCompl (etaΩp M p)).toRingHom

theorem etaKshp_isPushout :
    IsPushout (CommRingCat.ofHom (algebraMap (EtaA M) ℚ))
      (CommRingCat.ofHom (algebraMap (EtaA M) (StrictHenselization (EtaA M) (etaΩp M p))))
      (CommRingCat.ofHom (etaqp M p)) (CommRingCat.ofHom (etagp M p)) := by
  obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (etaA_maximal_ne_bot M p)
  let e := strictLocalizationEquiv (R := etaRp M p) p.primeCompl (etaΩp M p)
  let f : EtaA M →+* StrictHenselization (EtaA M) (etaΩp M p) := algebraMap _ _
  let t' : etaShp M p := algebraMap (etaRp M p) (etaShp M p) (algebraMap (EtaA M) (etaRp M p) x)
  have hft : f x = e.symm t' := by
    rw [RingEquiv.eq_symm_apply]
    exact strictLocalizationEquiv_algebraMap p.primeCompl (etaΩp M p) x
  have ht0 : t' ≠ 0 := by
    intro h
    apply hx0
    apply IsLocalization.injective (etaRp M p) p.primeCompl_le_nonZeroDivisors
    apply StrictHenselization.algebraMap_injective (K := etaΩp M p)
    rw [map_zero, map_zero]
    exact h
  have hres : residue (etaRp M p) (algebraMap (EtaA M) (etaRp M p) x) = 0 :=
    (residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (etaRp M p) p x).mpr hxp)
  have htu : ¬ IsUnit t' := by
    intro hu
    apply (hu.map (toK : etaShp M p →+* etaΩp M p)).ne_zero
    rw [toK_algebraMap]
    change algebraMap (ResidueField (etaRp M p)) (etaΩp M p)
      (residue (etaRp M p) (algebraMap (EtaA M) (etaRp M p) x)) = 0
    rw [hres, map_zero]
  have : IsLocalization (Submonoid.powers t') (etaKshp M p) :=
    isLocalizationAway_fractionRing_of_dvr t' ht0 htu
  let : Algebra (StrictHenselization (EtaA M) (etaΩp M p)) (etaKshp M p) := (etagp M p).toAlgebra
  have hpow : IsLocalization ((Submonoid.powers x).map f) (etaKshp M p) := by
    rw [Submonoid.map_powers, hft, ← Submonoid.map_powers]
    exact IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers t') _ e.symm
  have H : (etaqp M p).comp (algebraMap (EtaA M) ℚ) =
      (algebraMap (StrictHenselization (EtaA M) (etaΩp M p)) (etaKshp M p)).comp f :=
    etaA_ringHom_ext M _ _
  have hN : IsLocalization ((nonZeroDivisors (EtaA M)).map f) (etaKshp M p) := by
    refine IsLocalization.of_le ((Submonoid.powers x).map f) _
      (Submonoid.monotone_map (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h1 := congrArg (fun φ : EtaA M →+* etaKshp M p => φ s) H
    simp only [RingHom.comp_apply] at h1
    rw [← h1]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs).isUnit.map (etaqp M p)
  exact (CommRingCat.isPushout_of_isLocalization f (etaqp M p) H (nonZeroDivisors (EtaA M))).flip

/-! ### The embedding `Kˢʰ → Qb` -/

/-- `R_p → ℚ`, extending `A₀ → ℚ`. -/
theorem etaRp_units (y : p.primeCompl) : IsUnit (algebraMap (EtaA M) ℚ y) :=
  (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (p.primeCompl_le_nonZeroDivisors y.2)).isUnit

/-- The structure map `R_p → ℚ`. -/
abbrev etaRpRatAlgebra : Algebra (etaRp M p) ℚ :=
  (IsLocalization.lift (M := p.primeCompl) (S := etaRp M p) (etaRp_units M p)).toAlgebra

attribute [local instance] etaRpRatAlgebra

omit [NeZero M] in
/-- Ring maps out of `R_p` are unique. -/
theorem etaRp_ringHom_ext {T : Type*} [CommRing T] (f g : etaRp M p →+* T) : f = g :=
  IsLocalization.ringHom_ext p.primeCompl (etaA_ringHom_ext M _ _)

theorem etaRp_Q_Ksh_tower : IsScalarTower (etaRp M p) ℚ (etaKshp M p) :=
  IsScalarTower.of_algebraMap_eq' (etaRp_ringHom_ext M p _ _)

attribute [local instance] etaRp_Q_Ksh_tower

instance etaKshp_isAlgebraic : Algebra.IsAlgebraic ℚ (etaKshp M p) :=
  StrictHenselizationGalois.isAlgebraic (etaRp M p) (etaΩp M p) ℚ (etaKshp M p)

/-- `Kˢʰ → Qb` over `ℚ`. -/
def etaιp : etaKshp M p →+* AlgebraicClosure ℚ :=
  (IsAlgClosed.lift (M := AlgebraicClosure ℚ) (R := ℚ) (S := etaKshp M p)).toRingHom

theorem etaιp_comp_qp : (etaιp M p).comp (etaqp M p) = algebraMap ℚ (AlgebraicClosure ℚ) :=
  RingHom.ext_rat _ _

/-- `Qb` as a `Kˢʰ`-algebra through `etaιp`. -/
abbrev etaιpAlgebra : Algebra (etaKshp M p) (AlgebraicClosure ℚ) := (etaιp M p).toAlgebra

theorem etaιp_isSeparable :
    letI := (etaιp M p).toAlgebra
    Algebra.IsSeparable (etaKshp M p) (AlgebraicClosure ℚ) := by
  let := etaιpAlgebra M p
  have : IsScalarTower ℚ (etaKshp M p) (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic (etaKshp M p) (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (etaKshp M p)
  infer_instance

/-! ### The residue characteristic -/

theorem etaResidueChar_prime : (ringChar (ResidueField (etaRp M p))).Prime := by
  obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (etaA_maximal_ne_bot M p)
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hxa⟩ :=
    IsLocalization.surj (Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) x
  change x * algebraMap (𝓞 ℚ) (EtaA M) (((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)) ^ k) =
    algebraMap (𝓞 ℚ) (EtaA M) a at hxa
  obtain ⟨n, rfl⟩ := etaInt_surj a
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, map_zero] at hxa
    exact hx0 (((IsLocalization.map_units (EtaA M)
      (⟨_, k, rfl⟩ : Submonoid.powers ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))).mul_left_eq_zero).mp hxa)
  have hnp : (n : EtaA M) ∈ p := by
    rw [← map_intCast (algebraMap (𝓞 ℚ) (EtaA M)), ← hxa]
    exact p.mul_mem_right _ hxp
  have hnκ : ((n : ℤ) : ResidueField (etaRp M p)) = 0 := by
    have h1 := (residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (etaRp M p) p _).mpr hnp)
    rwa [map_intCast, map_intCast] at h1
  have hdvd := (CharP.intCast_eq_zero_iff (ResidueField (etaRp M p))
    (ringChar (ResidueField (etaRp M p))) n).mp hnκ
  rcases CharP.char_is_prime_or_zero (ResidueField (etaRp M p))
      (ringChar (ResidueField (etaRp M p))) with h | h
  · exact h
  · rw [h, Nat.cast_zero, zero_dvd_iff] at hdvd
    exact absurd hdvd hn0

omit [NeZero M] in
theorem etaResidueChar_not_dvd : ¬ ringChar (ResidueField (etaRp M p)) ∣ 2 * M := by
  intro h
  have h0 : ((2 * M : ℕ) : ResidueField (etaRp M p)) = 0 := (ringChar.spec _ _).mpr h
  have hu : IsUnit (algebraMap (𝓞 ℚ) (EtaA M) ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu' := (hu.map (algebraMap (EtaA M) (etaRp M p))).map (residue (etaRp M p))
  simp only [map_mul, map_ofNat, map_natCast] at hu'
  rw [Nat.cast_mul, Nat.cast_ofNat] at h0
  rw [h0] at hu'
  exact not_isUnit_zero hu'

/-! ### Inertia -/

/-- `R_pˢʰ → Kˢʰ → Qb`. -/
abbrev etaShQbAlgebra : Algebra (etaShp M p) (AlgebraicClosure ℚ) :=
  ((etaιp M p).comp (algebraMap (etaShp M p) (etaKshp M p))).toAlgebra

attribute [local instance] etaιpAlgebra etaShQbAlgebra

theorem etaSh_Ksh_Qb_tower : IsScalarTower (etaShp M p) (etaKshp M p) (AlgebraicClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq' rfl

theorem etaQ_Ksh_Qb_tower : IsScalarTower ℚ (etaKshp M p) (AlgebraicClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem etaKshp_Qb_isSepClosure : IsSepClosure (etaKshp M p) (AlgebraicClosure ℚ) :=
  ⟨inferInstance, etaιp_isSeparable M p⟩

attribute [local instance] etaSh_Ksh_Qb_tower etaQ_Ksh_Qb_tower etaKshp_Qb_isSepClosure

theorem etaUnram_trivial (σ : Gal(AlgebraicClosure ℚ/ℚ)) (hσ : ∀ x, σ (etaιp M p x) = etaιp M p x)
    (N : DiscreteModCat Gal(AlgebraicClosure ℚ/ℚ)) (hN : EtaUnramOutside M N) :
    (ObjectProperty.FullSubcategory.obj N).ρ σ = 1 := by
  have hτ : σ ∈ (AlgEquiv.restrictScalarsHom ℚ :
      Gal(AlgebraicClosure ℚ/etaKshp M p) →* Gal(AlgebraicClosure ℚ/ℚ)).range :=
    ⟨{ σ.toRingEquiv with commutes' := hσ }, AlgEquiv.ext fun _ => rfl⟩
  obtain ⟨hD, hI⟩ := (StrictHenselizationGalois.mem_range_iff (etaRp M p) (etaΩp M p) ℚ
    (etaKshp M p) (AlgebraicClosure ℚ) σ).mp hτ
  set O := StrictHenselizationGalois.integralClosureValuationSubring (etaRp M p) (etaΩp M p)
    (etaKshp M p) (AlgebraicClosure ℚ) with hOdef
  have hres : ∀ z : ResidueField O, (⟨σ, hD⟩ : O.decompositionSubgroup ℚ) • z = z := by
    rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker] at hI
    exact fun z => congrArg (fun e : RingAut _ => e z) hI
  -- integral elements over `ℤ` lie in `O`
  have hO : ∀ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (integralClosure ℤ (AlgebraicClosure ℚ)).val.toRingHom y ∈ O := by
    intro y
    obtain ⟨q, hq, hqy⟩ := y.2
    refine (StrictHenselizationGalois.mem_integralClosureValuationSubring_iff (etaRp M p)
      (etaΩp M p) (etaKshp M p) (AlgebraicClosure ℚ) _).mpr
      ⟨q.map (Int.castRingHom (etaShp M p)), hq.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap (etaShp M p) (AlgebraicClosure ℚ)).comp
      (Int.castRingHom (etaShp M p)) = algebraMap ℤ (AlgebraicClosure ℚ) from
      RingHom.ext_int _ _]
    exact hqy
  let φ : integralClosure ℤ (AlgebraicClosure ℚ) →+* O :=
    (integralClosure ℤ (AlgebraicClosure ℚ)).val.toRingHom.codRestrict O hO
  let P : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)) := (maximalIdeal O).comap φ
  have hP : P.IsPrime := inferInstance
  have hℓ0 : ((ringChar (ResidueField (etaRp M p)) : ℕ) : ResidueField (etaRp M p)) = 0 :=
    ringChar.Nat.cast_ringChar
  have hℓSh : ¬ IsUnit ((ringChar (ResidueField (etaRp M p)) : ℕ) : etaShp M p) := by
    intro hu
    apply (hu.map (toK : etaShp M p →+* etaΩp M p)).ne_zero
    rw [map_natCast, ← map_natCast (algebraMap (ResidueField (etaRp M p)) (etaΩp M p)), hℓ0,
      map_zero]
  have hℓO : ¬ IsUnit ((ringChar (ResidueField (etaRp M p)) : ℕ) : O) := by
    intro hu
    rw [← map_natCast (StrictHenselizationGalois.toO (etaRp M p) (etaΩp M p) (etaKshp M p)
      (AlgebraicClosure ℚ))] at hu
    exact hℓSh (IsUnit.of_map _ _ hu)
  have hℓ := etaResidueChar_prime M p
  have hcomap : P.comap (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) =
      Ideal.span {((ringChar (ResidueField (etaRp M p)) : ℕ) : ℤ)} := by
    have hmax : (Ideal.span {((ringChar (ResidueField (etaRp M p)) : ℕ) : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hℓ).irreducible
    refine (hmax.eq_of_le ?_ ?_).symm
    · exact (Ideal.IsPrime.comap (algebraMap ℤ _) (hK := hP)).ne_top
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
        Ideal.mem_comap, map_natCast, map_natCast]
      exact (mem_maximalIdeal _).mpr hℓO
  have hfix : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ),
      ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
        (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ∈ P := by
    intro x
    have hint : IsIntegral ℤ (σ (x : AlgebraicClosure ℚ)) := by
      obtain ⟨q, hq, hqx⟩ := x.2
      refine ⟨q, hq, ?_⟩
      have h1 := Polynomial.hom_eval₂ q (algebraMap ℤ (AlgebraicClosure ℚ))
        (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (x : AlgebraicClosure ℚ)
      rw [hqx, map_zero, show (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp
        (algebraMap ℤ (AlgebraicClosure ℚ)) = algebraMap ℤ (AlgebraicClosure ℚ) from
        RingHom.ext_int _ _] at h1
      exact h1.symm
    refine ⟨⟨σ x, hint⟩, rfl, ?_⟩
    rw [Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq]
    change residue O (φ ⟨σ x, hint⟩) = residue O (φ x)
    have h2 : φ ⟨σ x, hint⟩ = (⟨σ, hD⟩ : O.decompositionSubgroup ℚ) • φ x := Subtype.ext rfl
    rw [h2, ResidueField.residue_smul, hres]
  exact hN _ hℓ (etaResidueChar_not_dvd M p) P hP hcomap σ hfix

end ZInQ.Contrib.K16EtaPush
