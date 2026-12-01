import ZInQKernel.Contrib.OneProof.K16ConcMilneDet
import ZInQKernel.Contrib.OneProof.HenselizationPadic
import ZInQKernel.Contrib.OneProof.K16GenFixedD
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteATwist
import ZInQKernel.Contrib.OneProof.GaloisCentralFinal

/-! # No nonzero twisted Tate vector is fixed by inertia and Frobenius at an odd place

Let `E/ℚ` be an elliptic curve with `a₁ = a₃ = 0`, `χ` the quadratic character of `ℚ(√h)` and `v` an odd place
over the prime `q`. A vector `t` of `T₂(E)` fixed, for the χ-twisted action, by the inertia subgroup and by the
Frobenius lift at `v` is zero:

* it is fixed by the whole decomposition group (`katoK16GenρT_fixed_of_inertia_frob`);
* the twist identification `T₂(E)(χ) ≅ T₂(E^h)` turns its levels into points of `E^h` over `Q̄` fixed by the
  decomposition group; their images in `Ω'` have coordinates in the decomposition field, the fraction field of the
  henselization, which embeds into `ℚ_q` (`StrictHenselization.fracHenselLift`);
* by Milne ADT I.3.3 at `q` (hypothesis `hpr`) the torsion of `E^h(ℚ_q)` is killed by one integer, so all levels
  are killed by it, and the Tate module has no torsion.

Main result: `genρT_fixed_eq_zero`.
-/

set_option autoImplicit false

open ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16CoeffSheaf IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] katoOddPlaceFracAlgebra

section Place

variable {M : ℕ} [NeZero M] (v : ↑(oddClosedSupport ℚ M))

/-- The ideal of `ℤ` corresponding to the place `v`. -/
def placeIdealZ : Ideal ℤ :=
  Ideal.map Rat.ringOfIntegersEquiv (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal

omit [NeZero M] in
theorem ringOfIntegersEquiv_mem_placeIdealZ_iff (a : NumberField.RingOfIntegers ℚ) :
    Rat.ringOfIntegersEquiv a ∈ placeIdealZ v ↔
      a ∈ (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal := by
  rw [placeIdealZ, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨b, hb, hab⟩
    exact Rat.ringOfIntegersEquiv.injective hab ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem placeIdealZ_isMaximal : (placeIdealZ v).IsMaximal :=
  have := oddClosedSupport_isMaximal ℚ v
  Ideal.map_isMaximal_of_equiv _

theorem placeIdealZ_ne_bot : placeIdealZ v ≠ ⊥ := by
  intro h
  have hM : Rat.ringOfIntegersEquiv (M : NumberField.RingOfIntegers ℚ) ∈ placeIdealZ v :=
    (ringOfIntegersEquiv_mem_placeIdealZ_iff v _).mpr v.2.1
  rw [h, Ideal.mem_bot, map_natCast, Nat.cast_eq_zero] at hM
  exact NeZero.ne M hM

/-- The rational prime under `v`. -/
def placePrime : ℕ := (Submodule.IsPrincipal.generator (placeIdealZ v)).natAbs

theorem placePrime_prime : (placePrime v).Prime := by
  have := placeIdealZ_isMaximal v
  exact Int.prime_iff_natAbs_prime.mp
    (Submodule.IsPrincipal.prime_generator_of_isPrime _ (placeIdealZ_ne_bot v))

theorem placePrime_fact : Fact (placePrime v).Prime := ⟨placePrime_prime v⟩

attribute [local instance] placePrime_fact

omit [NeZero M] in
theorem mem_iff_placePrime_dvd (a : NumberField.RingOfIntegers ℚ) :
    a ∈ (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal ↔
      ((placePrime v : ℕ) : ℤ) ∣ Rat.ringOfIntegersEquiv a := by
  rw [← ringOfIntegersEquiv_mem_placeIdealZ_iff, Submodule.IsPrincipal.mem_iff_generator_dvd, placePrime,
    Int.natAbs_dvd]

/-- `𝓞_ℚ → ℤ_[q]`. -/
def placeIntHom : NumberField.RingOfIntegers ℚ →+* ℤ_[placePrime v] :=
  (Int.castRingHom ℤ_[placePrime v]).comp Rat.ringOfIntegersEquiv.toRingHom

theorem placeIntHom_apply (a : NumberField.RingOfIntegers ℚ) :
    placeIntHom v a = ((Rat.ringOfIntegersEquiv a : ℤ) : ℤ_[placePrime v]) :=
  rfl

theorem isUnit_placeIntHom_iff (a : NumberField.RingOfIntegers ℚ) :
    IsUnit (placeIntHom v a) ↔ a ∉ (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal := by
  rw [placeIntHom_apply, PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff, isCoprime_comm,
    Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp (placePrime_prime v)).irreducible,
    mem_iff_placePrime_dvd]

/-- The local ring at `v` maps to `ℤ_[q]`. -/
def placeHom : katoOddPlaceLocalRing ℚ v →+* ℤ_[placePrime v] :=
  IsLocalization.lift (M := (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal.primeCompl)
    (S := katoOddPlaceLocalRing ℚ v) (g := placeIntHom v)
    (fun y => (isUnit_placeIntHom_iff v y).mpr (Ideal.mem_primeCompl_iff.mp y.2))

theorem placeHom_algebraMap (a : NumberField.RingOfIntegers ℚ) :
    placeHom v (algebraMap _ (katoOddPlaceLocalRing ℚ v) a) = placeIntHom v a :=
  IsLocalization.lift_eq _ a

theorem placeHom_mk'_mul (a : NumberField.RingOfIntegers ℚ)
    (s : (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal.primeCompl) :
    placeHom v (IsLocalization.mk' (katoOddPlaceLocalRing ℚ v) a s) * placeIntHom v s = placeIntHom v a := by
  rw [← placeHom_algebraMap, ← placeHom_algebraMap, ← map_mul, IsLocalization.mk'_spec]

theorem placeHom_isLocalHom : IsLocalHom (placeHom v) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal.primeCompl x
  have ha : IsUnit (placeIntHom v a) := by
    rw [← placeHom_mk'_mul v a s]
    exact hx.mul ((isUnit_placeIntHom_iff v s).mpr (Ideal.mem_primeCompl_iff.mp s.2))
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  exact Ideal.mem_primeCompl_iff.mpr ((isUnit_placeIntHom_iff v a).mp ha)

theorem placeHom_injective : Function.Injective (placeHom v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (↑v : PrimeSpectrum (NumberField.RingOfIntegers ℚ)).asIdeal.primeCompl x
  have e := placeHom_mk'_mul v a s
  rw [hx, zero_mul, placeIntHom_apply, eq_comm, Int.cast_eq_zero,
    map_eq_zero_iff _ Rat.ringOfIntegersEquiv.injective] at e
  subst e
  exact IsLocalization.mk'_zero s

/-- `ℤ_[q]` as an algebra over the local ring at `v`. -/
abbrev placeAlgebra : Algebra (katoOddPlaceLocalRing ℚ v) ℤ_[placePrime v] := (placeHom v).toAlgebra

attribute [local instance] placeAlgebra placeHom_isLocalHom

/-- The residue map of the place, as an algebra map. -/
def placeResidueMap :
    ResidueField (katoOddPlaceLocalRing ℚ v) →ₐ[katoOddPlaceLocalRing ℚ v] ResidueField ℤ_[placePrime v] :=
  { ResidueField.map (placeHom v) with
    commutes' := fun r => by
      change ResidueField.map (placeHom v) (algebraMap _ (ResidueField (katoOddPlaceLocalRing ℚ v)) r) = _
      rw [ResidueField.algebraMap_eq]
      exact ResidueField.map_residue (placeHom v) r }

/-- The fraction field of the henselization at `v` embeds into `ℚ_[q]`. -/
def placeFracHom : FractionRing (katoOddPlaceHensel ℚ v) →+* ℚ_[placePrime v] :=
  StrictHenselization.fracHenselLift (placeResidueMap v) (placeHom_injective v) ℚ_[placePrime v]
    (IsFractionRing.injective ℤ_[placePrime v] ℚ_[placePrime v])

end Place

attribute [local instance] placePrime_fact placeAlgebra placeHom_isLocalHom

variable {M : ℕ} [NeZero M] {Ω : ↑(oddClosedSupport ℚ M) → Type}
  {i1 : ∀ v, Field (Ω v)} {i2 : ∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)}
  {i3 : ∀ v, Algebra (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)}
  [i4 : ∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v)
    (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : ↑(oddClosedSupport ℚ M) → Type} {i5 : ∀ v, Field (Ω' v)}
  {i6 : ∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)}
  {i7 : ∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)}
  [i8 : ∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  {i9 : ∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)}
  [i10 : ∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [i11 : ∀ v, IsSepClosure (IsLocalRing.ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [i12 : ∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [i15 : ∀ v, IsSepClosed (Ω' v)]

open Classical in
/-- **Torsion points fixed by the decomposition group are killed by the Milne index.** A torsion point of `W` over
`Q̄` fixed by the image of the decomposition group at `v` is killed by the index of any finite-index subgroup of
`W(ℚ_q)` isomorphic to `ℤ_q` (with the classical point group, as in `MilneADT_I_3_3_printed`). -/
theorem index_nsmul_eq_zero_of_fixed (v : ↑(oddClosedSupport ℚ M)) (W : WeierstrassCurve ℚ)
    (U : AddSubgroup (W.baseChange ℚ_[placePrime v]).toAffine.Point) (eU : ↥U ≃+ (Fin 1 → ℤ_[placePrime v]))
    (P : ellPoints W Qb) (hP : ∀ δ, (katoK16GenEmb Ω Ω' v).ρ δ • P = P) {k : ℕ} (hk : k ≠ 0)
    (htor : k • P = 0) : U.index • P = 0 := by
  let iH : Algebra (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v) :=
    StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing ℚ v) (Ω v)
      (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)
  let iB : Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (FractionRing (katoOddPlaceHensel ℚ v)) :=
    StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing ℚ v) (FractionRing (katoOddPlaceLocalRing ℚ v))
  have iT : IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v)) (FractionRing (katoOddPlaceHensel ℚ v))
      (Ω' v) :=
    StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing ℚ v) (Ω v)
      (FractionRing (katoOddPlaceLocalRing ℚ v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)
  have iS : IsSepClosure (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v) :=
    StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing ℚ v) (Ω v)
      (FractionRing (katoOddPlaceLocalRing ℚ v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)
      (FractionRing (katoOddPlaceHensel ℚ v))
  have iG : IsGalois (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v) := IsSepClosure.isGalois
  have cΩ : CharZero (Ω' v) := (RingHom.charZero_iff (katoK16GenEmb Ω Ω' v).ε.injective).mp inferInstance
  have cK : CharZero (FractionRing (katoOddPlaceHensel ℚ v)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v)).injective).mpr cΩ
  let ε' : Qb →ₐ[ℚ] Ω' v := (katoK16GenEmb Ω Ω' v).ε.toRatAlgHom
  let ι : FractionRing (katoOddPlaceHensel ℚ v) →ₐ[ℚ] Ω' v :=
    (algebraMap (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v)).toRatAlgHom
  let j : FractionRing (katoOddPlaceHensel ℚ v) →ₐ[ℚ] ℚ_[placePrime v] := (placeFracHom v).toRatAlgHom
  have hε' : Function.Injective ε' := (katoK16GenEmb Ω Ω' v).ε.injective
  have hι : Function.Injective ι := (algebraMap (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v)).injective
  -- coordinates fixed by the decomposition group come from the decomposition field
  have hdesc : ∀ z : Qb, (∀ δ, (katoK16GenEmb Ω Ω' v).ρ δ z = z) → ∃ w, ι w = ε' z := by
    intro z hz
    have hfixz : ∀ τ : Gal(Ω' v/FractionRing (katoOddPlaceHensel ℚ v)), τ (ε' z) = ε' z := by
      intro τ
      have e1 := (katoK16GenEmb Ω Ω' v).hρε (katoOddPlaceDecompEquiv ℚ v (Ω v) (Ω' v) τ) z
      rw [ContinuousMulEquiv.symm_apply_apply, hz] at e1
      exact e1.symm
    have hmem : ε' z ∈ IntermediateField.fixedField
        (⊥ : IntermediateField (FractionRing (katoOddPlaceHensel ℚ v)) (Ω' v)).fixingSubgroup := by
      rw [IntermediateField.fixingSubgroup_bot]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun τ _ => hfixz τ
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp hmem
    exact ⟨w, hw⟩
  cases P with
  | zero => exact smul_zero _
  | some x y hxy =>
    have hxfix : ∀ δ, (katoK16GenEmb Ω Ω' v).ρ δ x = x ∧ (katoK16GenEmb Ω Ω' v).ρ δ y = y := by
      intro δ
      have e2 := hP δ
      change WeierstrassCurve.Affine.Point.map (↑((katoK16GenEmb Ω Ω' v).ρ δ) : Qb →ₐ[ℚ] Qb)
        (.some x y hxy) = .some x y hxy at e2
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq] at e2
      exact e2
    obtain ⟨x₀, hx₀⟩ := hdesc x fun δ => (hxfix δ).1
    obtain ⟨y₀, hy₀⟩ := hdesc y fun δ => (hxfix δ).2
    have hns : (WeierstrassCurve.Affine.baseChange W (FractionRing (katoOddPlaceHensel ℚ v))).Nonsingular x₀ y₀ :=
      (WeierstrassCurve.Affine.baseChange_nonsingular W hι x₀ y₀).mp (by
        rw [hx₀, hy₀]
        exact (WeierstrassCurve.Affine.baseChange_nonsingular W hε' x y).mpr hxy)
    have hR : WeierstrassCurve.Affine.Point.map ι (.some x₀ y₀ hns) =
        WeierstrassCurve.Affine.Point.map ε' (.some x y hxy) := by
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]
      simp only [hx₀, hy₀]
    -- transport torsion along the injective point maps
    have hRk : k • (WeierstrassCurve.Affine.Point.some x₀ y₀ hns :
        (WeierstrassCurve.Affine.baseChange W (FractionRing (katoOddPlaceHensel ℚ v))).Point) = 0 := by
      apply WeierstrassCurve.Affine.Point.map_injective ι
      rw [map_nsmul, hR, ← map_nsmul, htor, map_zero, map_zero]
    have hSk : k • WeierstrassCurve.Affine.Point.map j (.some x₀ y₀ hns) = 0 := by
      rw [← map_nsmul, hRk, map_zero]
    have hmem : U.index • WeierstrassCurve.Affine.Point.map j (.some x₀ y₀ hns) ∈ U :=
      AddSubgroup.nsmul_index_mem U _
    have hu : (⟨_, hmem⟩ : ↥U) = 0 := by
      apply eU.injective
      rw [map_zero]
      have e3 : k • eU ⟨_, hmem⟩ = 0 := by
        rw [← map_nsmul]
        convert map_zero eU using 2
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
        change k • (U.index • WeierstrassCurve.Affine.Point.map j (.some x₀ y₀ hns)) = 0
        rw [smul_comm, hSk]
        exact smul_zero _
      exact (smul_eq_zero.mp e3).resolve_left hk
    have hS0 : U.index • WeierstrassCurve.Affine.Point.map j (.some x₀ y₀ hns) = 0 :=
      congrArg Subtype.val hu
    have hR0 : U.index • (WeierstrassCurve.Affine.Point.some x₀ y₀ hns :
        (WeierstrassCurve.Affine.baseChange W (FractionRing (katoOddPlaceHensel ℚ v))).Point) = 0 := by
      apply WeierstrassCurve.Affine.Point.map_injective j
      rw [map_nsmul, hS0, map_zero]
    apply WeierstrassCurve.Affine.Point.map_injective ε'
    rw [map_nsmul, ← hR, ← map_nsmul, hR0, map_zero, map_zero]

/-- **No nonzero twisted Tate vector is fixed by inertia and Frobenius at an odd place** (given Milne ADT I.3.3 at
every prime). -/
theorem genρT_fixed_eq_zero (hpr : ∀ p : Nat.Primes, ZInQ.Contrib.GaloisPT.MilneADT_I_3_3_printed ↑p)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) (s : Qb) {h : ℚ}
    (hs : s ^ 2 = ↑h) (hs0 : s ≠ 0) (v : ↑(oddClosedSupport ℚ M)) (t : ellTate E Qb)
    (hI : ∀ σ ∈ katoOddPlaceI ℚ v (Ω v) (Ω' v), katoK16GenρT Ω Ω' E (quadChar s hs hs0) v σ t = t)
    (hΦ : katoK16GenρT Ω Ω' E (quadChar s hs hs0) v (katoK16GenΦ Ω Ω' v) t = t) :
    t = 0 := by
  classical
  have hh : h ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hs
    exact hs0 ((pow_eq_zero_iff two_ne_zero).mp hs)
  have := ExpStar.routeA_qtwist_isElliptic E hh
  have hfix := katoK16GenρT_fixed_of_inertia_frob E s hs hs0 v t hI hΦ
  have hfix' : ∀ δ, ellTateRep (ZInQ.Contrib.CloudB3RC53.qtwist E h) Qb ((katoK16GenEmb Ω Ω' v).ρ δ)
      (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t) = ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t := by
    intro δ
    rw [← ellTateQtwistEquiv_rep]
    exact congrArg _ (hfix δ)
  obtain ⟨U, hU, ⟨eU⟩⟩ := hpr ⟨placePrime v, placePrime_prime v⟩
    ((ZInQ.Contrib.CloudB3RC53.qtwist E h).baseChange ℚ_[placePrime v]) inferInstance
  have hm0 : U.index ≠ 0 := hU.index_ne_zero
  have key : ∀ n : ℕ, U.index • (↑(TauCeti.TateModule.proj n (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t)) :
      ellPoints (ZInQ.Contrib.CloudB3RC53.qtwist E h) Qb) = 0 := by
    intro n
    have htor := AddSubgroup.torsionBy.nsmul_iff.mp
      (TauCeti.TateModule.proj n (ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t)).2
    exact index_nsmul_eq_zero_of_fixed v _ U eU _
      (fun δ => by rw [← coe_proj_ellTateRep, hfix' δ]) (pow_ne_zero n two_ne_zero) htor
  have ht0 : U.index • ellTateQtwistEquiv E ha₁ ha₃ s hs hs0 t = 0 := by
    refine TauCeti.TateModule.ext fun n => ?_
    rw [map_nsmul, map_zero]
    exact Subtype.ext (by rw [AddSubgroup.coe_nsmul, key n, AddSubgroup.coe_zero])
  obtain ⟨a, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  rw [hmu, mul_nsmul'] at ht0
  have hu0 := TauCeti.TateModule.eq_zero_of_pow_nsmul_eq_zero ht0
  have hunit : IsUnit (u : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact Nat.coprime_two_left.mpr hu
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2], hunit.smul_eq_zero, LinearEquiv.map_eq_zero_iff] at hu0
  exact hu0

end ZInQ.Manuscript.RC.KatoSupport
