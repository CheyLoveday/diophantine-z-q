import ZInQKernel.Contrib.OneProof.KatoEtaleC2Trace

/-! # The cyclotomic `2`-tower is finite étale outside `2`

For `n : ℕ` let `Kn n = ℚ(ζ_{2^{n+2}})`. We show that `𝓞 ℚ[1/s] ⟶ 𝓞 (Kn n)[1/s]` is finite étale
for `s = 2` and `s = 2M`, and instantiate the C2 trace squares of `KatoEtaleC2Trace` with
`K = ℚ`, `K' = Kn n`.

Étaleness: `𝓞 (Kn n) = ℤ[ζ]` has the power basis `1, ζ, …, ζ^{φ(N)-1}` (`N = 2^{n+2}`), so
`𝓞 (Kn n) ≅ 𝓞 ℚ[X]/(Φ_N)`. From `X^N - 1 = Φ_N h` one gets
`Φ_N' (X h) + Φ_N (X h' - N h) = N = 2^{n+2}`, so `(Φ_N, 2t)` is a standard étale pair over
`𝓞 ℚ` and `𝓞 (Kn n)[1/(2t)]` is standard étale over `𝓞 ℚ`; cancel the étale `𝓞 ℚ ⟶ 𝓞 ℚ[1/(2t)]`.
Finiteness: localize the finite `𝓞 ℚ ⟶ 𝓞 (Kn n)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- The `n`-th layer `ℚ(ζ_{2^{n+2}})` of the cyclotomic `2`-tower. -/
abbrev Kn (n : ℕ) : Type := CyclotomicField (2 ^ (n + 2)) ℚ

/-- `Kn n` is a `2^{n+2}`-th cyclotomic extension of `ℚ` (for the canonical `ℚ`-algebra). -/
instance katoCycIsCyclotomicExtension (n : ℕ) : IsCyclotomicExtension {2 ^ (n + 2)} ℚ (Kn n) :=
  CyclotomicField.isCyclotomicExtension _ _

section Integral

variable (n : ℕ)

/-- The primitive `2^{n+2}`-th root of unity `ζ ∈ 𝓞 (Kn n)`. -/
def katoCycZeta : 𝓞 (Kn n) :=
  (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).toInteger

theorem katoCycZeta_aeval :
    aeval (katoCycZeta n) (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).toInteger_isPrimitiveRoot.isRoot_cyclotomic
    (by positivity)

theorem katoCycZeta_eval₂ : eval₂ (↑(Algebra.ofId (𝓞 ℚ) (𝓞 (Kn n)))) (katoCycZeta n)
    (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) = 0 :=
  katoCycZeta_aeval n

/-- `𝓞 ℚ[X]/(Φ_N) ⟶ 𝓞 (Kn n)`, `X ↦ ζ`. -/
def katoCycAdjoinHom : AdjoinRoot (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) →ₐ[𝓞 ℚ] 𝓞 (Kn n) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (katoCycZeta n) (katoCycZeta_eval₂ n)

/-- The integral power basis of `𝓞 (Kn n)` with coefficients transported to `𝓞 ℚ`. -/
def katoCycBasis :
    Module.Basis (Fin (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ
      (Kn n)).integralPowerBasis.dim) (𝓞 ℚ) (𝓞 (Kn n)) :=
  (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).integralPowerBasis.basis.mapCoeffs
    Rat.ringOfIntegersEquiv.symm (fun c x => by
      rw [eq_intCast]
      exact Int.cast_smul_eq_zsmul (𝓞 ℚ) c x)

theorem katoCycAdjoinHom_bijective : Function.Bijective (katoCycAdjoinHom n) := by
  have hΦ := cyclotomic.monic (2 ^ (n + 2)) (𝓞 ℚ)
  have hd : (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)).natDegree =
      (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).integralPowerBasis.dim := by
    rw [natDegree_cyclotomic, IsPrimitiveRoot.integralPowerBasis_dim]
  let L := (AdjoinRoot.powerBasis' hΦ).basis.equiv (katoCycBasis n) (finCongr hd)
  have hL : (katoCycAdjoinHom n).toLinearMap = L.toLinearMap := by
    refine (AdjoinRoot.powerBasis' hΦ).basis.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, AlgHom.toLinearMap_apply, katoCycBasis,
      Module.Basis.mapCoeffs_apply, PowerBasis.basis_eq_pow, PowerBasis.basis_eq_pow,
      AdjoinRoot.powerBasis'_gen, map_pow, katoCycAdjoinHom, AdjoinRoot.liftAlgHom_root,
      IsPrimitiveRoot.integralPowerBasis_gen]
    rfl
  have : ⇑(katoCycAdjoinHom n) = ⇑L := congrArg DFunLike.coe hL
  rw [this]
  exact L.bijective

/-- `𝓞 ℚ[X]/(Φ_N) ≃ 𝓞 (Kn n)`. -/
def katoCycAdjoinEquiv : AdjoinRoot (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) ≃ₐ[𝓞 ℚ] 𝓞 (Kn n) :=
  AlgEquiv.ofBijective _ (katoCycAdjoinHom_bijective n)

theorem katoCyc_cond (t : 𝓞 ℚ) : ∃ (p₁ p₂ : (𝓞 ℚ)[X]) (m : ℕ),
    derivative (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) * p₁ + cyclotomic (2 ^ (n + 2)) (𝓞 ℚ) * p₂ =
      C (2 * t) ^ m := by
  obtain ⟨h, hh⟩ := cyclotomic.dvd_X_pow_sub_one (2 ^ (n + 2)) (𝓞 ℚ)
  have hd := congrArg derivative hh
  rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul] at hd
  have hX : (X : (𝓞 ℚ)[X]) * X ^ (2 ^ (n + 2) - 1) = X ^ (2 ^ (n + 2)) := by
    rw [← pow_succ']
    congr 1
    have := Nat.one_le_two_pow (n := n + 2)
    omega
  have hC : C (2 * t) ^ (n + 2) = C (((2 ^ (n + 2) : ℕ) : 𝓞 ℚ)) * C (t ^ (n + 2)) := by
    rw [← map_pow, ← map_mul, mul_pow]
    push_cast
    rfl
  refine ⟨X * h * C (t ^ (n + 2)),
    (X * derivative h - C (((2 ^ (n + 2) : ℕ) : 𝓞 ℚ)) * h) * C (t ^ (n + 2)), n + 2, ?_⟩
  rw [hC]
  linear_combination C (t ^ (n + 2)) *
    (-X * hd + C (((2 ^ (n + 2) : ℕ) : 𝓞 ℚ)) * hh + C (((2 ^ (n + 2) : ℕ) : 𝓞 ℚ)) * hX)

/-- The standard étale pair `(Φ_N, 2t)` over `𝓞 ℚ`. -/
def katoCycPair (t : 𝓞 ℚ) : StandardEtalePair (𝓞 ℚ) where
  f := cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)
  monic_f := cyclotomic.monic _ _
  g := C (2 * t)
  cond := katoCyc_cond n t

/-- `𝓞 ℚ[X]/(Φ_N)[1/(2t)] ≃ 𝓞 (Kn n)[1/(2t)]`. -/
def katoCycLocEquiv (t : 𝓞 ℚ) :
    Localization.Away (AdjoinRoot.mk (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) (C (2 * t))) ≃ₐ[𝓞 ℚ]
      Localization.Away (algebraMap (𝓞 ℚ) (𝓞 (Kn n)) (2 * t)) :=
  have H : (Submonoid.powers (AdjoinRoot.mk (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) (C (2 * t)))).map
      (katoCycAdjoinEquiv n).toRingEquiv.toMonoidHom =
        Submonoid.powers (algebraMap (𝓞 ℚ) (𝓞 (Kn n)) (2 * t)) := by
    rw [Submonoid.map_powers]
    congr 1
    rw [AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
    exact (katoCycAdjoinEquiv n).commutes _
  { __ := IsLocalization.ringEquivOfRingEquiv _ _ _ H
    commutes' r := by
      change IsLocalization.ringEquivOfRingEquiv _ _ _ H (algebraMap _ _ r) = _
      rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) (AdjoinRoot (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)))
          (Localization.Away (AdjoinRoot.mk (cyclotomic (2 ^ (n + 2)) (𝓞 ℚ)) (C (2 * t)))),
        IsLocalization.ringEquivOfRingEquiv_eq,
        IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 (Kn n))
          (Localization.Away (algebraMap (𝓞 ℚ) (𝓞 (Kn n)) (2 * t)))]
      congr 1
      exact (katoCycAdjoinEquiv n).commutes r }

theorem katoCyc_isStandardEtale (t : 𝓞 ℚ) (u : 𝓞 (Kn n))
    (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) (2 * t) = u) :
    Algebra.IsStandardEtale (𝓞 ℚ) (Localization.Away u) := by
  subst hu
  exact .of_equiv ((katoCycPair n t).equivAwayAdjoinRoot.trans (katoCycLocEquiv n t))

end Integral

section Localized

variable (n : ℕ)

/-- `𝓞 ℚ[1/s] ⟶ 𝓞 (Kn n)[1/u]` for `u` the image of `s`. -/
abbrev katoCycAlgebraOf (s : 𝓞 ℚ) (u : 𝓞 (Kn n)) (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u) :
    Algebra (Localization.Away s) (Localization.Away u) :=
  (IsLocalization.map (Localization.Away u) (algebraMap (𝓞 ℚ) (𝓞 (Kn n)))
    (show Submonoid.powers s ≤ (Submonoid.powers u).comap (algebraMap (𝓞 ℚ) (𝓞 (Kn n))) from
      Submonoid.powers_le.mpr (by rw [Submonoid.mem_comap, hu]; exact Submonoid.mem_powers u))
    ).toAlgebra

theorem katoCycAlgebraOf_isScalarTower (s : 𝓞 ℚ) (u : 𝓞 (Kn n))
    (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u) :
    let := katoCycAlgebraOf n s u hu
    IsScalarTower (𝓞 ℚ) (Localization.Away s) (Localization.Away u) := by
  let := katoCycAlgebraOf n s u hu
  refine IsScalarTower.of_algebraMap_eq fun r => ?_
  change _ = IsLocalization.map _ _ _ _
  rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply]

theorem katoCycAlgebraOf_etale (s t : 𝓞 ℚ) (u : 𝓞 (Kn n)) (hst : s = 2 * t)
    (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u) :
    let := katoCycAlgebraOf n s u hu
    Algebra.Etale (Localization.Away s) (Localization.Away u) := by
  subst hst
  let := katoCycAlgebraOf n (2 * t) u hu
  have := katoCycAlgebraOf_isScalarTower n (2 * t) u hu
  have := katoCyc_isStandardEtale n t u hu
  have : Algebra.Etale (𝓞 ℚ) (Localization.Away (2 * t)) :=
    Algebra.Etale.of_isLocalizationAway (2 * t)
  exact Algebra.Etale.of_restrictScalars (𝓞 ℚ) _ _

theorem katoCycAlgebraOf_finite (s : 𝓞 ℚ) (u : 𝓞 (Kn n))
    (hu : algebraMap (𝓞 ℚ) (𝓞 (Kn n)) s = u) :
    let := katoCycAlgebraOf n s u hu
    Module.Finite (Localization.Away s) (Localization.Away u) := by
  let := katoCycAlgebraOf n s u hu
  have := katoCycAlgebraOf_isScalarTower n s u hu
  have hM : Algebra.algebraMapSubmonoid (𝓞 (Kn n)) (Submonoid.powers s) = Submonoid.powers u := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, hu]
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 (Kn n)) (Submonoid.powers s))
      (Localization.Away u) := by
    rw [hM]
    infer_instance
  exact Module.Finite.of_isLocalization (𝓞 ℚ) (𝓞 (Kn n)) (Submonoid.powers s)

theorem katoCyc_twoM_eq (M : ℕ) :
    algebraMap (𝓞 ℚ) (𝓞 (Kn n)) (2 * (M : 𝓞 ℚ)) = 2 * (M : 𝓞 (Kn n)) := by
  rw [map_mul, map_ofNat, map_natCast]

/-- `𝓞 ℚ[1/2] ⟶ 𝓞 (Kn n)[1/2]`. -/
instance katoCycAlgebra : Algebra (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoCycAlgebraOf n 2 2 (map_ofNat _ 2)

/-- `𝓞 ℚ[1/(2M)] ⟶ 𝓞 (Kn n)[1/(2M)]`. -/
instance katoCycAlgebraFull (M : ℕ) :
    Algebra (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoCycAlgebraOf n _ _ (katoCyc_twoM_eq n M)

instance katoCycScalarTower :
    IsScalarTower (𝓞 ℚ) (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoCycAlgebraOf_isScalarTower n 2 2 (map_ofNat _ 2)

instance katoCycScalarTowerFull (M : ℕ) :
    IsScalarTower (𝓞 ℚ) (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoCycAlgebraOf_isScalarTower n _ _ (katoCyc_twoM_eq n M)

instance katoCycEtale :
    Algebra.Etale (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoCycAlgebraOf_etale n 2 1 2 (mul_one 2).symm (map_ofNat _ 2)

instance katoCycEtaleFull (M : ℕ) :
    Algebra.Etale (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoCycAlgebraOf_etale n _ (M : 𝓞 ℚ) _ rfl (katoCyc_twoM_eq n M)

instance katoCycFinite :
    Module.Finite (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))) :=
  katoCycAlgebraOf_finite n 2 2 (map_ofNat _ 2)

instance katoCycFiniteFull (M : ℕ) :
    Module.Finite (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
      (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  katoCycAlgebraOf_finite n _ _ (katoCyc_twoM_eq n M)

scoped instance katoCycIsDomainBase : IsDomain (Localization.Away (2 : 𝓞 ℚ)) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)

scoped instance katoCycIsDomainBaseFull (M : ℕ) [NeZero M] :
    IsDomain (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ))) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))))

instance katoCycIsDomain : IsDomain (Localization.Away (2 : 𝓞 (Kn n))) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)

instance katoCycIsDomainFull (M : ℕ) [NeZero M] :
    IsDomain (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))))

end Localized

/-- The square `j' ≫ πY = π ≫ j` for `ℚ ⊆ Kn n`. -/
theorem katoCyc_hsq (n M : ℕ) [NeZero M] :
    katoFullOpen (Kn n) M ≫ Spec.map (CommRingCat.ofHom (algebraMap
        (Localization.Away (2 : 𝓞 ℚ)) (Localization.Away (2 : 𝓞 (Kn n))))) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
        (Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))))) ≫ katoFullOpen ℚ M := by
  unfold katoFullOpen
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 ℚ))
  ext a
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [katoFullRingMap_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 ℚ) (𝓞 (Kn n)),
    katoFullRingMap_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- **C2, left square** for `ℚ ⊆ Kn n`. -/
theorem katoCyc_trace_globalSquare (n M : ℕ) [NeZero M]
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))))) :
    (katoK16GlobalNat (Kn n) (M := M)).app
        ((etaleInverseImage (katoC2PiU ℚ (Kn n) (M := M))).obj F) ≫
        katoC2H2 (katoC2Cor_U ℚ (Kn n) F) =
      katoC2H2 (katoC2Cor_Y ℚ (Kn n) (katoCyc_hsq n M) F) ≫ (katoK16GlobalNat ℚ (M := M)).app F :=
  katoC2_trace_globalSquare _ _ (katoCyc_hsq n M) F

/-- **C2, right square (local trace)** for `ℚ ⊆ Kn n`. -/
theorem katoCyc_trace_localSquare (n M : ℕ) [NeZero M]
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))))) :
    katoC2H2 (katoC2Cor_U ℚ (Kn n) F) ≫ (katoK16LocalNat ℚ (M := M)).app F =
      katoC2H2 (etaleR1Shapiro (katoC2PiU ℚ (Kn n) (M := M))
          etaleR1DirectImage_preservesEpi_of_finiteEtale_domain
          ((etaleInverseImage (katoC2PiU ℚ (Kn n) (M := M))).obj F)).hom ≫
        (katoK16LocalNat ℚ (M := M)).app ((etaleDirectImage (katoC2PiU ℚ (Kn n) (M := M))
          AddCommGrpCat.{0}).obj ((etaleInverseImage (katoC2PiU ℚ (Kn n) (M := M))).obj F)) ≫
        (katoK16H2Loc ℚ (M := M)).map
          (katoC2Trace (R := Localization.Away ((2 : 𝓞 ℚ) * (M : 𝓞 ℚ)))
            (S := Localization.Away ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n)))) F) :=
  katoC2_trace_localSquare _ _ F

end ZInQ.Manuscript.RC.KatoSupport
