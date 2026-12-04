import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalComparison
import ZInQKernel.Contrib.RC53Assist.CentralBridge.Inflation
import ZInQKernel.Contrib.RC53Assist.CentralBridge.LocalOutside
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia

/-!
# Selmer classes are unramified at good places

Let `K = ℚ(√k) ⊂ ℚˢ` and let `E : y² = x(x − ℓ)(x + 3ℓ)`. For a cocycle `z` of `G_K` with values
in `E(ℚˢ)[2^∞]` whose class is in the two-primary Selmer group, and a finite place `q` of `K`
prime to `6ℓ`, the cocycle vanishes on the image in `G_K` of every element of `G_{K_q}` acting
trivially on the maximal unramified extension `K_q^{ur}`.

Proof. Choose an embedding `τ : ℚˢ → ℚ_[p]ˢ` cutting out `q`. The class of `z` is locally trivial
along the decomposition group of `τ`: `h • x − x = z(h)` for a point `x ∈ E(ℚ_[p]ˢ)`. The
decomposition map of `K_q` and the embedding `τ` differ by conjugation by some `ρ ∈ G_K`, so
`ρ • z(ρ⁻¹ h ρ) = h • z(ρ) + z(h) − z(ρ)` for the element `h` of the decomposition group attached
to `g`. As `g` lies in inertia and `E` has good reduction at `q ∤ 2`, the element `h` fixes the
two-power torsion point `z(ρ)`, and the point `x`, a two-power multiple of which it fixes:
reduction is injective on prime-to-residue torsion, and inertia acts trivially on the residue
field of a finite Galois extension containing the coordinates.

## Main results

* `map_eq_of_nsmul_map_eq_of_mem_inertia`: over a local field, an element of the inertia
  subgroup fixes every point of a curve with good reduction a prime-to-residue multiple of which
  it fixes.
* `selmer_unramified`.
-/

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC53Assist.QuadraticDescent ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

attribute [local instance] factPrime

/-- Equality in `ℚ̄` is decided classically. -/
local instance (priority := high) selDecEqAlgQ : DecidableEq (AlgebraicClosure ℚ) :=
  fun a b => Classical.propDecidable (a = b)

/-! ### Valuations -/

section Valuations

theorem valuation_algebraMap_le_one {F L : Type} [Field F] [Field L] [ValuativeRel F]
    [ValuativeRel L] [Algebra F L] [ValuativeExtension F L] {a : F}
    (ha : ValuativeRel.valuation F a ≤ 1) : ValuativeRel.valuation L (algebraMap F L a) ≤ 1 := by
  rw [← Valuation.vle_one_iff] at ha ⊢
  rw [← map_one (algebraMap F L)]
  exact (ValuativeExtension.vle_iff_vle a 1).2 ha

theorem exists_isUnit_of_le_one {L : Type} [Field L] [ValuativeRel L] {a : L} (ha0 : a ≠ 0)
    (ha : ValuativeRel.valuation L a ≤ 1) (ha' : ValuativeRel.valuation L a⁻¹ ≤ 1) :
    ∃ u : (ValuativeRel.valuation L).valuationSubring, (u : L) = a ∧ IsUnit u :=
  ⟨⟨a, (Valuation.mem_valuationSubring_iff _ _).2 ha⟩, rfl,
    isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 ha'⟩,
      Subtype.ext (mul_inv_cancel₀ ha0)⟩⟩

/-- The image in `L` of an element of `F` integral together with its inverse is a unit of the
valuation ring of `L`. -/
theorem exists_isUnit_algebraMap {F L : Type} [Field F] [Field L] [ValuativeRel F]
    [ValuativeRel L] [Algebra F L] [ValuativeExtension F L] {a : F} (ha0 : a ≠ 0)
    (ha : ValuativeRel.valuation F a ≤ 1) (ha' : ValuativeRel.valuation F a⁻¹ ≤ 1) :
    ∃ u : (ValuativeRel.valuation L).valuationSubring, (u : L) = algebraMap F L a ∧ IsUnit u := by
  refine exists_isUnit_of_le_one ((map_ne_zero _).2 ha0) (valuation_algebraMap_le_one ha) ?_
  rw [← map_inv₀]
  exact valuation_algebraMap_le_one ha'

theorem valuation_le_one_of_valued {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {a : w.adicCompletion K} (ha : Valued.v a ≤ 1) :
    ValuativeRel.valuation (w.adicCompletion K) a ≤ 1 := by
  rw [← Valuation.vle_one_iff]
  change Valued.v a ≤ Valued.v (1 : w.adicCompletion K)
  rw [map_one]
  exact ha

end Valuations

/-! ### Inertia fixes division points over a local field -/

section LocalFix

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open ValuativeRel in
/-- **Inertia fixes division points at good reduction.** Let `W` be a curve over a local field `F`
with integral coefficients and unit discriminant, and let `n` be a unit of `F`. An element of
the inertia subgroup of `G_F` fixing `n • P` for a point `P` over `F̄` fixes `P`. -/
theorem map_eq_of_nsmul_map_eq_of_mem_inertia (W : WeierstrassCurve F) [W.IsElliptic]
    (hint : ∀ a ∈ ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆} : Set F), ValuativeRel.valuation F a ≤ 1)
    (hΔ : ValuativeRel.valuation F W.Δ ≤ 1) (hΔ' : ValuativeRel.valuation F W.Δ⁻¹ ≤ 1)
    (n : ℕ) (hn0 : (n : F) ≠ 0) (hn : ValuativeRel.valuation F (n : F) ≤ 1)
    (hn' : ValuativeRel.valuation F (n : F)⁻¹ ≤ 1)
    {g : Field.absoluteGaloisGroup F} (hg : g ∈ TauCeti.inertiaSubgroup F)
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (hP : n • WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom P = n • P) :
    WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom P = P := by
  -- the coefficients of `W` lie in the valuation ring `𝒪[F]`
  have : WeierstrassCurve.IsIntegral 𝒪[F] W :=
    ⟨⟨⟨W.a₁, hint _ (by simp)⟩, ⟨W.a₂, hint _ (by simp)⟩, ⟨W.a₃, hint _ (by simp)⟩,
      ⟨W.a₄, hint _ (by simp)⟩, ⟨W.a₆, hint _ (by simp)⟩⟩, rfl⟩
  -- the integral model has unit discriminant
  have hDu : IsUnit (⟨W.Δ, hΔ⟩ : 𝒪[F]) :=
    isUnit_iff_exists_inv.mpr ⟨⟨W.Δ⁻¹, hΔ'⟩,
      Subtype.ext (show W.Δ * W.Δ⁻¹ = 1 from mul_inv_cancel₀ W.isUnit_Δ.ne_zero)⟩
  have hD : (WeierstrassCurve.integralModel 𝒪[F] W).Δ = ⟨W.Δ, hΔ⟩ :=
    Subtype.ext (WeierstrassCurve.integralModel_Δ_eq 𝒪[F] W)
  have : (WeierstrassCurve.integralModel 𝒪[F] W).IsElliptic := ⟨hD ▸ hDu⟩
  -- `n` is a unit of `𝒪[F]`, so it is nonzero in the residue field
  have hnu : IsUnit (⟨(n : F), hn⟩ : 𝒪[F]) :=
    isUnit_iff_exists_inv.mpr ⟨⟨(n : F)⁻¹, hn'⟩,
      Subtype.ext (show (n : F) * (n : F)⁻¹ = 1 from mul_inv_cancel₀ hn0)⟩
  have hunit : IsUnit (n : 𝒪[F]) := by
    rw [show (n : 𝒪[F]) = ⟨(n : F), hn⟩ from Subtype.ext (map_natCast (algebraMap 𝒪[F] F) n)]
    exact hnu
  have hnk : (n : 𝓀[F]) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]) n]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hunit
  -- inertia fixes every point a prime-to-residue multiple of which it fixes
  exact WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure hnk hg
    (by rwa [map_nsmul])

end LocalFix

/-! ### The Selmer cocycle at a good place -/

section Selmer

variable {k : ℤ} {ℓ : ℕ}

/-- `E(ℚˢ) → E(ℚ_[p]ˢ)` along `τ` is injective. -/
theorem pointCoeffBaseChange_injective {p : Nat.Primes} (τ : SepEmb ℚ (QpCompletion p)) :
    Function.Injective ((Ecurve ℓ).pointCoeffBaseChange τ) := by
  intro P Q hPQ
  obtain ⟨P, rfl⟩ := (Ecurve ℓ).pointCoeffEquiv.surjective P
  obtain ⟨Q, rfl⟩ := (Ecurve ℓ).pointCoeffEquiv.surjective Q
  congr 1
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    exact absurd ((AddEquiv.map_eq_zero_iff _).1 hPQ.symm) (by simp)
  · rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero, map_zero,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    exact absurd ((AddEquiv.map_eq_zero_iff _).1 hPQ) (by simp)
  · rw [WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some,
      WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv_some] at hPQ
    obtain ⟨hx, hy⟩ := WeierstrassCurve.Affine.Point.some.inj ((AddEquiv.injective _) hPQ)
    exact some_eq_some (τ.injective hx) (τ.injective hy) _ _

/-- A rational prime in a place of a number field. -/
theorem exists_prime_mem {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ p : Nat.Primes, ((p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
  have := q.isPrime
  have := q.isMaximal
  have hc0 : ringChar (𝓞 K ⧸ q.asIdeal) ≠ 0 :=
    CharP.char_ne_zero_of_finite (𝓞 K ⧸ q.asIdeal) (ringChar (𝓞 K ⧸ q.asIdeal))
  refine ⟨⟨_, (CharP.char_is_prime_or_zero (𝓞 K ⧸ q.asIdeal) _).resolve_right hc0⟩, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.Nat.cast_ringChar

/-- Local triviality of a Selmer class along the decomposition group of `τ`, as a cocycle
identity. -/
theorem exists_decomp_trivializer (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hz : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k)
    (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p)) :
    ∃ x : ((Ecurve ℓ).baseChange (QpCompletion p)).PointCoeff, ∀ h : decomp (sqrtK k) τ,
      h • x - x = (Ecurve ℓ).pointCoeffBaseChange τ
        ((z.1 (decompHom (sqrtK k) τ h) : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) := by
  have hloc := ((mem_shaK (sqrtK k)).1 ((mem_selmerK (sqrtK k)).1 hz)).1 p τ
  rw [locK, inclK, explicitMap1_mk, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hloc
  obtain ⟨x, hx⟩ := hloc
  refine ⟨x, fun h => ?_⟩
  rw [hx h, cocyclesMap1_apply, cocyclesMap1_apply]
  rfl

/-- At a place prime to `6ℓ`, the element of the decomposition group attached to an element of
inertia fixes every point of `E(ℚ_[p]ˢ)` a two-power multiple of which it fixes. -/
theorem decomp_fix_of_two_pow {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)}
    [(Ecurve ℓ).IsElliptic]
    (h6 : ((6 * ℓ : ℕ) : 𝓞 (QuadraticField k)) ∉ (placeOf k p τ).asIdeal)
    {g : Gloc (QuadraticField k) (placeOf k p τ)}
    (hg : urRes (QuadraticField k) (placeOf k p τ) g = 1)
    (P : ((Ecurve ℓ).baseChange (QpCompletion p)).PointCoeff) (N : ℕ)
    (hP : (2 ^ N : ℕ) • ((decompGlocEquiv k p τ).symm g • P) = (2 ^ N : ℕ) • P) :
    (decompGlocEquiv k p τ).symm g • P = P := by
  obtain ⟨hgood_int, hgood_Δ, hgood_2⟩ := ecurve_good_at (K := QuadraticField k) ℓ _ h6
  have hgI : g ∈ TauCeti.inertiaSubgroup (Kw k p τ) :=
    TauCeti.mem_inertiaSubgroup_iff.2 fun y hy => fix_of_urRes_eq_one _ _ g hg y hy
  have hv : ∀ a : QuadraticField k, (placeOf k p τ).valuation (QuadraticField k) a ≤ 1 →
      ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a) ≤ 1 :=
    fun a ha => valuation_le_one_of_valued _ (by rw [valued_algebraMap]; exact ha)
  have hv1 : ∀ a : QuadraticField k, (placeOf k p τ).valuation (QuadraticField k) a = 1 →
      ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a) ≤ 1 ∧
        ValuativeRel.valuation (Kw k p τ) (algebraMap (QuadraticField k) (Kw k p τ) a)⁻¹ ≤ 1 :=
    fun a ha => ⟨hv a ha.le, by rw [← map_inv₀]; exact hv _ (by rw [map_inv₀, ha, inv_one])⟩
  have h2v : (placeOf k p τ).valuation (QuadraticField k) 2 = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := QuadraticField k)
      (placeOf k p τ)).2 hgood_2
    rwa [map_ofNat] at this
  have hint : ∀ a ∈ ({(((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₁,
      (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₂,
      (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₃,
      (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₄,
      (((Ecurve ℓ).baseChange (QuadraticField k)).baseChange (Kw k p τ)).a₆} : Set (Kw k p τ)),
      ValuativeRel.valuation (Kw k p τ) a ≤ 1 := by
    rintro a (rfl | rfl | rfl | rfl | rfl) <;> exact hv _ (hgood_int _ (by simp))
  have hΔq := hv1 _ hgood_Δ
  rw [← WeierstrassCurve.map_Δ] at hΔq
  have h2N : (placeOf k p τ).valuation (QuadraticField k) ((2 ^ N : ℕ) : QuadraticField k) = 1 := by
    rw [Nat.cast_pow, map_pow, Nat.cast_ofNat, h2v, one_pow]
  have hn := hv1 _ h2N
  rw [map_natCast] at hn
  have hn0 : ((2 ^ N : ℕ) : Kw k p τ) ≠ 0 := fun h0 => by
    have e := valued_algebraMap (placeOf k p τ) ((2 ^ N : ℕ) : QuadraticField k)
    rw [map_natCast, h0, map_zero, h2N] at e
    exact zero_ne_one e
  obtain ⟨Q, rfl⟩ := psiPt_surjective (k := k) (p := p) (τ := τ) (ℓ := ℓ) P
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective Q
  rw [← psiPt_smul, ContinuousMulEquiv.apply_symm_apply, smul_ptEquiv] at hP ⊢
  have hQ := map_eq_of_nsmul_map_eq_of_mem_inertia _ hint hΔq.1 hΔq.2 (2 ^ N) hn0 hn.1 hn.2
    hgI Q (by
      simp only [← map_nsmul] at hP
      have e := (ptEquiv _ _).injective (psiPt_injective hP)
      rwa [map_nsmul] at e)
  rw [hQ]

/-- **The decomposition map and the decomposition group of `τ` are conjugate in `G_K`.** -/
theorem exists_galKEquiv_symm_decompMap_eq (p : Nat.Primes) (τ : SepEmb ℚ (QpCompletion p))
    (g : Gloc (QuadraticField k) (placeOf k p τ)) :
    ∃ ρ : galK (sqrtK k), (galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g) =
      ρ⁻¹ * decompHom (sqrtK k) τ ((decompGlocEquiv k p τ).symm g) * ρ := by
  set h := (decompGlocEquiv k p τ).symm g with hh
  have hgh : decompGlocEquiv k p τ h = g := ContinuousMulEquiv.apply_symm_apply _ _
  let _ : Algebra (QuadraticField k) (SeparableClosure ℚ_[p]) :=
    (τ.toRingHom.comp (algebraMap (QuadraticField k) (SeparableClosure ℚ))).toAlgebra
  let A : SeparableClosure ℚ →ₐ[QuadraticField k] SeparableClosure ℚ_[p] :=
    { τ.toRingHom with commutes' := fun c => rfl }
  let B : SeparableClosure ℚ →ₐ[QuadraticField k] SeparableClosure ℚ_[p] :=
    { toRingHom := (localIso k p τ).toRingHom.comp
        ((decompLift (QuadraticField k) (placeOf k p τ)).comp
          (algClosureEquiv k).symm.toAlgHom.toRingHom)
      commutes' := fun c => by
        change localIso k p τ (decompLift _ _ ((algClosureEquiv k).symm
          (algebraMap (QuadraticField k) (SeparableClosure ℚ) c))) =
            τ (algebraMap (QuadraticField k) (SeparableClosure ℚ) c)
        rw [AlgEquiv.commutes, decompLift_algebraMap,
          IsScalarTower.algebraMap_apply (QuadraticField k) (Kw k p τ), localIso_algebraMap,
          embOf_algebraMap]
        rfl }
  have : Normal (QuadraticField k) (SeparableClosure ℚ) :=
    Normal.tower_top_of_normal ℚ (QuadraticField k) (SeparableClosure ℚ)
  obtain ⟨ρ', hρ'⟩ := A.exists_comp_eq_of_normal B
  let ρ : galK (sqrtK k) := ⟨ρ'.restrictScalars ℚ,
    mem_galK.2 (ρ'.commutes ⟨sqrtK k, IntermediateField.mem_adjoin_simple_self ℚ (sqrtK k)⟩)⟩
  have hρ : ∀ y : SeparableClosure ℚ,
      τ (ρ' ((((galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g) :
        galK (sqrtK k)) : AbsoluteGaloisGroup ℚ) y)) =
      τ (absoluteGaloisGroupMap τ (h : AbsoluteGaloisGroup (QpCompletion p)) (ρ' y)) := by
    intro y
    have e2 : (algClosureEquiv k).symm ((((galKEquiv k).symm (decompMap (QuadraticField k)
        (placeOf k p τ) g) : galK (sqrtK k)) : AbsoluteGaloisGroup ℚ) y) =
        DFunLike.coe (F := Gal(AlgebraicClosure (QuadraticField k)/QuadraticField k))
          (decompMap (QuadraticField k) (placeOf k p τ) g) ((algClosureEquiv k).symm y) := by
      have e := algClosureEquiv_galKEquiv k ((galKEquiv k).symm
        (decompMap (QuadraticField k) (placeOf k p τ) g)) ((algClosureEquiv k).symm y)
      rw [AlgEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply] at e
      rw [← e]
      exact AlgEquiv.symm_apply_apply _ _
    calc τ (ρ' _) = B ((((galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g) :
          galK (sqrtK k)) : AbsoluteGaloisGroup ℚ) y) := DFunLike.congr_fun hρ' _
      _ = localIso k p τ (decompLift (QuadraticField k) (placeOf k p τ)
          (DFunLike.coe (F := Gal(AlgebraicClosure (QuadraticField k)/QuadraticField k))
            (decompMap (QuadraticField k) (placeOf k p τ) g) ((algClosureEquiv k).symm y))) :=
          congrArg (fun w => localIso k p τ (decompLift (QuadraticField k) (placeOf k p τ) w)) e2
      _ = localIso k p τ ((decompGlocEquiv k p τ h).toAlgHom
          (decompLift (QuadraticField k) (placeOf k p τ) ((algClosureEquiv k).symm y))) := by
          rw [hgh]
          exact congrArg (localIso k p τ)
            (decompLift_decompMap (QuadraticField k) (placeOf k p τ) g _)
      _ = (h : AbsoluteGaloisGroup (QpCompletion p)) (B y) := localIso_smul k p τ h _
      _ = (h : AbsoluteGaloisGroup (QpCompletion p)) (τ (ρ' y)) :=
          congrArg (h : AbsoluteGaloisGroup (QpCompletion p)) (DFunLike.congr_fun hρ' y).symm
      _ = τ (absoluteGaloisGroupMap τ (h : AbsoluteGaloisGroup (QpCompletion p)) (ρ' y)) :=
          (absoluteGaloisGroupMap_commutes τ _ _).symm
  have hmul : ρ * (galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g) =
      decompHom (sqrtK k) τ h * ρ :=
    Subtype.ext (AlgEquiv.ext fun y => τ.injective (hρ y))
  exact ⟨ρ, by rw [mul_assoc, ← hmul, inv_mul_cancel_left]⟩

/-- **Selmer cocycles vanish on inertia at good places.** Let `z` be a cocycle of `G_K`,
`K = ℚ(√k)`, with values in `E(ℚˢ)[2^∞]`, whose class lies in the two-primary Selmer group, and
let `q` be a finite place of `K` prime to `6ℓ`. Then `z` vanishes on the image in `G_K` of every
element of `G_{K_q}` acting trivially on `K_q^{ur}`. -/
theorem selmer_unramified (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hz : (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) ∈ SelK ℓ k)
    (q : HeightOneSpectrum (𝓞 (QuadraticField k)))
    (h6 : ((6 * ℓ : ℕ) : 𝓞 (QuadraticField k)) ∉ q.asIdeal)
    (g : Gloc (QuadraticField k) q) (hg : urRes (QuadraticField k) q g = 1) :
    (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
      ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0 := by
  have hℓ : (ℓ : ℚ) ≠ 0 := by
    rintro h0
    apply h6
    rw [show ℓ = 0 by exact_mod_cast h0, mul_zero, Nat.cast_zero]
    exact q.asIdeal.zero_mem
  have : (Ecurve ℓ).IsElliptic := ⟨by
    rw [ecurve_Δ]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (by norm_num) (pow_ne_zero 6 hℓ))⟩
  -- an embedding `τ : ℚˢ → ℚ_[p]ˢ` cutting out `q`; local triviality along its decomposition
  -- group; conjugation relating it to the decomposition map at `q`
  obtain ⟨p, hpq⟩ := exists_prime_mem q
  obtain ⟨τ, rfl⟩ := exists_placeOf_eq k p q hpq
  obtain ⟨x, hx'⟩ := exists_decomp_trivializer z hz p τ
  obtain ⟨ρ, hrel⟩ := exists_galKEquiv_symm_decompMap_eq p τ g
  set h := (decompGlocEquiv k p τ).symm g with hh
  have hfix : ∀ (P : ((Ecurve ℓ).baseChange (QpCompletion p)).PointCoeff) (N : ℕ),
      (2 ^ N : ℕ) • (h • P) = (2 ^ N : ℕ) • P → h • P = P :=
    fun P N hP => decomp_fix_of_two_pow h6 hg P N hP
  -- the cocycle identity, read along `τ`
  have hzc : ∀ a b : galK (sqrtK k), z.1 (a * b) = a • z.1 b + z.1 a := (mem_Z1_iff.1 z.2).2
  have hconj := CentralBridge.smul_cocycle_conj hzc ρ (decompHom (sqrtK k) τ h)
  obtain ⟨N₁, hN₁⟩ := AddCommGroup.mem_primaryComponent.mp (z.1 ρ).2
  obtain ⟨N₂, hN₂⟩ := AddCommGroup.mem_primaryComponent.mp (z.1 (decompHom (sqrtK k) τ h)).2
  have hT : h • (Ecurve ℓ).pointCoeffBaseChange τ ((z.1 ρ : TwoPowerCoeff (Ecurve ℓ)) :
      (Ecurve ℓ).PointCoeff) = (Ecurve ℓ).pointCoeffBaseChange τ
        ((z.1 ρ : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) := by
    apply hfix _ N₁
    have h0 : (2 ^ N₁ : ℕ) • (Ecurve ℓ).pointCoeffBaseChange τ
        ((z.1 ρ : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) = 0 := by
      rw [← map_nsmul, hN₁, map_zero]
    rw [h0, smul_comm, h0, smul_zero]
  have hxfix : h • x = x := by
    apply hfix x N₂
    have e : (2 ^ N₂ : ℕ) • (h • x - x) = (2 ^ N₂ : ℕ) • (Ecurve ℓ).pointCoeffBaseChange τ
        ((z.1 (decompHom (sqrtK k) τ h) : TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) := by
      rw [hx' h]
    rw [nsmul_sub, ← map_nsmul, hN₂, map_zero, sub_eq_zero] at e
    exact e
  have heq : (Ecurve ℓ).pointCoeffBaseChange τ ((decompHom (sqrtK k) τ h • z.1 ρ :
      TwoPowerCoeff (Ecurve ℓ)) : (Ecurve ℓ).PointCoeff) =
      h • (Ecurve ℓ).pointCoeffBaseChange τ ((z.1 ρ : TwoPowerCoeff (Ecurve ℓ)) :
        (Ecurve ℓ).PointCoeff) := by
    rw [Subgroup.smul_def, coe_smul_twoPowerCoeff]
    exact (Ecurve ℓ).pointCoeffBaseChange_smul τ (h : AbsoluteGaloisGroup (QpCompletion p)) _
  have hR : decompHom (sqrtK k) τ h • z.1 ρ + (z.1 (decompHom (sqrtK k) τ h) + -z.1 ρ) = 0 := by
    apply Subtype.ext
    apply pointCoeffBaseChange_injective τ
    rw [AddSubgroup.coe_add, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_zero,
      map_add, map_add, map_neg, map_zero, heq, hT, ← hx' h, hxfix, sub_self, zero_add,
      add_neg_cancel]
  change z.1 ((galKEquiv k).symm (decompMap (QuadraticField k) (placeOf k p τ) g)) = 0
  rw [hrel]
  rw [hR] at hconj
  exact (smul_eq_zero_iff_eq ρ).1 hconj

end Selmer

end ZInQ.Manuscript.RC53Assist.CentralBridge
