import ZInQKernel.Contrib.OneProof.K16PlaceFrobLift

/-!
# K16 place geometry: `conjInv` preserves `N'`, and `F` moves `√ϖ`

## Abstract Kummer facts (setting of `InertiaValuationData K Ω O ϖ`)
`Ω` a separable closure of `K`, `α k = kummerRoot K Ω ϖ _ k` (`α k ^ 2ᵏ = ϖ`), `ζ k` the chosen
primitive `2ᵏ`-th roots of unity.

* `kummer_ringHom_root`: a ring endomorphism `f` of `Ω` fixing `ϖ` sends `α k` to `ζ k ^ i * α k`
  (`(f α / α) ^ 2ᵏ = f ϖ / ϖ = 1`).
* **`kummerN_fix_ringHom_root`**: every `τ ∈ kummerN` fixes `f (α k)` for such `f`: `τ` fixes
  `α k` and fixes `ζ k` (`Frobenius.zeta_fixed`: the roots of unity of `2`-power order are units
  of `O`, and an inertia element cannot negate a unit since `2` is a unit).
* `inertia_fix_of_sq_fix`: an inertia element fixing `x ^ 2`, `x` a unit of `O`, fixes `x`.
* `valuation_eq_of_sq_eq`: `v x ^ 2 = v y ^ 2 → v x = v y`.
* **`inertia_moves_of_moves_sq`**: if `x ^ 2, y ^ 2 ∈ K`, `y ≠ 0` and `v x = v y`, an inertia
  element moving `x` moves `y` (`x / y` is a unit whose square lies in `K`, hence fixed).
* **`kummerFrobenius_choose_moves_root`**: the element chosen by `exists_kummerFrobenius` moves
  `α 1` (with `U = kummerStab 1`, its powers generate `Gal(Ω/K)` modulo a subgroup of
  `kummerStab 1`, while some element negates `α 1`, `Frobenius.exists_neg_root`).

## At the K16 place
* **`k16Place_conjInv_mem_N'`** (B1): for **every** `Φ ∈ D_v`,
  `∀ m ∈ k16PlaceN', conjInv I_v Φ m ∈ k16PlaceN'`. Used: `k16Place_conjInv_eq`
  (`conjInv` is `frobConj` under `Gal(Ω'/Kˢʰ) ≃ₜ* I_v`), `k16Place_hϖ` (`Φ` fixes the image `ϖ`
  of the uniformizer of `R`) and `kummerN_fix_ringHom_root`.
* **`k16Place_F_moves_sqrt`** (B2): `k16PlaceF` moves `katoOddPlaceSqrtUniformizer`. The latter is
  `kummerRoot … 1` of the chosen uniformizer `ϖˢʰ` of `R'`, while `k16PlaceF` comes from the Kummer
  data of the image `ϖ` of the uniformizer of `R`; the bridge is `valuation_placeUniformizer`
  (`v ϖ = v ϖˢʰ` in `O`) and `inertia_moves_of_moves_sq`.

Local instance: `IsSepClosure.sep_closed`, plus the two algebra instances of the base files.
-/

universe u v

noncomputable section

attribute [local instance] IsSepClosure.sep_closed

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Contrib.TwoAdicInertia

section Abstract

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {O : ValuationSubring Ω} {ϖ : K}

/-- A ring endomorphism of `Ω` fixing `ϖ` multiplies `α k` by a power of `ζ k`. -/
theorem kummer_ringHom_root (h : InertiaValuationData K Ω O ϖ) {R : Type*} [FunLike R Ω Ω]
    [RingHomClass R Ω Ω] (f : R) (hf : f (algebraMap K Ω ϖ) = algebraMap K Ω ϖ) (k : ℕ) :
    ∃ i : ℕ, f (kummerRoot K Ω ϖ h.two_ne_zero k) =
      kummerZeta Ω h.two_ne_zero k ^ i * kummerRoot K Ω ϖ h.two_ne_zero k := by
  have ha := Frobenius.root_ne_zero h.ne_zero h.two_ne_zero k
  have hpow : (f (kummerRoot K Ω ϖ h.two_ne_zero k) / kummerRoot K Ω ϖ h.two_ne_zero k) ^ (2 ^ k)
      = 1 := by
    rw [div_pow, ← map_pow, kummerRoot_pow, hf, div_self ((map_ne_zero _).2 h.ne_zero)]
  have hnz : NeZero (2 ^ k) := ⟨by positivity⟩
  obtain ⟨i, -, hi⟩ := (Frobenius.isPrimitiveRoot_zeta h.two_ne_zero k).eq_pow_of_pow_eq_one hpow
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ ha]⟩

/-- **Elements of `kummerN` fix `f (α k)`** for a ring endomorphism `f` of `Ω` fixing `ϖ`. -/
theorem kummerN_fix_ringHom_root (h : InertiaValuationData K Ω O ϖ) {R : Type*} [FunLike R Ω Ω]
    [RingHomClass R Ω Ω] (f : R) (hf : f (algebraMap K Ω ϖ) = algebraMap K Ω ϖ)
    {τ : Ω ≃ₐ[K] Ω} (hτ : τ ∈ kummerN K Ω ϖ h.two_ne_zero) (k : ℕ) :
    τ (f (kummerRoot K Ω ϖ h.two_ne_zero k)) = f (kummerRoot K Ω ϖ h.two_ne_zero k) := by
  obtain ⟨i, hi⟩ := kummer_ringHom_root h f hf k
  rw [hi, map_mul, map_pow, Frobenius.zeta_fixed h τ,
    (mem_kummerN_iff ϖ h.two_ne_zero τ).1 hτ k]

omit [IsSepClosure K Ω] in
/-- An inertia element fixing `x ^ 2`, for a unit `x` of `O`, fixes `x`. -/
theorem inertia_fix_of_sq_fix (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) {x : Ω}
    (hx : O.valuation x = 1) (hsq : σ (x ^ 2) = x ^ 2) : σ x = x := by
  rw [map_pow] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
  · exact he
  · exact absurd he (h.ne_neg_of_unit σ hx)

omit [Algebra K Ω] [IsSepClosure K Ω] in
/-- Squaring is injective on the values of a valuation subring. -/
theorem valuation_eq_of_sq_eq {x y : Ω} (hxy : O.valuation x ^ 2 = O.valuation y ^ 2) :
    O.valuation x = O.valuation y := by
  rcases lt_trichotomy (O.valuation x) (O.valuation y) with hlt | heq | hgt
  · exact absurd hxy (pow_lt_pow_left₀ hlt zero_le two_ne_zero).ne
  · exact heq
  · exact absurd hxy (pow_lt_pow_left₀ hgt zero_le two_ne_zero).ne'

omit [IsSepClosure K Ω] in
/-- **Moving square roots of elements of `K` of equal valuation**: if `x ^ 2 = a`, `y ^ 2 = b`
(`a b ∈ K`), `y ≠ 0` and `v x = v y`, an inertia element moving `x` moves `y`. -/
theorem inertia_moves_of_moves_sq (h : InertiaValuationData K Ω O ϖ) (σ : Ω ≃ₐ[K] Ω) {x y : Ω}
    (hy : y ≠ 0) {a b : K} (hxa : x ^ 2 = algebraMap K Ω a) (hyb : y ^ 2 = algebraMap K Ω b)
    (hv : O.valuation x = O.valuation y) (hσ : σ x ≠ x) : σ y ≠ y := by
  intro hσy
  apply hσ
  have hvy : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hcv : O.valuation (x / y) = 1 := by rw [map_div₀, hv, div_self hvy]
  have hc2 : σ ((x / y) ^ 2) = (x / y) ^ 2 := by
    have e : (x / y) ^ 2 = algebraMap K Ω (a / b) := by rw [div_pow, hxa, hyb, map_div₀]
    rw [e, AlgEquiv.commutes]
  have hcfix := inertia_fix_of_sq_fix h σ hcv hc2
  have hxc : x = x / y * y := (div_mul_cancel₀ x hy).symm
  rw [hxc, map_mul, hcfix, hσy]

/-- **The Kummer Frobenius of `exists_kummerFrobenius` moves `α 1`.** -/
theorem kummerFrobenius_choose_moves_root (h : InertiaValuationData K Ω O ϖ) :
    (Classical.choose (exists_kummerFrobenius h)) (kummerRoot K Ω ϖ h.two_ne_zero 1) ≠
      kummerRoot K Ω ϖ h.two_ne_zero 1 := by
  intro hfix
  set F := Classical.choose (exists_kummerFrobenius h)
  obtain ⟨V, -, -, hVU, -, -, hgen⟩ := Classical.choose_spec (exists_kummerFrobenius h)
    (kummerStab K Ω ϖ h.two_ne_zero 1) (Frobenius.stab_isOpen h.two_ne_zero 1) 1
  obtain ⟨σ, hσ⟩ := Frobenius.exists_neg_root h
  obtain ⟨j, hj⟩ := hgen σ
  have hle : kummerN K Ω ϖ h.two_ne_zero ⊔ V ≤ kummerStab K Ω ϖ h.two_ne_zero 1 :=
    sup_le (fun x hx => (mem_kummerN_iff ϖ h.two_ne_zero x).1 hx 1) hVU
  have hF : F ∈ kummerStab K Ω ϖ h.two_ne_zero 1 := (mem_kummerStab_iff ϖ _ 1 F).2 hfix
  have hσmem : σ ∈ kummerStab K Ω ϖ h.two_ne_zero 1 := by
    have e : F ^ j * ((F ^ j)⁻¹ * σ) = σ := mul_inv_cancel_left _ _
    rw [← e]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hF j) (hle hj)
  have hσfix := (mem_kummerStab_iff ϖ _ 1 σ).1 hσmem
  rw [hσfix] at hσ
  have h2a : (2 : Ω) * kummerRoot K Ω ϖ h.two_ne_zero 1 = 0 := by
    linear_combination hσ
  rcases mul_eq_zero.1 h2a with h0 | h0
  · exact h.two_ne_zero h0
  · exact Frobenius.root_ne_zero h.ne_zero h.two_ne_zero 1 h0

end Abstract

section Place

open IsLocalRing StrictHenselizationGalois ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.TwoAdicCohomology

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **B1: `conjInv I_v Φ` preserves `N' = k16PlaceN'`, for every `Φ ∈ D_v`.** -/
theorem k16Place_conjInv_mem_N' (Φ : katoOddPlaceD K v Ω Ω') :
    ∀ m ∈ k16PlaceN' K v Ω Ω', conjInv (katoOddPlaceI K v Ω Ω') Φ m ∈ k16PlaceN' K v Ω Ω' := by
  rintro m ⟨τ, hτ, rfl⟩
  refine ⟨frobConj (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
    (k16Place_hΦK K v Ω Ω' Φ) τ, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_kummerN_iff]
    intro k
    change (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))).symm
      (τ ((Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)))
        (kummerRoot _ _ _ (k16PlaceIVD K v Ω Ω').two_ne_zero k))) =
          kummerRoot _ _ _ (k16PlaceIVD K v Ω Ω').two_ne_zero k
    rw [kummerN_fix_ringHom_root (k16PlaceIVD K v Ω Ω')
      (Φ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (k16Place_hϖ K v Ω Ω' Φ) hτ k,
      AlgEquiv.symm_apply_apply]
  · exact (k16Place_conjInv_eq K v Ω Ω' Φ τ).symm

omit [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `v ϖ = v ϖˢʰ` in `O`, squared roots: `v (α 1) = v (√ϖˢʰ)`. -/
theorem k16Place_valuation_root_eq_sqrt :
    (integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').valuation
        (kummerRoot (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
          (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
            (FractionRing (katoOddPlaceStrict K v Ω))
            (placeUniformizer (katoOddPlaceLocalRing K v)
              (FractionRing (katoOddPlaceLocalRing K v))))
          (k16PlaceIVD K v Ω Ω').two_ne_zero 1) =
      (integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').valuation
        (katoOddPlaceSqrtUniformizer K v Ω Ω') := by
  refine valuation_eq_of_sq_eq ?_
  rw [← map_pow, ← map_pow, Frobenius.root_one_sq, katoOddPlaceSqrtUniformizer_sq]
  exact valuation_placeUniformizer (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

/-- **B2: `F = k16PlaceF` moves `α = katoOddPlaceSqrtUniformizer`** (the hypothesis `hFα` of
`K16DeletedPlaceSpecialActive` at `F = k16PlaceF`). -/
theorem k16Place_F_moves_sqrt :
    ((k16PlaceF K v Ω Ω' : katoOddPlaceD K v Ω Ω') :
        Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠
      katoOddPlaceSqrtUniformizer K v Ω Ω' := by
  rw [k16PlaceF, katoOddPlaceInertiaEquivI_apply]
  exact inertia_moves_of_moves_sq (k16PlaceIVD K v Ω Ω') _
    (Frobenius.root_ne_zero (katoOddPlaceInertiaData K v Ω Ω').ne_zero _ 1)
    (Frobenius.root_one_sq _) (katoOddPlaceSqrtUniformizer_sq K v Ω Ω')
    (k16Place_valuation_root_eq_sqrt K v Ω Ω')
    (kummerFrobenius_choose_moves_root (k16PlaceIVD K v Ω Ω'))

end Place

end ZInQ.Contrib.K16LocalCone
