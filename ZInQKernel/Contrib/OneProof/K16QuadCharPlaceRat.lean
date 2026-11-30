import ZInQKernel.Contrib.OneProof.K16QuadCharPlace

/-!
# K16 lane L4, edition 8, quadratic-character sub-lane: the valuation hypothesis over `ℚ`

For `K = ℚ`, a deleted odd place `v` containing the prime `q`, and `h ∈ ℚˣ` with
`padicValRat q h` odd, the valuation hypothesis `K16QuadPlaceOddVal ℚ v h` holds
(`k16QuadPlace_oddVal_rat`): the image of `q` is a uniformizer of `R = katoOddPlaceLocalRing ℚ v`
(`k16QuadPlace_irreducible_rat`, since `v = (q)` in `𝓞 ℚ ≅ ℤ`) and
`h = q ^ (padicValRat q h) * (a / b)` with `a`, `b` integers prime to `q`, units of `R`.

Consequently `k16CurveInputs_ofQuadChar_rat`: over `ℚ`, the fields `quad_open`, `quad_fix`,
`quad_neg` of `K16CurveInputs` hold for `ε = quadChar s hs hs0 ∘ ρ`, `s ^ 2 = h`, as soon as
`q ∈ v` and `padicValRat q h` is odd (at active places).
-/

noncomputable section

open NumberField IsLocalRing ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even

namespace ZInQ.Contrib.K16LocalCone

section Rat

variable {M : ℕ} (v : oddClosedSupport ℚ M)

/-- An integer is `q ^ (padicValInt q z)` times an integer prime to `q`. -/
theorem k16QuadPlace_int_decomp {q : ℕ} (hq : q.Prime) {z : ℤ} (hz : z ≠ 0) :
    ∃ a : ℤ, z = (q : ℤ) ^ padicValInt q z * a ∧ ¬ (q : ℤ) ∣ a := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := padicValInt_dvd (p := q) z
  refine ⟨a, ha, ?_⟩
  rintro ⟨b, hb⟩
  have hdvd : (q : ℤ) ^ (padicValInt q z + 1) ∣ z := by
    refine ⟨b, ?_⟩
    nth_rewrite 1 [ha]
    rw [hb, pow_succ]
    ring
  rcases (padicValInt_dvd_iff (padicValInt q z + 1) z).1 hdvd with h0 | hle
  · exact hz h0
  · exact Nat.not_succ_le_self _ hle

/-- `(q) = v` in `𝓞 ℚ`. -/
theorem k16QuadPlace_span_eq_rat {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) :
    Ideal.span {(q : 𝓞 ℚ)} = v.1.asIdeal := by
  have hprime : Prime (q : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
    exact Nat.prime_iff_prime_int.mp hq
  have hspan : (Ideal.span {(q : 𝓞 ℚ)}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have hmax : (Ideal.span {(q : 𝓞 ℚ)}).IsMaximal := by
    refine hspan.isMaximal ?_
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hprime.ne_zero
  refine hmax.eq_of_le v.1.isPrime.ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hqv

/-- An integer prime to `q` is outside `v`. -/
theorem k16QuadPlace_not_mem_rat {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) {a : ℤ}
    (ha : ¬ (q : ℤ) ∣ a) : (a : 𝓞 ℚ) ∉ v.1.asIdeal := by
  rw [← k16QuadPlace_span_eq_rat v hq hqv, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  apply ha
  refine ⟨Rat.ringOfIntegersEquiv c, ?_⟩
  have := congrArg Rat.ringOfIntegersEquiv hc
  rwa [map_intCast, map_mul, map_natCast] at this

/-- **The image of `q` is a uniformizer of `R = katoOddPlaceLocalRing ℚ v`.** -/
theorem k16QuadPlace_irreducible_rat [NeZero M] {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) :
    Irreducible ((q : ℕ) : katoOddPlaceLocalRing ℚ v) := by
  have hmap := congrArg (Ideal.map (algebraMap (𝓞 ℚ) (katoOddPlaceLocalRing ℚ v)))
    (k16QuadPlace_span_eq_rat v hq hqv)
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal v.1.asIdeal (katoOddPlaceLocalRing ℚ v),
    ← hmap, Ideal.map_span, Set.image_singleton, map_natCast]

/-- An integer prime to `q` is a unit of `R`. -/
theorem k16QuadPlace_isUnit_rat {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) {a : ℤ}
    (ha : ¬ (q : ℤ) ∣ a) : IsUnit ((a : ℤ) : katoOddPlaceLocalRing ℚ v) := by
  have h := IsLocalization.map_units (katoOddPlaceLocalRing ℚ v)
    (⟨(a : 𝓞 ℚ), k16QuadPlace_not_mem_rat v hq hqv ha⟩ : v.1.asIdeal.primeCompl)
  rwa [map_intCast] at h

/-- **The valuation hypothesis over `ℚ`**: if `q ∈ v` and `padicValRat q h` is odd, then
`K16QuadPlaceOddVal ℚ v h`. -/
theorem k16QuadPlace_oddVal_rat [NeZero M] {q : ℕ} (hq : q.Prime) (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal)
    {h : ℚ} (h0 : h ≠ 0) (hodd : Odd (padicValRat q h)) : K16QuadPlaceOddVal ℚ v h := by
  have hnum0 : h.num ≠ 0 := Rat.num_ne_zero.2 h0
  have hden0 : (h.den : ℤ) ≠ 0 := by exact_mod_cast h.den_nz
  obtain ⟨a, ha, hqa⟩ := k16QuadPlace_int_decomp hq hnum0
  obtain ⟨b, hb, hqb⟩ := k16QuadPlace_int_decomp hq hden0
  rw [padicValInt.of_nat] at hb
  set kn := padicValInt q h.num with hkn
  set kd := padicValNat q h.den with hkd
  have hua := k16QuadPlace_isUnit_rat v hq hqv hqa
  have hub := k16QuadPlace_isUnit_rat v hq hqv hqb
  refine ⟨(q : katoOddPlaceLocalRing ℚ v), padicValRat q h, hua.unit * hub.unit⁻¹,
    k16QuadPlace_irreducible_rat v hq hqv, hodd, ?_⟩
  set F := FractionRing (katoOddPlaceLocalRing ℚ v)
  set ι := algebraMap (katoOddPlaceLocalRing ℚ v) F
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hq0 : (q : F) ≠ 0 := by
    rw [← map_natCast ι, ne_eq, map_eq_zero_iff _ hinj]
    exact (k16QuadPlace_irreducible_rat v hq hqv).ne_zero
  have hb0 : (b : F) ≠ 0 := by
    rw [← map_intCast ι, ne_eq, map_eq_zero_iff _ hinj]
    exact hub.ne_zero
  have hu : ι ((hua.unit * hub.unit⁻¹ : (katoOddPlaceLocalRing ℚ v)ˣ) :
      katoOddPlaceLocalRing ℚ v) = (a : F) / (b : F) := by
    rw [Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, map_intCast,
      map_intCast, div_eq_mul_inv]
  rw [hu, map_natCast, padicValRat_def]
  have hnum : (h.num : F) = (q : F) ^ kn * (a : F) := by
    rw [ha, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hden' : (h.den : F) = (q : F) ^ kd * (b : F) := by
    rw [← Int.cast_natCast (R := F), hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [Rat.cast_def, hnum, hden', zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  have hqk : (q : F) ^ kd ≠ 0 := pow_ne_zero _ hq0
  field_simp
  rw [← hkn, ← hkd]
  ring

end Rat

section RatCurve

variable {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}

variable {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']

variable {Qbar : Type} [Field Qbar] [CharZero Qbar] [Algebra.IsIntegral ℚ Qbar]

/-- **`K16CurveInputs` over `ℚ` with `ε = quadChar s hs hs0 ∘ ρ`**, `s ^ 2 = h`, at a place `v`
containing the prime `q` with `padicValRat q h` odd (at active places). -/
theorem k16CurveInputs_ofQuadChar_rat {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    {ρT : katoOddPlaceD ℚ v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {qa : ℕ}
    {Φ : katoOddPlaceD ℚ v Ω Ω'} {good active : Prop}
    (ρ : katoOddPlaceD ℚ v Ω Ω' →* Gal(Qbar/ℚ)) (hρ : Continuous ρ) (ε₀ : Qbar →+* Ω')
    (hρε : ∀ (δ : katoOddPlaceD ℚ v Ω Ω') (y : Qbar),
      ε₀ (ρ δ y) = (δ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing ℚ v))) (ε₀ y))
    (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) {q : ℕ} (hq : q.Prime)
    (hqv : (q : 𝓞 ℚ) ∈ v.1.asIdeal) (hodd : active → Odd (padicValRat q h))
    (hrank : Module.finrank ℤ_[2] T = 2) (hcont : IsTwoAdicContinuous ρT)
    (hcharpoly : good → Fr₀.charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((a : ℤ) : ℤ_[2]) * Polynomial.X +
        Polynomial.C ((qa : ℕ) : ℤ_[2]))
    (hnos : good → ∀ n : ℕ, ∀ σ ∈ katoOddPlaceI ℚ v Ω Ω', ∀ x : T,
      ρT σ x - x ∈ twoPowSub T n)
    (hfrob : ∀ x : T, ρT Φ x = Fr₀ x) :
    K16CurveInputs ℚ v Ω Ω' ρT Fr₀ a qa Φ good active (k16QuadPlaceChar ρ s hs hs0) := by
  have h0 : h ≠ 0 := by
    rintro rfl
    apply hs0
    have : s ^ 2 = 0 := by rw [hs, Rat.cast_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact k16CurveInputs_ofQuadChar ρ hρ ε₀ hρε s hs hs0
    (fun ha => k16QuadPlace_oddVal_rat v hq hqv h0 (hodd ha)) hrank hcont hcharpoly hnos hfrob

end RatCurve

end ZInQ.Contrib.K16LocalCone
