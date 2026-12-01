import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The prime coefficients of the L-function of a Weierstrass curve over `ℚ`

For a prime `q` and the finite place `v` of `ℚ` over `q`, the `q`-th coefficient of the formal
Dirichlet series `WeierstrassCurve.LFunction` is the `X`-coefficient of the inverse local
polynomial at `v`. At a place of good reduction of the minimal model this is
`a_q = q + 1 - #Ẽ(𝔽_q)`.
-/

namespace ZInQ.Manuscript.MsAppELengths

open NumberField IsDedekindDomain ArithmeticFunction WeierstrassCurve Filter

/-! ### Residue fields of the completions of `ℚ` -/

/-- The prime below a place `v` of `ℚ` is the prime `q` with `q ∈ v`. -/
theorem primesEquiv_eq_of_natCast_mem {q : ℕ} (hq : q.Prime) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = q := by
  have hmem : ((q : ℕ) : ℤ) ∈ Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) v.asIdeal := by
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hv
    simpa using this
  have hdvd := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mpr hmem
  exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator v) hq).mp hdvd

/-- The residue field of `v.adicCompletionIntegers ℚ` has cardinality the prime below `v`. -/
theorem natCard_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) := by
  set p := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e : (v.adicCompletionIntegers ℚ) ≃+* ℤ_[(p : ℕ)] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  rw [Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).toEquiv.trans
    PadicInt.residueField.toEquiv), Nat.card_zmod]

/-- Target (2): for a prime `q` and a place `v` over `q`, the residue field has `q` elements. -/
theorem natCard_residueField_adicCompletionIntegers_of_mem {q : ℕ} (hq : q.Prime)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = q := by
  rw [natCard_residueField_adicCompletionIntegers, primesEquiv_eq_of_natCast_mem hq hv]

/-- Only finitely many places of `ℚ` have residue fields of bounded cardinality. -/
instance northcott_natCard_residueField :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
  constructor
  intro b
  simp_rw [natCard_residueField_adicCompletionIntegers]
  have hfin : {p : Nat.Primes | (p : ℕ) ≤ b}.Finite :=
    (Set.finite_Iic b).preimage Nat.Primes.coe_nat_injective.injOn
  exact hfin.preimage Rat.HeightOneSpectrum.primesEquiv.injective.injOn

/-! ### Prime coefficients of products of arithmetic functions -/

theorem prod_apply_one {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → ArithmeticFunction R) (h1 : ∀ i, f i 1 = 1) : (∏ i ∈ s, f i) 1 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, mul_apply_one, h1, ih, one_mul]

theorem prod_apply_prime {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → ArithmeticFunction R) (h1 : ∀ i, f i 1 = 1) {q : ℕ} (hq : q.Prime) :
    (∏ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_apply_ne hq.ne_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ f i a * (∏ j ∈ s, f j) b), hq.divisors,
      Finset.sum_pair hq.ne_one.symm, Nat.div_one, Nat.div_self hq.pos, h1,
      prod_apply_one s f h1, ih]
    ring

/-! ### Target (1): the `q`-th coefficient of the L-function -/

/-- The `q`-th coefficient of the L-function of `W` over `ℚ` is the `X`-coefficient of the local
power series at the place over `q`. -/
theorem LFunction_apply_prime (W : WeierstrassCurve ℚ) {q : ℕ} (hq : q.Prime)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    W.LFunction q = PowerSeries.coeff 1
      ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  classical
  let N : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun p ↦
    Nat.card (IsLocalRing.ResidueField (p.adicCompletionIntegers ℚ))
  let F : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun p ↦
    (W.baseChange (p.adicCompletion ℚ)).localPowerSeries (p.adicCompletionIntegers ℚ)
  have hF : ∀ p, (F p).constantCoeff = 1 := fun p ↦ by
    simp [F, localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  have hN : ∀ p, N p = ((Rat.HeightOneSpectrum.primesEquiv p : Nat.Primes) : ℕ) :=
    natCard_residueField_adicCompletionIntegers
  obtain ⟨s, hs, hvs⟩ :=
    ((tendsTo_eulerProduct_ofPowerSeries N F hF q).and (eventually_ge_atTop {v})).exists
  change eulerProduct (fun i ↦ ofPowerSeries (N i) (F i)) q = PowerSeries.coeff 1 (F v)
  rw [← hs, prod_apply_prime s _ (fun i ↦ by simp [hF]) hq, Finset.sum_eq_single v]
  · have hNv : N v = q := natCard_residueField_adicCompletionIntegers_of_mem hq hv
    have := ofPowerSeries_apply_pow hq.one_lt (F v) 1
    rw [pow_one] at this
    rw [hNv, this]
  · intro b _ hbv
    have hp := (Rat.HeightOneSpectrum.primesEquiv b).2
    have hlt : 1 < N b := by rw [hN]; exact hp.one_lt
    rw [ofPowerSeries_apply hlt, Function.extend_apply', Pi.zero_apply]
    rintro ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hq.ne_one (by simpa using hk.symm)
    · have hdvd : N b ∣ q := hk ▸ dvd_pow_self _ hk0.ne'
      rw [hN] at hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
      apply hbv
      apply Rat.HeightOneSpectrum.primesEquiv.injective
      apply Subtype.ext
      rw [heq, primesEquiv_eq_of_natCast_mem hq hv]
  · intro hv'
    exact absurd (Finset.singleton_subset_iff.mp hvs) hv'

/-- Variant of target (1) phrased with the local Euler factor. -/
theorem LFunction_apply_prime_eq_localEulerFactor (W : WeierstrassCurve ℚ) {q : ℕ}
    (hq : q.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    W.LFunction q =
      (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) q := by
  rw [LFunction_apply_prime W hq v hv, localEulerFactor,
    natCard_residueField_adicCompletionIntegers_of_mem hq hv]
  have := ofPowerSeries_apply_pow hq.one_lt
    ((W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) 1
  rw [pow_one] at this
  rw [this]

/-! ### Target (3): the `X`-coefficient of the inverse local polynomial -/

theorem coeff_one_invOfUnit_one {R : Type*} [CommRing R] (φ : PowerSeries R) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit φ 1) = -PowerSeries.coeff 1 φ := by
  rw [PowerSeries.coeff_invOfUnit]
  simp [Finset.Nat.sum_antidiagonal_succ]

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

theorem coeff_one_localPowerSeries :
    PowerSeries.coeff 1 (W.localPowerSeries R) = -(W.localPolynomial R).coeff 1 := by
  rw [localPowerSeries, coeff_one_invOfUnit_one, Polynomial.coeff_coe]

theorem coeff_one_localPowerSeries_of_hasGoodReduction
    (h : (W.minimal R).HasGoodReduction R) :
    PowerSeries.coeff 1 (W.localPowerSeries R) =
      (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        Nat.card ((W.minimal R).reduction R).toAffine.Point := by
  rw [coeff_one_localPowerSeries, localPolynomial]
  simp [h, Polynomial.coeff_one]

theorem coeff_one_localPowerSeries_of_hasSplitMultiplicativeReduction
    (hg : ¬(W.minimal R).HasGoodReduction R)
    (hs : (W.minimal R).HasSplitMultiplicativeReduction R) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = 1 := by
  rw [coeff_one_localPowerSeries, localPolynomial]
  simp [hg, hs, Polynomial.coeff_one]

theorem coeff_one_localPowerSeries_of_nonsplit
    (hg : ¬(W.minimal R).HasGoodReduction R)
    (hs : ¬(W.minimal R).HasSplitMultiplicativeReduction R)
    (hm : (W.minimal R).HasMultiplicativeReduction R) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = -1 := by
  rw [coeff_one_localPowerSeries, localPolynomial]
  simp [hg, hs, hm, Polynomial.coeff_one]

theorem coeff_one_localPowerSeries_of_additive
    (hg : ¬(W.minimal R).HasGoodReduction R)
    (hs : ¬(W.minimal R).HasSplitMultiplicativeReduction R)
    (hm : ¬(W.minimal R).HasMultiplicativeReduction R) :
    PowerSeries.coeff 1 (W.localPowerSeries R) = 0 := by
  rw [coeff_one_localPowerSeries, localPolynomial]
  simp [hg, hs, hm, Polynomial.coeff_one]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- Target (4): a Weierstrass equation with good reduction stays of good reduction after passing
to the chosen minimal model. -/
theorem hasGoodReduction_minimal [h : W.HasGoodReduction R] :
    (W.minimal R).HasGoodReduction R := by
  obtain ⟨-, hmax⟩ := (IsMinimal.val_Δ_maximal (R := R) (W := W.minimal R))
  set C := (W.exists_isMinimal R).choose
  have hWm : W.minimal R = C • W := rfl
  have hj : C⁻¹ • W.minimal R = W := by rw [hWm, inv_smul_smul]
  have hPj : IsIntegral R (C⁻¹ • W.minimal R) := by rw [hj]; infer_instance
  have hvW : valuation_Δ_aux R (C⁻¹ • W.minimal R) = ⟨1, le_rfl⟩ := by
    apply Subtype.ext
    rw [hj, valuation_Δ_aux_eq_of_isIntegral, h.goodReduction]
  have hle : valuation_Δ_aux R ((1 : VariableChange K) • W.minimal R) ≤
      valuation_Δ_aux R (C⁻¹ • W.minimal R) := by
    rw [hvW]; exact (valuation_Δ_aux R _).2
  have h2 := hmax hPj hle
  simp only at h2
  rw [hvW, one_smul] at h2
  have h2' : 1 ≤ (valuation_Δ_aux R (W.minimal R)).1 := h2
  rw [valuation_Δ_aux_eq_of_isIntegral] at h2'
  rw [hasGoodReduction_iff]
  refine ⟨inferInstance, le_antisymm ?_ h2'⟩
  have := (valuation_Δ_aux R (W.minimal R)).2
  rwa [valuation_Δ_aux_eq_of_isIntegral] at this

end Local

/-! ### Headline -/

/-- For a prime `q` and the place `v` of `ℚ` over `q`, if the minimal model of `W` over the
completion has good reduction then `a_q = q + 1 - #Ẽ(κ_v)`. -/
theorem LFunction_apply_prime_of_hasGoodReduction (W : WeierstrassCurve ℚ) {q : ℕ}
    (hq : q.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)
    (h : ((W.baseChange (v.adicCompletion ℚ)).minimal
      (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) :
    W.LFunction q = (q : ℤ) + 1 -
      Nat.card (((W.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  rw [LFunction_apply_prime W hq v hv, coeff_one_localPowerSeries_of_hasGoodReduction _ _ h,
    natCard_residueField_adicCompletionIntegers_of_mem hq hv]

/-- Headline, with good reduction of the base change itself. -/
theorem LFunction_apply_prime_of_hasGoodReduction' (W : WeierstrassCurve ℚ) {q : ℕ}
    (hq : q.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)
    (h : (W.baseChange (v.adicCompletion ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) :
    W.LFunction q = (q : ℤ) + 1 -
      Nat.card (((W.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point :=
  LFunction_apply_prime_of_hasGoodReduction W hq v hv (hasGoodReduction_minimal _ _)

/-- Remaining (optional) leaf, not used by any theorem above: for an equation over `ℚ_v` that is
already of good reduction, the number of points of the reduction of the chosen minimal model
agrees with that of its own reduction (two minimal models differ by an integral change of
variables, Silverman, AEC VII.1.3(d)). -/
def MinimalReductionCardEq : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    [(W.baseChange (v.adicCompletion ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)],
    Nat.card (((W.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).toAffine.Point =
      Nat.card ((W.baseChange (v.adicCompletion ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).toAffine.Point

end ZInQ.Manuscript.MsAppELengths
