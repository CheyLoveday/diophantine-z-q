import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralScalar
import ZInQKernel.Contrib.OneProof.MsAppELengths.LFunctionCoeff

/-!
# The trivial bound on the prime coefficients of the L-function

Manuscript App. E, (K9)/(3.1) at `t = 0` (tex 7012–7019, 7202–7203): at an unused good prime the
central Euler factor is `#E^h(𝔽_q)/q`, and its numerator `q + 1 − χ(q) a_q` is nonzero. The file
`CentralScalar` isolates the needed input as the leaf `LFunctionCoeffBound E`:
`|a_q| ≤ q` for every prime `q`, where `a_q = E.LFunction q`.

This file proves the leaf for every Weierstrass curve over `ℚ`.

* `natCard_point_le`, `one_le_natCard_point`: for any (possibly singular) Weierstrass curve over a
  finite field `κ`, `1 ≤ #W(κ) ≤ 2 #κ + 1` (each `x ∈ κ` gives at most two `y`, the roots of a
  monic quadratic, plus the point at infinity).
* `natCast_mem_primesEquiv_symm`: the place of `ℚ` attached to the prime `q` contains `q`.
* `abs_coeff_one_localPowerSeries_le`: over a discrete valuation ring with `q` residue classes,
  the `X`-coefficient of the local power series has absolute value `≤ q`, by the four reduction
  types: at good reduction of the minimal model `a = q + 1 − #Ẽ(κ)`; otherwise `a ∈ {1, −1, 0}`.
* `abs_LFunction_le_of_mem`: `|a_q| ≤ q`, from the prime coefficient formula
  `MsAppELengths.LFunction_apply_prime` and `#𝔽_v = q`.
* `lFunctionCoeffBound_proof`: `LFunctionCoeffBound E`; `eulerCentral_ne_zero_of_prime`: the
  central Euler factor `E_q(χ_x)(0)` is nonzero at odd primes, unconditionally.

Kinds: definitions and PROVED; no leaf.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE

open NumberField IsDedekindDomain WeierstrassCurve Polynomial

/-! ### Point counts of Weierstrass curves over finite fields -/

section PointCount

variable {κ : Type*} [Field κ] (W : WeierstrassCurve κ)

/-- The quadratic in `y` cut out by the Weierstrass equation over a fixed `x`:
`y² + (a₁x + a₃) y − (x³ + a₂x² + a₄x + a₆)`. -/
def fibrePoly (x : κ) : κ[X] :=
  C 1 * X ^ 2 + C (W.a₁ * x + W.a₃) * X + C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))

theorem natDegree_fibrePoly (x : κ) : (fibrePoly W x).natDegree = 2 :=
  natDegree_quadratic one_ne_zero

theorem fibrePoly_ne_zero (x : κ) : fibrePoly W x ≠ 0 := by
  intro h
  have h2 := natDegree_fibrePoly W x
  rw [h, natDegree_zero] at h2
  exact absurd h2 (by norm_num)

/-- An affine solution `(x, y)` of the Weierstrass equation has `y` a root of `fibrePoly W x`. -/
theorem mem_roots_fibrePoly {x y : κ} (h : W.toAffine.Equation x y) :
    y ∈ (fibrePoly W x).roots := by
  rw [mem_roots (fibrePoly_ne_zero W x), IsRoot, fibrePoly]
  rw [WeierstrassCurve.Affine.equation_iff'] at h
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination h

/-- **At most `2 #κ` affine solutions** of a Weierstrass equation over a finite field. PROVED. -/
theorem card_equation_le [Finite κ] :
    Nat.card {p : κ × κ // W.toAffine.Equation p.1 p.2} ≤ 2 * Nat.card κ := by
  classical
  have := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (by intro _ _; exact Finset.mem_univ _),
    mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  calc _ ≤ (fibrePoly W x).roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp
          rw [Finset.mem_coe, Multiset.mem_toFinset, ← hp.2]
          exact mem_roots_fibrePoly W hp.1.2
        · intro p hp p' hp' h
          rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
          exact Prod.ext (hp.2.trans hp'.2.symm) h
    _ ≤ (fibrePoly W x).roots.card := Multiset.toFinset_card_le _
    _ ≤ (fibrePoly W x).natDegree := card_roots' _
    _ = 2 := natDegree_fibrePoly W x

/-- The points of `W` embed into `Option` of the affine solutions (`0 ↦ none`). -/
def pointToOption : W.toAffine.Point → Option {p : κ × κ // W.toAffine.Equation p.1 p.2}
  | .zero => none
  | .some x y h => some ⟨(x, y), h.1⟩

theorem pointToOption_injective : Function.Injective (pointToOption W) := by
  intro a b h
  cases a <;> cases b <;> simp_all [pointToOption]

theorem finite_point [Finite κ] : Finite W.toAffine.Point :=
  Finite.of_injective _ (pointToOption_injective W)

/-- **`#W(κ) ≤ 2 #κ + 1`** for any Weierstrass curve over a finite field. PROVED. -/
theorem natCard_point_le [Finite κ] : Nat.card W.toAffine.Point ≤ 2 * Nat.card κ + 1 := by
  calc Nat.card W.toAffine.Point
      ≤ Nat.card (Option {p : κ × κ // W.toAffine.Equation p.1 p.2}) :=
        Nat.card_le_card_of_injective _ (pointToOption_injective W)
    _ = Nat.card {p : κ × κ // W.toAffine.Equation p.1 p.2} + 1 := Finite.card_option
    _ ≤ 2 * Nat.card κ + 1 := Nat.add_le_add_right (card_equation_le W) 1

/-- **`1 ≤ #W(κ)`** (the point at infinity) over a finite field. PROVED. -/
theorem one_le_natCard_point [Finite κ] : 1 ≤ Nat.card W.toAffine.Point := by
  have := finite_point W
  have : Nonempty W.toAffine.Point := ⟨.zero⟩
  exact Nat.card_pos

end PointCount

/-! ### The place of `ℚ` over a prime -/

/-- The place `primesEquiv.symm q` of `ℚ` contains `q`. PROVED. -/
theorem natCast_mem_primesEquiv_symm {q : ℕ} (hq : q.Prime) :
    ((q : ℕ) : 𝓞 ℚ) ∈
      (Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq⟩ : HeightOneSpectrum (𝓞 ℚ)).asIdeal := by
  set v := (Rat.HeightOneSpectrum.primesEquiv.symm ⟨q, hq⟩ : HeightOneSpectrum (𝓞 ℚ))
  have hg : Rat.HeightOneSpectrum.natGenerator v = q :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨q, hq⟩)
  have hmem := (Rat.HeightOneSpectrum.natGenerator_dvd_iff v (n := q)).mp (by rw [hg])
  obtain ⟨x, hx, hxq⟩ := (Ideal.mem_map_of_equiv _ _).mp hmem
  have hx' : x = ((q : ℕ) : 𝓞 ℚ) :=
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by rw [hxq, map_natCast])
  rwa [← hx']

/-! ### The bound -/

/-- **The local bound `|a_v| ≤ q`**: for a Weierstrass curve `W` over the fraction field of a
discrete valuation ring `R` whose residue field has `q ≥ 1` elements, the `X`-coefficient `a_v` of
the local power series satisfies `|a_v| ≤ q`. At good reduction of the minimal model
`a_v = q + 1 − #Ẽ(κ)` with `1 ≤ #Ẽ(κ) ≤ 2q + 1`; at split multiplicative, nonsplit multiplicative
and additive reduction `a_v = 1, −1, 0`. PROVED. -/
theorem abs_coeff_one_localPowerSeries_le (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) {q : ℕ} (hq : 1 ≤ q)
    (hN : Nat.card (IsLocalRing.ResidueField R) = q) :
    |PowerSeries.coeff 1 (W.localPowerSeries R)| ≤ (q : ℤ) := by
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [MsAppELengths.coeff_one_localPowerSeries_of_hasGoodReduction _ _ hg, hN]
    have : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (by rw [hN]; omega)
    have h1 := one_le_natCard_point ((W.minimal R).reduction R)
    have h2 := natCard_point_le ((W.minimal R).reduction R)
    rw [hN] at h2
    exact abs_le.mpr ⟨by omega, by omega⟩
  by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
  · rw [MsAppELengths.coeff_one_localPowerSeries_of_hasSplitMultiplicativeReduction _ _ hg hs,
      abs_one]
    exact hq1
  by_cases hm : (W.minimal R).HasMultiplicativeReduction R
  · rw [MsAppELengths.coeff_one_localPowerSeries_of_nonsplit _ _ hg hs hm, abs_neg, abs_one]
    exact hq1
  · rw [MsAppELengths.coeff_one_localPowerSeries_of_additive _ _ hg hs hm, abs_zero]
    omega

/-- **`|a_q| ≤ q`** for a prime `q` and a place `v` of `ℚ` over `q`
(`MsAppELengths.LFunction_apply_prime`, `#𝔽_v = q`, and the local bound). PROVED. -/
theorem abs_LFunction_le_of_mem (E : WeierstrassCurve ℚ) {q : ℕ} (hq : q.Prime)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((q : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    |E.LFunction q| ≤ (q : ℤ) := by
  rw [MsAppELengths.LFunction_apply_prime E hq v hv]
  exact abs_coeff_one_localPowerSeries_le _ _ hq.one_lt.le
    (MsAppELengths.natCard_residueField_adicCompletionIntegers_of_mem hq hv)

/-- `LFunctionCoeffBound E` for every Weierstrass curve over `ℚ`. PROVED. -/
theorem lFunctionCoeffBound_of_weierstrass (E : WeierstrassCurve ℚ) : LFunctionCoeffBound E :=
  fun _ hq => abs_LFunction_le_of_mem E hq _ (natCast_mem_primesEquiv_symm hq)

/-- **The leaf `LFunctionCoeffBound` of `CentralScalar`**: `|a_q| ≤ q` for every prime `q`.
PROVED (the ellipticity hypothesis is not needed). -/
theorem lFunctionCoeffBound_proof (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    LFunctionCoeffBound E :=
  lFunctionCoeffBound_of_weierstrass E

/-- **`E_q(χ_x)(0) ≠ 0`** at odd primes, unconditionally (`eulerCentral_ne_zero` with the leaf
discharged). PROVED. -/
theorem eulerCentral_ne_zero_of_prime (E : WeierstrassCurve ℚ) {N : ℕ}
    (fam : ZInQ.Manuscript.RC.Even.BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)
    {q : ℕ} (hqp : q.Prime) (hq : Odd q) : eulerCentral E fam hN x q ≠ 0 :=
  eulerCentral_ne_zero E fam hN x (lFunctionCoeffBound_of_weierstrass E) hqp hq

end ZInQ.Manuscript.Ms2AppE
