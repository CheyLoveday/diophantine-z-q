import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Euler product of the L-series of a Weierstrass curve over `ℚ`

For a rational prime `p` let `vAt p` be the corresponding height-one prime of `𝓞 ℚ`.

* Part (a): local facts at `vAt p`, obtained by transport along the `ℤ`-algebra isomorphism
  between `ℤ_[p]` and the completed integers at `vAt p`: the residue field has `p` elements and
  characteristic `p`, divisibility of integers is detected by powers of the maximal ideal, squares
  in the residue field are squares in `ZMod p`, and point counts of reductions of integral
  Weierstrass curves agree with those over `ZMod p`.
* Part (b): for `3 < re s` the L-series of `E` converges absolutely and equals the product over
  primes of the inverses of Mathlib's local polynomials evaluated at `p ^ (-s)`.

The convergence bound is elementary: a curve over a field with `q` elements has at most
`2 q + 1` points, so the local coefficients at `p` are bounded by `(2 p) ^ k`, whence
`|a_n| ≤ n ^ 2`.
-/

open IsDedekindDomain NumberField Rat.HeightOneSpectrum IsLocalRing

namespace ZInQ.Manuscript.RC.Even.KatoLS

/-- The height-one prime of `𝓞 ℚ` at a rational prime `p`. -/
noncomputable abbrev vAt (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) :=
  (primesEquiv (R := 𝓞 ℚ)).symm p

local instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The ring isomorphism `ℤ_[p] ≃+* 𝒪_{v_p}`. -/
noncomputable def padicEquivO (p : Nat.Primes) :
    ℤ_[p] ≃+* (vAt p).adicCompletionIntegers ℚ :=
  (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).toRingEquiv

theorem maximalIdeal_eq_map (p : Nat.Primes) :
    maximalIdeal ((vAt p).adicCompletionIntegers ℚ) =
      (maximalIdeal ℤ_[p]).map (padicEquivO p) := by
  ext y
  rw [Ideal.mem_map_of_equiv]
  obtain ⟨x, rfl⟩ := (padicEquivO p).surjective y
  constructor
  · intro h
    refine ⟨x, ?_, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at h ⊢
    exact fun hx => h (hx.map _)
  · rintro ⟨z, hz, hzx⟩
    rw [(padicEquivO p).injective hzx] at hz
    rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
    intro hx
    apply hz
    simpa using hx.map (padicEquivO p).symm

theorem maximalIdeal_pow_eq_span (p : Nat.Primes) (k : ℕ) :
    maximalIdeal ((vAt p).adicCompletionIntegers ℚ) ^ k =
      Ideal.span {(((p : ℕ) : (vAt p).adicCompletionIntegers ℚ)) ^ k} := by
  rw [maximalIdeal_eq_map, ← Ideal.map_pow, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem intCast_mem_maximalIdeal_pow_iff (p : Nat.Primes) (n : ℤ) (k : ℕ) :
    (n : (vAt p).adicCompletionIntegers ℚ) ∈ (maximalIdeal ((vAt p).adicCompletionIntegers ℚ)) ^ k ↔
      ((p : ℕ) : ℤ) ^ k ∣ n := by
  rw [maximalIdeal_pow_eq_span, Ideal.mem_span_singleton,
    ← map_intCast (padicEquivO p) n, ← map_natCast (padicEquivO p), ← map_pow,
    map_dvd_iff, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_int_le_pow_iff_dvd]

theorem residue_intCast_eq_zero_iff (p : Nat.Primes) (n : ℤ) :
    residue ((vAt p).adicCompletionIntegers ℚ) (n : (vAt p).adicCompletionIntegers ℚ) = 0 ↔
      ((p : ℕ) : ℤ) ∣ n := by
  rw [residue_eq_zero_iff, ← pow_one (maximalIdeal _), intCast_mem_maximalIdeal_pow_iff, pow_one]

/-- The residue field at `v_p` is `ZMod p`. -/
noncomputable def residueEquiv (p : Nat.Primes) :
    ResidueField ((vAt p).adicCompletionIntegers ℚ) ≃+* ZMod p :=
  (ResidueField.mapEquiv (padicEquivO p).symm).trans PadicInt.residueField

theorem card_residueField_vAt (p : Nat.Primes) :
    Nat.card (ResidueField ((vAt p).adicCompletionIntegers ℚ)) = p := by
  rw [Nat.card_congr (residueEquiv p).toEquiv, Nat.card_zmod]

theorem ringChar_residueField_vAt (p : Nat.Primes) :
    ringChar (ResidueField ((vAt p).adicCompletionIntegers ℚ)) = p := by
  have : CharP (ResidueField ((vAt p).adicCompletionIntegers ℚ)) p :=
    charP_of_injective_ringHom (f := ((residueEquiv p).symm : ZMod p →+* _))
      (residueEquiv p).symm.injective p
  exact ringChar.eq _ _

theorem isSquare_residue_intCast_iff (p : Nat.Primes) (n : ℤ) :
    IsSquare (residue ((vAt p).adicCompletionIntegers ℚ) (n : (vAt p).adicCompletionIntegers ℚ)) ↔
      IsSquare (n : ZMod p) := by
  rw [map_intCast]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨residueEquiv p r, by rw [← map_intCast (residueEquiv p), hr, map_mul]⟩
  · rintro ⟨r, hr⟩
    exact ⟨(residueEquiv p).symm r, by
      rw [← map_intCast (residueEquiv p).symm, hr, map_mul]⟩

/-- Weierstrass point counts are invariant under field isomorphisms. -/
theorem natCard_point_congr {K L : Type*} [Field K] [Field L] (φ : K ≃+* L)
    (W : WeierstrassCurve ℤ) :
    Nat.card (W.map (algebraMap ℤ K)).toAffine.Point =
      Nat.card (W.map (algebraMap ℤ L)).toAffine.Point := by
  classical
  let f : K →ₐ[ℤ] L := (φ : K →+* L).toIntAlgHom
  let g : L →ₐ[ℤ] K := (φ.symm : L →+* K).toIntAlgHom
  have hfg : f.comp g = AlgHom.id ℤ L := AlgHom.ext fun x => by simp [f, g]
  show Nat.card (W.toAffine.baseChange K).Point = Nat.card (W.toAffine.baseChange L).Point
  refine Nat.card_eq_of_bijective (WeierstrassCurve.Affine.Point.map f)
    ⟨WeierstrassCurve.Affine.Point.map_injective f, fun P => ⟨WeierstrassCurve.Affine.Point.map g P, ?_⟩⟩
  rw [WeierstrassCurve.Affine.Point.map_map, hfg]
  cases P <;> rfl

theorem natCard_point_reduction_eq (p : Nat.Primes) (W : WeierstrassCurve ℤ) :
    Nat.card ((W.map (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ))).map
        (residue ((vAt p).adicCompletionIntegers ℚ))).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  rw [WeierstrassCurve.map_map,
    show (residue ((vAt p).adicCompletionIntegers ℚ)).comp
        (algebraMap ℤ ((vAt p).adicCompletionIntegers ℚ)) =
      algebraMap ℤ (ResidueField ((vAt p).adicCompletionIntegers ℚ)) from Subsingleton.elim _ _,
    show Int.castRingHom (ZMod p) = algebraMap ℤ (ZMod p) from Subsingleton.elim _ _]
  exact natCard_point_congr (residueEquiv p) W


/-! ### Power series bounds -/

theorem coeff_invOfUnit_quadratic_bound (a b : ℤ) (B : ℕ) (ha : |a| ≤ B)
    (hab : |a| * B + |b| ≤ (B : ℤ) ^ 2) (k : ℕ) :
    |PowerSeries.coeff k (PowerSeries.invOfUnit
      (((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ)) :
        PowerSeries ℤ) 1)| ≤ (B : ℤ) ^ k := by
  set P := PowerSeries.invOfUnit
      (((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 : Polynomial ℤ)) :
        PowerSeries ℤ) 1 with hPdef
  have hmul : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * P = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have hexp : ((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
      Polynomial ℤ) : PowerSeries ℤ) * P =
      P - PowerSeries.C a * (PowerSeries.X * P) + PowerSeries.C b * (PowerSeries.X ^ 2 * P) := by
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    ring
  rw [hexp] at hmul
  have h0 : PowerSeries.coeff 0 P = 1 := by
    have := congrArg (PowerSeries.coeff 0) hmul
    simpa using this
  have h1 : PowerSeries.coeff 1 P = a := by
    have := congrArg (PowerSeries.coeff 1) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at this
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul'] at this
    simp only [h0] at this
    norm_num at this
    linarith
  have hrec : ∀ k, PowerSeries.coeff (k + 2) P =
      a * PowerSeries.coeff (k + 1) P - b * PowerSeries.coeff k P := by
    intro k
    have := congrArg (PowerSeries.coeff (k + 2)) hmul
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at this
    rw [show k + 2 = (k + 1) + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      show k + 1 + 1 = k + 2 from rfl, PowerSeries.coeff_X_pow_mul] at this
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false] at this
    linarith
  have hB : (0 : ℤ) ≤ B := by positivity
  have key : ∀ k, |PowerSeries.coeff k P| ≤ (B : ℤ) ^ k ∧
      |PowerSeries.coeff (k + 1) P| ≤ (B : ℤ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [h0], by simpa [h1] using ha⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec]
      calc |a * PowerSeries.coeff (k + 1) P - b * PowerSeries.coeff k P|
          ≤ |a * PowerSeries.coeff (k + 1) P| + |b * PowerSeries.coeff k P| := abs_sub _ _
        _ = |a| * |PowerSeries.coeff (k + 1) P| + |b| * |PowerSeries.coeff k P| := by
          rw [abs_mul, abs_mul]
        _ ≤ |a| * (B : ℤ) ^ (k + 1) + |b| * (B : ℤ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ih.1 (abs_nonneg _))
        _ = (|a| * B + |b|) * (B : ℤ) ^ k := by ring
        _ ≤ (B : ℤ) ^ 2 * (B : ℤ) ^ k := mul_le_mul_of_nonneg_right hab (by positivity)
        _ = (B : ℤ) ^ (k + 1 + 1) := by ring
  exact (key k).1

/-! ### Point counts over finite fields -/

open Classical in
theorem card_filter_equation_le {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) (x : F) :
    (Finset.univ.filter (fun y => W.toAffine.Equation x y)).card ≤ 2 := by
  set Q : Polynomial F := Polynomial.C 1 * Polynomial.X ^ 2 +
    Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X +
    Polynomial.C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) with hQ
  have hdeg : Q.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  rw [← hdeg]
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy
  rw [Finset.mem_val, Finset.mem_filter] at hy
  rw [Polynomial.mem_roots hQ0, Polynomial.IsRoot.def, hQ]
  have := (WeierstrassCurve.Affine.equation_iff x y).1 hy.2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination this

theorem natCard_point_le {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Nat.card W.toAffine.Point ≤ 2 * Nat.card F + 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let S := {xy : F × F // W.toAffine.Equation xy.1 xy.2}
  let i : W.toAffine.Point → Option S := fun P => match P with
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hi : Function.Injective i := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hxy
    · rfl
    · simp [i] at hxy
    · simp [i] at hxy
    · simp only [Option.some.injEq, i] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      rfl
  have hS : Nat.card S ≤ 2 * Nat.card F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type, Nat.card_eq_fintype_card]
    calc _ ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => by
          rw [← Finset.card_filter]
          convert card_filter_equation_le W x
      _ = 2 * Fintype.card F := by simp [mul_comm]
  calc Nat.card W.toAffine.Point ≤ Nat.card (Option S) := Nat.card_le_card_of_injective i hi
    _ = Nat.card S + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
    _ ≤ 2 * Nat.card F + 1 := by omega


/-! ### Local polynomial facts over a DVR -/

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

theorem constantCoeff_localPolynomial :
    PowerSeries.constantCoeff ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
  rw [Polynomial.constantCoeff_coe, WeierstrassCurve.localPolynomial]
  split_ifs <;> simp

theorem constantCoeff_localPowerSeries :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  rw [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
  simp

theorem localPolynomial_mul_localPowerSeries :
    ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_localPolynomial]; simp)

theorem abs_coeff_localPowerSeries_le (hq : 2 ≤ Nat.card (ResidueField R)) (k : ℕ) :
    |PowerSeries.coeff k (W.localPowerSeries R)| ≤ (2 * Nat.card (ResidueField R) : ℤ) ^ k := by
  have hfin : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
  have h1 : (1 : ℤ) ≤ 2 * Nat.card (ResidueField R) := by omega
  have bad : ∀ a b : ℤ, |a| ≤ 1 → b = 0 →
      |PowerSeries.coeff k (PowerSeries.invOfUnit
        (((1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
          Polynomial ℤ)) : PowerSeries ℤ) 1)| ≤ (2 * Nat.card (ResidueField R) : ℤ) ^ k := by
    intro a b ha hb
    refine (coeff_invOfUnit_quadratic_bound a b 1 (by simpa using ha) ?_ k).trans ?_
    · subst hb; simpa using ha
    · exact pow_le_pow_left₀ (by norm_num) (by simpa using h1) k
  rw [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
  split_ifs with hg hs hm
  · set q := Nat.card (ResidueField R)
    set N := Nat.card ((W.minimal R).reduction R).toAffine.Point
    have hN : N ≤ 2 * q + 1 := natCard_point_le _
    have := coeff_invOfUnit_quadratic_bound ((q : ℤ) + 1 - N) q (2 * q)
      (by rw [abs_le]; push_cast; omega)
      (by
        have ha : |(q : ℤ) + 1 - N| ≤ q + 1 := by rw [abs_le]; omega
        rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
        push_cast
        nlinarith) k
    simpa using this
  · simpa using bad 1 0 (by simp) rfl
  · simpa using bad (-1) 0 (by simp) rfl
  · simpa using bad 0 0 (by simp) rfl

end LocalField

/-! ### The global L-function -/

open ArithmeticFunction

theorem card_residueField (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = primesEquiv v := by
  obtain ⟨p, rfl⟩ := (primesEquiv (R := 𝓞 ℚ)).symm.surjective v
  rw [card_residueField_vAt, Equiv.apply_symm_apply]

scoped instance northcott_card :
    Northcott (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      Nat.card (ResidueField (v.adicCompletionIntegers ℚ))) := by
  refine ⟨fun b => ?_⟩
  have h1 : {p : Nat.Primes | (p : ℕ) ≤ b}.Finite :=
    (Set.finite_le_nat b).preimage Subtype.val_injective.injOn
  refine (h1.preimage (primesEquiv (R := 𝓞 ℚ)).injective.injOn).subset fun v hv => ?_
  simpa [card_residueField] using hv

theorem mul_apply_of_agree {S : Type*} [Semiring S] (F G : ArithmeticFunction S) (N : ℕ)
    (h : ∀ d, d ∣ N → G d = (1 : ArithmeticFunction S) d) : (F * G) N = F N := by
  rw [mul_apply]
  rw [Finset.sum_congr rfl fun x hx => by
    rw [h x.2 (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx))],
    ← mul_apply, mul_one]

theorem prod_agree {S : Type*} [CommSemiring S] {ι : Type*} (F : ι → ArithmeticFunction S)
    (N : ℕ) (t : Finset ι) (h : ∀ i ∈ t, ∀ d, d ∣ N → F i d = (1 : ArithmeticFunction S) d) :
    ∀ d, d ∣ N → (∏ i ∈ t, F i) d = (1 : ArithmeticFunction S) d := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    intro d hd
    rw [Finset.prod_insert hi, mul_apply_of_agree _ _ d fun e he =>
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) e (he.trans hd)]
    exact h i (Finset.mem_insert_self i t) d hd

/-- The Euler factor at `v` agrees with `1` on divisors of `p ^ k` when `v ≠ v_p`. -/
theorem localEulerFactor_agree (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ≠ vAt p) :
    ∀ d, d ∣ (p : ℕ) ^ k →
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) d =
        (1 : ArithmeticFunction ℤ) d := by
  intro d hd
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow p.2).1 hd
  have hℓ : (primesEquiv v : ℕ) ≠ p := by
    intro h
    apply hv
    rw [vAt, ← Subtype.ext h, Equiv.symm_apply_apply]
  rw [WeierstrassCurve.localEulerFactor, card_residueField]
  rcases j with _ | j
  · simp [constantCoeff_localPowerSeries]
  · rw [ofPowerSeries_apply (primesEquiv v).2.one_lt, Function.extend_apply', Pi.zero_apply,
      one_apply_ne]
    · exact (Nat.one_lt_pow (Nat.succ_ne_zero j) p.2.one_lt).ne'
    · rintro ⟨i, hi⟩
      rcases i with _ | i
      · exact (Nat.one_lt_pow (Nat.succ_ne_zero j) p.2.one_lt).ne' (by simpa using hi.symm)
      · have : (primesEquiv v : ℕ) ∣ (p : ℕ) ^ (j + 1) :=
          hi ▸ dvd_pow_self _ (Nat.succ_ne_zero i)
        exact hℓ ((Nat.prime_dvd_prime_iff_eq (primesEquiv v).2 p.2).1
          ((primesEquiv v).2.dvd_of_dvd_pow this))

theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p : Nat.Primes) (k : ℕ) :
    E.LFunction ((p : ℕ) ^ k) =
      PowerSeries.coeff k ((E.baseChange ((vAt p).adicCompletion ℚ)).localPowerSeries
        ((vAt p).adicCompletionIntegers ℚ)) := by
  classical
  have hev := tendsTo_eulerProduct_ofPowerSeries
    (fun v : HeightOneSpectrum (𝓞 ℚ) => Nat.card (ResidueField (v.adicCompletionIntegers ℚ)))
    (fun v => (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ))
    (fun v => constantCoeff_localPowerSeries _ _) ((p : ℕ) ^ k)
  obtain ⟨s, hs, hvs⟩ := (hev.and (Filter.eventually_ge_atTop {vAt p})).exists
  rw [WeierstrassCurve.LFunction]
  simp only [WeierstrassCurve.localEulerFactor] at hs ⊢
  rw [← hs, ← Finset.mul_prod_erase s _ (hvs (Finset.mem_singleton_self _)),
    mul_apply_of_agree _ _ _ (prod_agree _ _ _ fun v hv => by
      have := localEulerFactor_agree E p k v (Finset.ne_of_mem_erase hv)
      simpa [WeierstrassCurve.localEulerFactor] using this)]
  rw [card_residueField_vAt, ofPowerSeries_apply_pow p.2.one_lt]

theorem isMultiplicative_LFunction (E : WeierstrassCurve ℚ) : E.LFunction.IsMultiplicative := by
  refine isMultiplicative_eulerProduct _ fun v => ?_
  refine isMultiplicative_ofPowerSeries_of_isPrimePow _ ?_ _ (constantCoeff_localPowerSeries _ _)
  rw [card_residueField]
  exact (primesEquiv v).2.isPrimePow

theorem abs_LFunction_le (E : WeierstrassCurve ℚ) (n : ℕ) : |E.LFunction n| ≤ (n : ℤ) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq _ =>
    let pp : Nat.Primes := ⟨q, hq⟩
    have hc : Nat.card (ResidueField ((vAt pp).adicCompletionIntegers ℚ)) = q :=
      card_residueField_vAt pp
    rw [show q ^ k = (pp : ℕ) ^ k from rfl, LFunction_prime_pow E pp k]
    refine (abs_coeff_localPowerSeries_le _ _ (by rw [hc]; exact hq.two_le) k).trans ?_
    rw [hc, show ((pp : ℕ) : ℕ) = q from rfl]
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    have h2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
  | zero => simp
  | one => simp [(isMultiplicative_LFunction E).map_one]
  | coprime a b _ _ hab ha hb =>
    rw [(isMultiplicative_LFunction E).map_mul_of_coprime hab, abs_mul]
    push_cast
    rw [mul_pow]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)


/-! ### The analytic Euler product -/

/-- Mathlib's local polynomial of `E` at `p`. -/
noncomputable def localPoly (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Polynomial ℤ :=
  (E.baseChange ((vAt p).adicCompletion ℚ)).localPolynomial ((vAt p).adicCompletionIntegers ℚ)

theorem hasSum_coeff_mul_poly (P : PowerSeries ℤ) (x S : ℂ)
    (hP : HasSum (fun n => ((PowerSeries.coeff n P : ℤ) : ℂ) * x ^ n) S) (f : Polynomial ℤ) :
    HasSum (fun n => ((PowerSeries.coeff n ((f : PowerSeries ℤ) * P) : ℤ) : ℂ) * x ^ n)
      (f.eval₂ (Int.castRingHom ℂ) x * S) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simpa only [Polynomial.coe_add, add_mul, map_add, Int.cast_add, Polynomial.eval₂_add]
      using hf.add hg
  | monomial i a =>
    rw [Polynomial.coe_monomial, Polynomial.eval₂_monomial, ← hasSum_nat_add_iff' i,
      PowerSeries.monomial_eq_C_mul_X_pow]
    have h1 : ∀ n, ((PowerSeries.coeff (n + i) (PowerSeries.C a * PowerSeries.X ^ i * P) : ℤ) : ℂ) *
        x ^ (n + i) = ((a : ℂ) * x ^ i) * (((PowerSeries.coeff n P : ℤ) : ℂ) * x ^ n) := by
      intro n
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul]
      push_cast
      ring
    have h2 : ∑ j ∈ Finset.range i,
        ((PowerSeries.coeff j (PowerSeries.C a * PowerSeries.X ^ i * P) : ℤ) : ℂ) * x ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : ¬ i ≤ j := by simpa using hj
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp [hij]
    rw [h2, sub_zero]
    simp only [h1, Int.coe_castRingHom]
    exact hP.mul_left _

theorem term_prime_pow (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) (e : ℕ) :
    LSeries.term (fun n => (E.LFunction n : ℂ)) s ((p : ℕ) ^ e) =
      ((PowerSeries.coeff e ((E.baseChange ((vAt p).adicCompletion ℚ)).localPowerSeries
        ((vAt p).adicCompletionIntegers ℚ)) : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ e := by
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), LFunction_prime_pow,
    Complex.cpow_neg, inv_pow, ← Complex.cpow_nat_mul, Nat.cast_pow,
    Complex.natCast_cpow_natCast_mul, div_eq_mul_inv]

theorem tsum_term_prime_pow (E : WeierstrassCurve ℚ) {s : ℂ}
    (hsum : LSeriesSummable (fun n => (E.LFunction n : ℂ)) s) (p : Nat.Primes) :
    ∑' e, LSeries.term (fun n => (E.LFunction n : ℂ)) s ((p : ℕ) ^ e) =
      ((localPoly E p).eval₂ (Int.castRingHom ℂ) ((p : ℂ) ^ (-s)))⁻¹ := by
  have hS : HasSum (fun e => ((PowerSeries.coeff e
      ((E.baseChange ((vAt p).adicCompletion ℚ)).localPowerSeries
        ((vAt p).adicCompletionIntegers ℚ)) : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ e)
      (∑' e, LSeries.term (fun n => (E.LFunction n : ℂ)) s ((p : ℕ) ^ e)) := by
    have := ((show Summable (LSeries.term (fun n => (E.LFunction n : ℂ)) s) from hsum).comp_injective
      (Nat.pow_right_injective p.2.two_le)).hasSum
    simpa only [Function.comp_def, term_prime_pow] using this
  have h := hasSum_coeff_mul_poly _ _ _ hS (localPoly E p)
  rw [show ((localPoly E p : Polynomial ℤ) : PowerSeries ℤ) *
      (E.baseChange ((vAt p).adicCompletion ℚ)).localPowerSeries
        ((vAt p).adicCompletionIntegers ℚ) = 1 from
    localPolynomial_mul_localPowerSeries _ _] at h
  have h1 : HasSum (fun n => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) *
      ((p : ℂ) ^ (-s)) ^ n) 1 := by
    have : (fun n => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * ((p : ℂ) ^ (-s)) ^ n) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      rw [PowerSeries.coeff_one]
      split_ifs with hn <;> simp [hn]
    rw [this]
    exact hasSum_ite_eq 0 1
  exact eq_inv_of_mul_eq_one_right (h.unique h1)

theorem LSeries_hasProd_localPoly (E : WeierstrassCurve ℚ) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) s ∧
    HasProd (fun p : Nat.Primes =>
        ((localPoly E p).eval₂ (Int.castRingHom ℂ) ((p : ℂ) ^ (-s)))⁻¹) (E.LSeries s) := by
  have hsum : LSeriesSummable (fun n => (E.LFunction n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 3) hs ⟨1, fun n _ => ?_⟩
    rw [one_mul, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Complex.norm_intCast]
    exact_mod_cast abs_LFunction_le E n
  refine ⟨hsum, ?_⟩
  have hmult := isMultiplicative_LFunction E
  have hprod := EulerProduct.eulerProduct_hasProd
    (f := LSeries.term (fun n => (E.LFunction n : ℂ)) s)
    (by rw [LSeries.term_of_ne_zero one_ne_zero]; simp [hmult.map_one])
    (fun {m n} hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
        LSeries.term_of_ne_zero hn, hmult.map_mul_of_coprime hmn, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, Int.cast_mul, mul_div_mul_comm])
    (summable_norm_iff.mpr hsum) (LSeries.term_zero _ _)
  show HasProd _ (∑' n, LSeries.term (fun n => (E.LFunction n : ℂ)) s n)
  convert hprod using 1
  funext p
  exact (tsum_term_prime_pow E hsum p).symm

end ZInQ.Manuscript.RC.Even.KatoLS
