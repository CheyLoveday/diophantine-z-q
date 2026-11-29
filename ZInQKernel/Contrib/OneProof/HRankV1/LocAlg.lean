import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package L1: the P-Loc algebra

Proofs of two P-Loc statements of `Interfaces.lean` (section "P-Loc: local comparisons"):

* `finiteUnipotentTrivial_holds : FiniteUnipotentTrivial`. In characteristic `0`, an element of
  finite order of `GL₂(F)` that is conjugate to `(1 c; 0 1)` is trivial.
* `cyclotomicLocal_holds : CyclotomicLocal`. For primes `p ≠ ℓ`, the `ℓ`-adic cyclotomic
  character `epsLocal p ℓ` of `G_{ℚ_p}` is `1` on LadicCond's inertia `inertiaSet` and `p` at
  every local arithmetic Frobenius (`IsLocalArithFrob`).

Method for `CyclotomicLocal`, following the sketch in its docstring. An `ℓ^k`-th root of unity
`ζ` of `ℚ̄_p = PadicAlgCl p` has `‖ζ‖ = 1`, and two such roots at distance `< 1` are equal: for
`η ≠ 1` with `η^m = 1` and `‖η − 1‖ < 1`, the geometric sum `∑_{i<m} ηⁱ` vanishes, while it is
`≡ m` modulo the maximal ideal, so `‖m‖ < 1`, i.e. `p ∣ m`; this fails for `m = ℓ^k`
(`X^{ℓ^k} − 1` is separable mod `p`). Hence `σζ = ζ` on inertia and `σζ = ζ^p` at a Frobenius,
for every such `ζ`. Mathlib's `cyclotomicCharacter.spec` (`PadicAlgCl p` is algebraically
closed of characteristic `0`, so it has enough roots of unity) then pins
`cyclotomicCharacter (PadicAlgCl p) ℓ σ` to `1`, resp. `p`, modulo every `ℓ^k`, hence in `ℤ_ℓ`.

Only `Interfaces.lean` (through it, Mathlib) is imported. No definition is added or changed;
the helper lemmas live in the namespace `LocAlg`.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

open PkgI4 LadicCond ZInQ.Manuscript.PoleS12.HRankTwist.Local

namespace LocAlg

/-! ## `FiniteUnipotentTrivial` -/

/-- `(1 c; 0 1)ⁿ = (1 n·c; 0 1)`, the hint for `FiniteUnipotentTrivial` (`Interfaces.lean`,
P-Loc). Hypotheses: `F` a field, `c : F`, `n : ℕ`; no condition on the characteristic. -/
theorem unipotent_pow {F : Type*} [Field F] (c : F) (n : ℕ) :
    (!![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) F) ^ n = !![1, (n : F) * c; 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    simp only [mul_one, mul_zero, add_zero, zero_mul, one_mul, zero_add, Nat.cast_succ]
    ring_nf

end LocAlg

/-- **P-Loc (algebra): `FiniteUnipotentTrivial` holds.** Statement: `Interfaces.lean`, section
"P-Loc: local comparisons", `FiniteUnipotentTrivial`.

For every field `F` with `[Field F] [CharZero F]` and all `u h : GL₂(F)`: the hypothesis
`IsOfFinOrder u` (`uⁿ = 1` for some `n > 0`) and the hypothesis that `h u h⁻¹` is the matrix
`(1 c; 0 1)` for some `c : F` give `u = 1`.

Proof: `(h u h⁻¹)ⁿ = h uⁿ h⁻¹ = 1` and `(1 c; 0 1)ⁿ = (1 n·c; 0 1)` (`LocAlg.unipotent_pow`),
so `n·c = 0`; as `n ≠ 0` in characteristic `0`, `c = 0`, so `h u h⁻¹ = 1` and `u = 1`. -/
theorem finiteUnipotentTrivial_holds : FiniteUnipotentTrivial := by
  intro F _ _ u h hu ⟨c, hc⟩
  obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have hvn : (h * u * h⁻¹) ^ n = 1 := by rw [conj_pow, hun, mul_one, mul_inv_cancel]
  have hmat : (((h * u * h⁻¹) ^ n : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![1, (n : F) * c; 0, 1] := by
    rw [Units.val_pow_eq_pow_val, hc, LocAlg.unipotent_pow]
  rw [hvn, Units.val_one, Matrix.one_fin_two] at hmat
  have h01 : (n : F) * c = 0 := by
    have h01' := congrFun (congrFun hmat 0) 1
    simpa using h01'.symm
  have hc0 : c = 0 := (mul_eq_zero.1 h01).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  have hv : h * u * h⁻¹ = 1 := by
    apply Units.ext
    rw [hc, hc0, Units.val_one, Matrix.one_fin_two]
  calc u = h⁻¹ * (h * u * h⁻¹) * h := by group
    _ = 1 := by rw [hv, mul_one, inv_mul_cancel]

namespace LocAlg

/-- Concrete inhabitant of the hypotheses of `FiniteUnipotentTrivial`: over `F = ℚ`, `u = h = 1`
has finite order and `h u h⁻¹ = (1 0; 0 1)`, the case `c = 0`. -/
theorem finiteUnipotentTrivial_hyps_inhabited :
    IsOfFinOrder (1 : GL (Fin 2) ℚ) ∧
      ∃ c : ℚ, ((1 * 1 * 1⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, c; 0, 1] :=
  ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩, 0, by simp [Matrix.one_fin_two]⟩

/-- Non-vacuity of the conclusion of `FiniteUnipotentTrivial`: the unipotent `(1 1; 0 1)` of
`GL₂(ℚ)` (determinant `1`) does not have finite order. Hypotheses: none. -/
theorem unipotent_one_not_isOfFinOrder :
    ¬ IsOfFinOrder (Matrix.GeneralLinearGroup.mkOfDetNeZero
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) (by simp)) := by
  intro hfin
  have h1 := finiteUnipotentTrivial_holds ℚ _ 1 hfin
    ⟨1, by simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]⟩
  have h2 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h1
  simp [Matrix.GeneralLinearGroup.val_mkOfDetNeZero] at h2

/-! ## `CyclotomicLocal`: roots of unity of order prime to `p` in `ℚ̄_p` -/

variable {p : ℕ} [Fact p.Prime]

/-- A root of unity of `ℚ̄_p` has norm `1` (step of `CyclotomicLocal`'s proof sketch,
`Interfaces.lean`). Hypotheses: `hm : m ≠ 0`, `hx : x ^ m = 1`. -/
theorem norm_eq_one_of_pow_eq_one {x : PadicAlgCl p} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    ‖x‖ = 1 := by
  have h : ‖x‖ ^ m = 1 := by rw [← norm_pow, hx, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) hm).1 h

/-- If `‖η‖ = 1` and `‖η − 1‖ < 1` then `‖ηⁱ − 1‖ < 1` for every `i` (ultrametric inequality;
step of `CyclotomicLocal`'s proof sketch). Hypotheses: `h1 : ‖η‖ = 1`, `hη : ‖η − 1‖ < 1`. -/
theorem norm_pow_sub_one_lt_one {η : PadicAlgCl p} (h1 : ‖η‖ = 1) (hη : ‖η - 1‖ < 1) (i : ℕ) :
    ‖η ^ i - 1‖ < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hη)
    rw [norm_mul, h1, one_mul]
    exact ih

/-- A finite sum of elements of `ℚ̄_p` of norm `< 1` has norm `< 1` (ultrametric inequality).
Hypothesis: `h : ∀ i < m, ‖f i‖ < 1`. -/
theorem norm_sum_range_lt_one {f : ℕ → PadicAlgCl p} (m : ℕ) (h : ∀ i < m, ‖f i‖ < 1) :
    ‖∑ i ∈ Finset.range m, f i‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h m (Nat.lt_succ_self m)))

/-- A natural number prime to `p` has norm `1` in `ℚ̄_p` (`PadicAlgCl.norm_extends`).
Hypothesis: `hm : ¬ p ∣ m`. -/
theorem norm_natCast_eq_one {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)

/-- An `m`-th root of unity `η` of `ℚ̄_p` with `p ∤ m` and `‖η − 1‖ < 1` is `1`: otherwise
`∑_{i<m} ηⁱ = 0` and `∑_{i<m} (ηⁱ − 1) = −m` would have norm `< 1`. This is the separability of
`X^m − 1` modulo `p` used in `CyclotomicLocal`'s proof sketch (`Interfaces.lean`).
Hypotheses: `hm : ¬ p ∣ m`, `hη : η ^ m = 1`, `hlt : ‖η − 1‖ < 1`. -/
theorem eq_one_of_pow_eq_one_of_norm_sub_one_lt {η : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m)
    (hη : η ^ m = 1) (hlt : ‖η - 1‖ < 1) : η = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have h1 : ‖η‖ = 1 := norm_eq_one_of_pow_eq_one hm0 hη
  by_contra hne
  have hsum : ∑ i ∈ Finset.range m, η ^ i = 0 := by
    have h := geom_sum_mul η m
    rw [hη, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hne)
  have hsplit : ∑ i ∈ Finset.range m, (η ^ i - 1) = -(m : PadicAlgCl p) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, zero_sub]
  have hlt' : ‖∑ i ∈ Finset.range m, (η ^ i - 1)‖ < 1 :=
    norm_sum_range_lt_one m fun i _ => norm_pow_sub_one_lt_one h1 hlt i
  rw [hsplit, norm_neg, norm_natCast_eq_one hm] at hlt'
  exact lt_irrefl 1 hlt'

/-- Two `m`-th roots of unity of `ℚ̄_p`, `p ∤ m`, at distance `< 1` are equal: the `m`-th roots
of unity are distinct modulo the maximal ideal (`CyclotomicLocal`'s proof sketch).
Hypotheses: `hm : ¬ p ∣ m`, `hx : x ^ m = 1`, `hy : y ^ m = 1`, `hlt : ‖x − y‖ < 1`. -/
theorem eq_of_pow_eq_one_of_norm_sub_lt {x y : PadicAlgCl p} {m : ℕ} (hm : ¬ p ∣ m)
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hlt : ‖x - y‖ < 1) : x = y := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have hy1 : ‖y‖ = 1 := norm_eq_one_of_pow_eq_one hm0 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hy1
    exact zero_ne_one hy1
  have hq : x / y = 1 := by
    refine eq_one_of_pow_eq_one_of_norm_sub_one_lt hm ?_ ?_
    · rw [div_pow, hx, hy, div_one]
    · have e : x / y - 1 = (x - y) / y := by rw [sub_div, div_self hy0]
      rw [e, norm_div, hy1, div_one]
      exact hlt
  exact (div_eq_one_iff_eq hy0).1 hq

/-- The cyclotomic character of `ℚ̄_p` at `ℓ` is pinned by its action on `ℓ`-power roots of
unity: if `σ t = t ^ c` for every `ℓ^k`-th root of unity `t` and every `k`, then
`cyclotomicCharacter (PadicAlgCl p) ℓ σ = c` in `ℤ_ℓ` (Mathlib's `cyclotomicCharacter.spec`
modulo every `ℓ^k`; Darmon–Diamond–Taylor, p. 50, `σ(ζ) = ζ^{ε_ℓ(σ)}`). Hypotheses: `ℓ` prime
(`[Fact ℓ.Prime]`), `σ : G_{ℚ_p}`, `c : ℕ`, and
`h : ∀ k t, t ^ ℓ ^ k = 1 → σ t = t ^ c`. -/
theorem cyclotomicCharacter_eq_natCast {ℓ : ℕ} [Fact ℓ.Prime] (σ : GQp p) (c : ℕ)
    (h : ∀ (k : ℕ) (t : PadicAlgCl p), t ^ ℓ ^ k = 1 → σ t = t ^ c) :
    (cyclotomicCharacter (PadicAlgCl p) ℓ σ.toRingEquiv : ℤ_[ℓ]) = c := by
  rw [← PadicInt.ext_of_toZModPow]
  intro k
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (ℓ ^ k)
  have h1 := cyclotomicCharacter.spec (L := PadicAlgCl p) ℓ (n := k) σ.toRingEquiv ζ
    hζ.pow_eq_one
  have h2 := h k ζ hζ.pow_eq_one
  set x := PadicInt.toZModPow k (cyclotomicCharacter (PadicAlgCl p) ℓ σ.toRingEquiv : ℤ_[ℓ])
  have hpos : 0 < ℓ ^ k := pow_pos (Fact.out : ℓ.Prime).pos k
  have h3 : ζ ^ x.val = ζ ^ (c % ℓ ^ k) := by
    rw [← pow_eq_pow_mod c hζ.pow_eq_one, ← h2]
    exact h1.symm
  have h4 : x.val = c % ℓ ^ k := hζ.pow_inj (ZMod.val_lt x) (Nat.mod_lt _ hpos) h3
  rw [map_natCast, ← ZMod.natCast_zmod_val x, h4, ZMod.natCast_mod]

end LocAlg

/-- **P-Loc (`p`-adic): `CyclotomicLocal` holds.** Statement: `Interfaces.lean`, section "P-Loc:
local comparisons", `CyclotomicLocal`. Conventions: Darmon–Diamond–Taylor, p. 50 (`ε_ℓ` with
`σ(ζ) = ζ^{ε_ℓ(σ)}` for `ℓ`-power roots of unity `ζ`; `Frob_p` arithmetic), encoded by
`epsLocal` and `IsLocalArithFrob` (`HRankTwist.LocalPrints`); inertia as in Serre, *Corps
locaux* I §7 / IV §1, encoded by `LadicCond.inertiaSet`.

For primes `p` and `ℓ` (`[Fact p.Prime] [Fact ℓ.Prime]`) with the hypothesis `p ≠ ℓ`:
(i) every `σ ∈ inertiaSet` (`‖σx − x‖ < 1` whenever `‖x‖ ≤ 1`) has `epsLocal p ℓ σ = 1`;
(ii) every `σ : G_{ℚ_p}` with the hypothesis `IsLocalArithFrob p σ` (`‖σx − x^p‖ < 1` whenever
`‖x‖ ≤ 1`) has `epsLocal p ℓ σ = p`.

Proof: an `ℓ^k`-th root of unity `t` has `‖t‖ = 1`, and `σt`, `t^p` are again `ℓ^k`-th roots of
unity, so `‖σt − t‖ < 1` forces `σt = t` and `‖σt − t^p‖ < 1` forces `σt = t^p`
(`LocAlg.eq_of_pow_eq_one_of_norm_sub_lt`, using `p ∤ ℓ^k`); conclude with
`LocAlg.cyclotomicCharacter_eq_natCast`. -/
theorem cyclotomicLocal_holds : CyclotomicLocal := by
  intro p ℓ _ _ hpl
  have hdvd : ∀ k : ℕ, ¬ p ∣ ℓ ^ k := fun k hk =>
    hpl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 (Nat.Prime.dvd_of_dvd_pow Fact.out hk))
  have hσpow : ∀ (σ : GQp p) (k : ℕ) (t : PadicAlgCl p), t ^ ℓ ^ k = 1 → σ t ^ ℓ ^ k = 1 := by
    intro σ k t ht
    rw [← map_pow, ht, map_one]
  have hnorm : ∀ (k : ℕ) (t : PadicAlgCl p), t ^ ℓ ^ k = 1 → ‖t‖ ≤ 1 := fun k t ht =>
    (LocAlg.norm_eq_one_of_pow_eq_one (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero) ht).le
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have h : (cyclotomicCharacter (PadicAlgCl p) ℓ σ.toRingEquiv : ℤ_[ℓ]) = (1 : ℕ) := by
      refine LocAlg.cyclotomicCharacter_eq_natCast σ 1 fun k t ht => ?_
      rw [pow_one]
      exact LocAlg.eq_of_pow_eq_one_of_norm_sub_lt (hdvd k) (hσpow σ k t ht) ht
        (hσ t (hnorm k t ht))
    rw [epsLocal, h, Nat.cast_one, PadicInt.coe_one]
  · have h : (cyclotomicCharacter (PadicAlgCl p) ℓ σ.toRingEquiv : ℤ_[ℓ]) = p := by
      refine LocAlg.cyclotomicCharacter_eq_natCast σ p fun k t ht => ?_
      have htp : (t ^ p) ^ ℓ ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, ht, one_pow]
      exact LocAlg.eq_of_pow_eq_one_of_norm_sub_lt (hdvd k) (hσpow σ k t ht) htp
        (hσ t (hnorm k t ht))
    rw [epsLocal, h, PadicInt.coe_natCast]

namespace LocAlg

/-- Concrete inhabitant of the hypothesis of `CyclotomicLocal` (i): the identity of `G_{ℚ_p}`
lies in LadicCond's `inertiaSet`. Hypothesis: `p` prime (`[Fact p.Prime]`). -/
theorem one_mem_inertiaSet (p : ℕ) [Fact p.Prime] : (1 : GQp p) ∈ (inertiaSet : Set (GQp p)) := by
  intro x _
  simp

/-- `CyclotomicLocal` (i) at the inhabitant `σ = 1`: `epsLocal p ℓ 1 = 1`. Hypotheses: `p`, `ℓ`
prime (`[Fact p.Prime] [Fact ℓ.Prime]`), `hpl : p ≠ ℓ`. -/
theorem epsLocal_one_of_ne (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (hpl : p ≠ ℓ) :
    epsLocal p ℓ 1 = 1 :=
  (cyclotomicLocal_holds p ℓ hpl).1 1 (one_mem_inertiaSet p)

end LocAlg

end ZInQ.Manuscript.PoleS12.HRankV1
