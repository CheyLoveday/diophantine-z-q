import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces

/-!
# hRank V1, Phase 1, package L6: `CompletionEmbedding`

Locator: package L6 of the hRank V1 Phase 1 split; the Prop is `CompletionEmbedding` in
`HRankV1/Interfaces.lean` (P-Gal, for P-Asm). Main result: `completionEmbedding_holds`.

For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`:

1. `L6.norm_le_one`: `‖ιL x‖ ≤ 1` for `x : 𝓞 K`.
2. `L6.embPlace ιL`: the height one prime `{x ∈ 𝓞 K | ‖ιL x‖ < 1}` (it contains `ℓ`).
3. `L6.valuation_lt_one_iff`: `v(y) < 1 ↔ ‖ιL y‖ < 1` for `y : K`.
4. `L6.isUniformInducing_withValMap`: `ιL` is uniform inducing for the `v`-adic uniformity.
5. `L6.target ιL = ℚ_ℓ(ιL α)` (`α` a primitive element of `K/ℚ`) is finite dimensional over `ℚ_ℓ`,
   hence complete; `L6.emb ιL` is the extension of `ιL` to the completion.
6. `L6.range_emb`: the range of `L6.emb ιL` is the closure of the range of `ιL`.

References: J. Neukirch, *Algebraic Number Theory*, Ch. II, §§4, 8; J.-P. Serre, *Local Fields*,
Ch. II, §1.
-/

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankV1

namespace L6

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Filter Topology

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **L6, step 1.** For a field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`, every
`x : 𝓞 K` has `‖ιL x‖ ≤ 1`: `ιL x` is integral over `ℤ`, hence over the valuation ring of
`PadicAlgCl ℓ`, which is integrally closed. -/
theorem norm_le_one (ιL : K →+* PadicAlgCl ℓ) (x : 𝓞 K) :
    ‖ιL (algebraMap (𝓞 K) K x)‖ ≤ 1 := by
  have h3 := (Valuation.integer.integers (Valued.v (R := PadicAlgCl ℓ))).mem_of_integral
    ((RingOfIntegers.isIntegral_coe x).map ιL.toIntAlgHom).tower_top
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def] at h3
  exact_mod_cast h3

/-- **L6, step 2a.** For a field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`:
`‖ιL ℓ‖ = ℓ⁻¹ < 1` (`PadicAlgCl.norm_extends`, `Padic.norm_p`). -/
theorem norm_natCast_lt_one (ιL : K →+* PadicAlgCl ℓ) : ‖ιL (ℓ : K)‖ < 1 := by
  have h : ((ℓ : ℕ) : PadicAlgCl ℓ) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (ℓ : ℚ_[ℓ]) :=
    (map_natCast _ _).symm
  rw [map_natCast, h, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)

/-- **L6, step 2b.** For a field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the ideal of
`x : 𝓞 K` with `‖ιL x‖ < 1` (ultrametric inequality and `L6.norm_le_one`). -/
def embIdeal (ιL : K →+* PadicAlgCl ℓ) : Ideal (𝓞 K) where
  carrier := {x | ‖ιL (algebraMap (𝓞 K) K x)‖ < 1}
  add_mem' {a b} ha hb := by
    have ha' : ‖ιL (algebraMap (𝓞 K) K a)‖ < 1 := ha
    have hb' : ‖ιL (algebraMap (𝓞 K) K b)‖ < 1 := hb
    change ‖ιL (algebraMap (𝓞 K) K (a + b))‖ < 1
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' hb')
  zero_mem' := by
    change ‖ιL (algebraMap (𝓞 K) K 0)‖ < 1
    simp
  smul_mem' c x hx := by
    have hx' : ‖ιL (algebraMap (𝓞 K) K x)‖ < 1 := hx
    change ‖ιL (algebraMap (𝓞 K) K (c * x))‖ < 1
    rw [map_mul, map_mul, norm_mul]
    calc ‖ιL (algebraMap (𝓞 K) K c)‖ * ‖ιL (algebraMap (𝓞 K) K x)‖
        ≤ 1 * ‖ιL (algebraMap (𝓞 K) K x)‖ := by
          gcongr
          exact norm_le_one ιL c
      _ < 1 := by rwa [one_mul]

/-- For a field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and `x : 𝓞 K`:
`x ∈ L6.embIdeal ιL ↔ ‖ιL x‖ < 1`. -/
theorem mem_embIdeal_iff (ιL : K →+* PadicAlgCl ℓ) (x : 𝓞 K) :
    x ∈ embIdeal ιL ↔ ‖ιL (algebraMap (𝓞 K) K x)‖ < 1 :=
  Iff.rfl

/-- **L6, step 2c.** For a field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`,
`L6.embIdeal ιL` is prime. -/
theorem embIdeal_isPrime (ιL : K →+* PadicAlgCl ℓ) : (embIdeal ιL).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨?_, fun {x y} hxy => ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_embIdeal_iff]
    simp
  · rw [mem_embIdeal_iff, map_mul, map_mul, norm_mul] at hxy
    by_contra h
    rw [not_or, mem_embIdeal_iff, mem_embIdeal_iff, not_lt, not_lt] at h
    exact absurd hxy (not_lt.mpr (one_le_mul_of_one_le_of_one_le h.1 h.2))

/-- For a field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `ℓ ∈ L6.embIdeal ιL`. -/
theorem natCast_mem_embIdeal (ιL : K →+* PadicAlgCl ℓ) : (ℓ : 𝓞 K) ∈ embIdeal ιL := by
  rw [mem_embIdeal_iff, map_natCast]
  exact norm_natCast_lt_one ιL

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`:
`L6.embIdeal ιL ≠ ⊥` (it contains `ℓ ≠ 0`). -/
theorem embIdeal_ne_bot [NumberField K] (ιL : K →+* PadicAlgCl ℓ) : embIdeal ιL ≠ ⊥ := by
  intro h
  have hmem := natCast_mem_embIdeal ιL
  rw [h, Ideal.mem_bot] at hmem
  exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) hmem

/-- **L6, step 2.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
height one prime `L6.embIdeal ιL` of `𝓞 K`. -/
def embPlace [NumberField K] (ιL : K →+* PadicAlgCl ℓ) : HeightOneSpectrum (𝓞 K) where
  asIdeal := embIdeal ιL
  isPrime := embIdeal_isPrime ιL
  ne_bot := embIdeal_ne_bot ιL

variable [NumberField K]

/-- For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and `x : 𝓞 K`:
`x ∈ (L6.embPlace ιL).asIdeal ↔ ‖ιL x‖ < 1`. -/
theorem mem_embPlace_iff (ιL : K →+* PadicAlgCl ℓ) (x : 𝓞 K) :
    x ∈ (embPlace ιL).asIdeal ↔ ‖ιL (algebraMap (𝓞 K) K x)‖ < 1 :=
  Iff.rfl

/-- For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and `d : 𝓞 K` outside
`L6.embPlace ιL`: `‖ιL d‖ = 1`. -/
theorem norm_eq_one_of_mem_primeCompl (ιL : K →+* PadicAlgCl ℓ) {d : 𝓞 K}
    (hd : d ∈ (embPlace ιL).asIdeal.primeCompl) : ‖ιL (algebraMap (𝓞 K) K d)‖ = 1 :=
  le_antisymm (norm_le_one ιL d)
    (not_lt.mp ((mem_embPlace_iff ιL d).not.mp (Ideal.mem_primeCompl_iff.mp hd)))

/-- **L6, step 3a.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ`,
`v = L6.embPlace ιL` and `y : K` with `v(y) ≤ 1`: `‖ιL y‖ ≤ 1`. Write `y = n / d` with `d ∉ v`
(`HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer`). -/
theorem norm_le_one_of_valuation_le_one (ιL : K →+* PadicAlgCl ℓ) {y : K}
    (hy : (embPlace ιL).valuation K y ≤ 1) : ‖ιL y‖ ≤ 1 := by
  obtain ⟨n, d, hnd⟩ := (embPlace ιL).exists_primeCompl_mul_eq_of_integer y hy
  have h := congrArg (fun z => ‖ιL z‖) hnd
  simp only [map_mul, norm_mul, norm_eq_one_of_mem_primeCompl ιL d.2, mul_one] at h
  rw [h]
  exact norm_le_one ιL n

/-- **L6, step 3b.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ`,
`v = L6.embPlace ιL` and `y : K` with `v(y) < 1`: `‖ιL y‖ < 1`. -/
theorem norm_lt_one_of_valuation_lt_one (ιL : K →+* PadicAlgCl ℓ) {y : K}
    (hy : (embPlace ιL).valuation K y < 1) : ‖ιL y‖ < 1 := by
  obtain ⟨n, d, hnd⟩ := (embPlace ιL).exists_primeCompl_mul_eq_of_integer y hy.le
  have hvd : (embPlace ιL).valuation K (algebraMap (𝓞 K) K d) = 1 :=
    (embPlace ιL).valuation_eq_one_iff_notMem.mpr (Ideal.mem_primeCompl_iff.mp d.2)
  have hn : n ∈ (embPlace ιL).asIdeal := by
    have h1 : (embPlace ιL).valuation K (algebraMap (𝓞 K) K n) < 1 := by
      rw [← hnd, map_mul, hvd, mul_one]
      exact hy
    exact ((embPlace ιL).valuation_lt_one_iff_mem (K := K) n).mp h1
  have h := congrArg (fun z => ‖ιL z‖) hnd
  simp only [map_mul, norm_mul, norm_eq_one_of_mem_primeCompl ιL d.2, mul_one] at h
  rw [h]
  exact (mem_embPlace_iff ιL n).mp hn

/-- **L6, step 3c.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ`,
`v = L6.embPlace ιL` and `y : K` with `‖ιL y‖ < 1`: `v(y) < 1` (else `v(y⁻¹) ≤ 1`). -/
theorem valuation_lt_one_of_norm_lt_one (ιL : K →+* PadicAlgCl ℓ) {y : K}
    (hy : ‖ιL y‖ < 1) : (embPlace ιL).valuation K y < 1 := by
  by_contra h
  rw [not_lt] at h
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_le.mpr zero_lt_one)
  have h' : (embPlace ιL).valuation K y⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ h
  have h2 := norm_le_one_of_valuation_le_one ιL h'
  rw [map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖ιL y‖ := norm_pos_iff.mpr ((map_ne_zero ιL).mpr hy0)
  exact absurd hy (not_lt.mpr ((inv_le_one₀ hpos).mp h2))

/-- **L6, step 3.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ`,
`v = L6.embPlace ιL` and `y : K`: `v(y) < 1 ↔ ‖ιL y‖ < 1`. -/
theorem valuation_lt_one_iff (ιL : K →+* PadicAlgCl ℓ) (y : K) :
    (embPlace ιL).valuation K y < 1 ↔ ‖ιL y‖ < 1 :=
  ⟨norm_lt_one_of_valuation_lt_one ιL, valuation_lt_one_of_norm_lt_one ιL⟩

/-- **L6, step 4a.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ`,
`v = L6.embPlace ιL`, `π : K` with `π ≠ 0`, `x : K` and `n : ℕ`:
`v(x) < v(π)^n ↔ ‖ιL x‖ < ‖ιL π‖^n` (step 3 for `x / π^n`). -/
theorem valuation_lt_pow_iff (ιL : K →+* PadicAlgCl ℓ) {π : K} (hπ : π ≠ 0) (x : K) (n : ℕ) :
    (embPlace ιL).valuation K x < (embPlace ιL).valuation K π ^ n ↔ ‖ιL x‖ < ‖ιL π‖ ^ n := by
  have hv : 0 < (embPlace ιL).valuation K π ^ n :=
    pow_pos (((embPlace ιL).valuation K).pos_iff.mpr hπ) n
  have hw : 0 < ‖ιL π‖ ^ n := pow_pos (norm_pos_iff.mpr ((map_ne_zero ιL).mpr hπ)) n
  have h := valuation_lt_one_iff ιL (x / π ^ n)
  rw [map_div₀, map_pow, map_div₀, map_pow, norm_div, norm_pow, div_lt_one₀ hv,
    div_lt_one₀ hw] at h
  exact h

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the map
`WithVal (v.valuation K) → PadicAlgCl ℓ` given by `ιL` (`v = L6.embPlace ιL`). -/
def withValMap (ιL : K →+* PadicAlgCl ℓ) :
    WithVal ((embPlace ιL).valuation K) →+* PadicAlgCl ℓ :=
  ιL.comp (WithVal.equiv ((embPlace ιL).valuation K)).toRingHom

/-- For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and
`w : WithVal (v.valuation K)`: `L6.withValMap ιL w = ιL w.ofVal`. -/
theorem withValMap_apply (ιL : K →+* PadicAlgCl ℓ) (w : WithVal ((embPlace ιL).valuation K)) :
    withValMap ιL w = ιL w.ofVal :=
  rfl

/-- **L6, step 4.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`:
`L6.withValMap ιL` is uniform inducing (uniformizer `π`, `v(π) = exp (-1)`, and step 4a). -/
theorem isUniformInducing_withValMap (ιL : K →+* PadicAlgCl ℓ) :
    IsUniformInducing (withValMap ιL) := by
  obtain ⟨π, hπ⟩ := (embPlace ιL).valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπ1 : ‖ιL π‖ < 1 := by
    apply norm_lt_one_of_valuation_lt_one
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hπpos : 0 < ‖ιL π‖ := norm_pos_iff.mpr ((map_ne_zero ιL).mpr hπ0)
  refine IsUniformInducing.mk' fun s => ?_
  rw [(Valued.hasBasis_uniformity _ _).mem_iff]
  constructor
  · rintro ⟨γ, -, hγ⟩
    have hγ0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero _).mpr γ.ne_zero
    obtain ⟨k, hk, -⟩ := WithZero.exists_exp_neg_natCast_lt_and_lt hγ0 hγ0
    refine ⟨{p | dist p.1 p.2 < ‖ιL π‖ ^ k}, Metric.dist_mem_uniformity (pow_pos hπpos k), ?_⟩
    intro x y hxy
    apply hγ
    change Valued.v.restrict (y - x) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have h1 : ‖ιL (y - x).ofVal‖ < ‖ιL π‖ ^ k := by
      have h0 : dist (withValMap ιL x) (withValMap ιL y) < ‖ιL π‖ ^ k := hxy
      rwa [dist_comm, dist_eq_norm, ← map_sub, withValMap_apply] at h0
    have h2 := (valuation_lt_pow_iff ιL hπ0 _ k).mpr h1
    rw [hπ, ← WithZero.exp_nsmul] at h2
    have h3 : (k • (-1 : ℤ)) = -(k : ℤ) := by simp
    rw [h3] at h2
    exact h2.trans hk
  · rintro ⟨t, ht, hts⟩
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_uniformity_dist.mp ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ1
    have hne : (Valued.v (R := WithVal ((embPlace ιL).valuation K))).restrict
        (WithVal.toVal _ (π ^ n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((WithVal.toVal_eq_zero _ _).not.mpr (pow_ne_zero n hπ0))
    refine ⟨Units.mk0 _ hne, trivial, fun p hp => ?_⟩
    obtain ⟨x, y⟩ := p
    apply hts x y
    apply hεt
    have hp' : Valued.v.restrict (y - x) <
        (Valued.v (R := WithVal ((embPlace ιL).valuation K))).restrict
          (WithVal.toVal _ (π ^ n)) := hp
    rw [Valuation.restrict_lt_iff] at hp'
    have h1 : (embPlace ιL).valuation K (y - x).ofVal < (embPlace ιL).valuation K π ^ n := by
      rw [← map_pow]
      exact hp'
    have h2 := (valuation_lt_pow_iff ιL hπ0 _ n).mp h1
    rw [dist_comm, dist_eq_norm, ← map_sub, withValMap_apply]
    exact h2.trans hn

variable (K) in
/-- For a number field `K`: a primitive element of `K/ℚ` (`Field.exists_primitive_element`). -/
def gen : K :=
  Classical.choose (Field.exists_primitive_element ℚ K)

variable (K) in
/-- For a number field `K`: `ℚ(L6.gen K) = K`. -/
theorem gen_spec : IntermediateField.adjoin ℚ {gen K} = ⊤ :=
  Classical.choose_spec (Field.exists_primitive_element ℚ K)

/-- **L6, step 5a.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
target field `ℚ_ℓ(ιL (L6.gen K))` inside `PadicAlgCl ℓ`. -/
def target (ιL : K →+* PadicAlgCl ℓ) : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
  IntermediateField.adjoin ℚ_[ℓ] {ιL (gen K)}

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.target ιL` is
finite dimensional over `ℚ_ℓ` (`ιL (L6.gen K)` is algebraic over `ℚ_ℓ`). -/
theorem finiteDimensional_target (ιL : K →+* PadicAlgCl ℓ) :
    FiniteDimensional ℚ_[ℓ] (target ιL) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.target ιL` is a
complete subset of `PadicAlgCl ℓ` (finite dimensional over the complete field `ℚ_ℓ`). -/
theorem completeSpace_target (ιL : K →+* PadicAlgCl ℓ) : CompleteSpace (target ιL) := by
  have := finiteDimensional_target ιL
  exact (Submodule.complete_of_finiteDimensional
    (Subalgebra.toSubmodule (target ιL).toSubalgebra)).completeSpace_coe

/-- **L6, step 5b.** For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and
`x : K`: `ιL x ∈ L6.target ιL` (the preimage of the target is a subfield containing `L6.gen K`). -/
theorem mem_target (ιL : K →+* PadicAlgCl ℓ) (x : K) : ιL x ∈ target ιL := by
  have hx : x ∈ IntermediateField.adjoin ℚ {gen K} := by
    rw [gen_spec]
    exact IntermediateField.mem_top
  let S : IntermediateField ℚ K := ((target ιL).toSubfield.comap ιL).toIntermediateField
    (fun q => by
      rw [Subfield.mem_comap, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
      exact SubfieldClass.ratCast_mem _ q)
  have hle : IntermediateField.adjoin ℚ {gen K} ≤ S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] (ιL (gen K))
  exact hle hx

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.withValMap ιL`
with values in `L6.target ιL`. -/
def targetMap (ιL : K →+* PadicAlgCl ℓ) : WithVal ((embPlace ιL).valuation K) →+* target ιL :=
  (withValMap ιL).codRestrict (target ιL) (fun w => mem_target ιL w.ofVal)

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.targetMap ιL` is
continuous (step 4). -/
theorem continuous_targetMap (ιL : K →+* PadicAlgCl ℓ) : Continuous (targetMap ιL) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  exact (isUniformInducing_withValMap ιL).uniformContinuous.continuous

/-- **L6, step 5c.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
extension of `L6.targetMap ιL` to the completion, followed by `L6.target ιL ⊆ PadicAlgCl ℓ`. -/
def emb₀ (ιL : K →+* PadicAlgCl ℓ) : ((embPlace ιL).valuation K).Completion →+* PadicAlgCl ℓ :=
  haveI := completeSpace_target ιL
  (target ιL).val.toRingHom.comp
    (UniformSpace.Completion.extensionHom (targetMap ιL) (continuous_targetMap ιL))

/-- **L6, step 5.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
embedding `(L6.embPlace ιL).adicCompletion K →+* PadicAlgCl ℓ`. -/
def emb (ιL : K →+* PadicAlgCl ℓ) : (embPlace ιL).adicCompletion K →+* PadicAlgCl ℓ :=
  (emb₀ ιL).comp (adicCompletion.equiv K (embPlace ιL)).toRingHom

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.emb₀ ιL` is
continuous. -/
theorem continuous_emb₀ (ιL : K →+* PadicAlgCl ℓ) : Continuous (emb₀ ιL) := by
  have := completeSpace_target ιL
  exact continuous_subtype_val.comp UniformSpace.Completion.continuous_extension

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.emb ιL` is
continuous. -/
theorem continuous_emb (ιL : K →+* PadicAlgCl ℓ) : Continuous (emb ιL) :=
  (continuous_emb₀ ιL).comp (adicCompletion.continuous_toCompletion K (embPlace ιL))

/-- For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and
`w : WithVal (v.valuation K)`: `L6.emb₀ ιL w = ιL w.ofVal`. -/
theorem emb₀_coe (ιL : K →+* PadicAlgCl ℓ) (w : WithVal ((embPlace ιL).valuation K)) :
    emb₀ ιL (w : ((embPlace ιL).valuation K).Completion) = ιL w.ofVal := by
  have := completeSpace_target ιL
  simp only [emb₀, RingHom.coe_comp, Function.comp_apply,
    UniformSpace.Completion.extensionHom_coe]
  rfl

/-- For a number field `K`, a prime `ℓ`, `ιL : K →+* PadicAlgCl ℓ` and `x : K`:
`L6.emb ιL x = ιL x`. -/
theorem emb_coe (ιL : K →+* PadicAlgCl ℓ) (x : K) :
    emb ιL (x : (embPlace ιL).adicCompletion K) = ιL x :=
  emb₀_coe ιL (WithVal.toVal _ x)

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: `L6.emb₀ ιL` composed
with the coercion is `L6.withValMap ιL`. -/
theorem emb₀_comp_coe (ιL : K →+* PadicAlgCl ℓ) :
    (emb₀ ιL) ∘ ((↑) : WithVal ((embPlace ιL).valuation K) →
      ((embPlace ιL).valuation K).Completion) = withValMap ιL :=
  funext (emb₀_coe ιL)

/-- For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the range of
`L6.withValMap ιL` is the range of `ιL`. -/
theorem range_withValMap (ιL : K →+* PadicAlgCl ℓ) :
    Set.range (withValMap ιL) = Set.range ιL :=
  (WithVal.ofVal_surjective _).range_comp ιL

/-- **L6, step 6a.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
range of `L6.emb₀ ιL` lies in the closure of the range of `ιL` (density of `K`). -/
theorem range_emb₀_subset (ιL : K →+* PadicAlgCl ℓ) :
    Set.range (emb₀ ιL) ⊆ closure (Set.range ιL) := by
  rintro _ ⟨z, rfl⟩
  have h := image_closure_subset_closure_image (continuous_emb₀ ιL)
    ⟨z, UniformSpace.Completion.denseRange_coe z, rfl⟩
  rwa [← Set.range_comp, emb₀_comp_coe, range_withValMap] at h

/-- **L6, step 6b.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
closure of the range of `ιL` lies in the range of `L6.emb₀ ιL` (a point of the closure is the
limit of a Cauchy filter of `K`, by step 4). -/
theorem closure_subset_range_emb₀ (ιL : K →+* PadicAlgCl ℓ) :
    closure (Set.range ιL) ⊆ Set.range (emb₀ ιL) := by
  intro y hy
  rw [← range_withValMap] at hy
  have : (comap (withValMap ιL) (𝓝 y)).NeBot := by
    rw [Filter.comap_neBot_iff]
    intro t ht
    obtain ⟨_, hzt, ⟨w, rfl⟩⟩ := mem_closure_iff_nhds.mp hy t ht
    exact ⟨w, hzt⟩
  have hC : Cauchy (comap (withValMap ιL) (𝓝 y)) := by
    rw [← (isUniformInducing_withValMap ιL).cauchy_map_iff]
    exact cauchy_nhds.mono map_comap_le
  obtain ⟨z, hz⟩ :=
    CompleteSpace.complete (hC.map (UniformSpace.Completion.uniformContinuous_coe _))
  refine ⟨z, tendsto_nhds_unique (((continuous_emb₀ ιL).tendsto z).comp hz) ?_⟩
  rw [emb₀_comp_coe]
  exact tendsto_comap

/-- **L6, step 6.** For a number field `K`, a prime `ℓ` and `ιL : K →+* PadicAlgCl ℓ`: the
range of `L6.emb ιL` is the closure of the range of `ιL`. -/
theorem range_emb (ιL : K →+* PadicAlgCl ℓ) : Set.range (emb ιL) = closure (Set.range ιL) := by
  have h : Set.range (emb ιL) = Set.range (emb₀ ιL) := by
    change Set.range ((emb₀ ιL) ∘ adicCompletion.toCompletion) = _
    exact (adicCompletion.toCompletion_surjective K (embPlace ιL)).range_comp _
  rw [h]
  exact (range_emb₀_subset ιL).antisymm (closure_subset_range_emb₀ ιL)

end L6

/-- **hRank V1, package L6: `CompletionEmbedding` holds.** For every number field `K`, prime `ℓ`
and ring embedding `ιL : K →+* PadicAlgCl ℓ`, the place `v = L6.embPlace ιL` and
`e = L6.emb ιL` satisfy: `e` is continuous, `e x = ιL x` for `x : K`, and
`range e = closure (range ιL)`. -/
theorem completionEmbedding_holds : CompletionEmbedding := by
  intro K _ _ ℓ _ ιL
  exact ⟨L6.embPlace ιL, L6.emb ιL, L6.continuous_emb ιL, L6.emb_coe ιL, L6.range_emb ιL⟩

/-- A concrete inhabitant of the data quantified in `CompletionEmbedding`: `K = ℚ`, `ℓ = 2`,
`ιL = algebraMap ℚ (PadicAlgCl 2)`. The embedding `L6.emb ιL` of the completion of `ℚ` at
`L6.embPlace ιL` is continuous, and its range is the closure of `ℚ` in `PadicAlgCl 2`. -/
theorem completionEmbedding_rat_two :
    Continuous (L6.emb (algebraMap ℚ (PadicAlgCl 2))) ∧
      Set.range (L6.emb (algebraMap ℚ (PadicAlgCl 2))) =
        closure (Set.range (algebraMap ℚ (PadicAlgCl 2))) :=
  ⟨L6.continuous_emb _, L6.range_emb _⟩

end ZInQ.Manuscript.PoleS12.HRankV1
