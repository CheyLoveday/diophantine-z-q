import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core

/-!
# Split primes in a quadratic field

An odd prime `p` with `p ∤ k` and `k` a square modulo `p` has two distinct places above it in a
quadratic field `K = ℚ(s)`, `s² = k`; each has residue cardinality `p`, and `p` lies in neither
square. This is the elementary splitting criterion behind the split places of the calibration
(the active primes divide `h` and are split in `K`; the moving prime `r` is split in `K`).

Kinds: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Glue

open NumberField IsDedekindDomain Polynomial

variable {K : Type} [Field K] [NumberField K]

/-- The minimal polynomial of a square root of a non-square integer. PROVED. -/
theorem minpoly_sqrt {s : K} {k : ℤ} (hs : s ^ 2 = (k : K)) (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) :
    minpoly ℚ s = X ^ 2 - C (k : ℚ) := by
  symm
  refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_
  · refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [natDegree_X_pow_sub_C]; simp
    · intro q hq
      apply hk q
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hq
      linear_combination hq
  · simp [hs]
  · exact monic_X_pow_sub_C _ (by norm_num)

/-- The trace of a square root of a non-square integer vanishes. PROVED. -/
theorem trace_sqrt {s : K} {k : ℤ} (hs : s ^ 2 = (k : K)) (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) :
    Algebra.trace ℚ K s = 0 := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, minpoly_sqrt hs hk]
  have : (X ^ 2 - C (k : ℚ)).nextCoeff = 0 := by
    rw [nextCoeff, natDegree_X_pow_sub_C]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, coeff_sub, coeff_X_pow,
      coeff_C]
    norm_num
  rw [this]
  simp

/-- `(s + a)/p` is not integral when `p` is an odd prime, `p ∤ k` and `p ∣ a² − k`. PROVED. -/
theorem not_isIntegral_sqrt_add_div (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ}
    (hs : s ^ 2 = (k : K)) (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : ℤ} (hpk : ¬ (p : ℤ) ∣ k) (hpa : (p : ℤ) ∣ a ^ 2 - k) :
    ¬ IsIntegral ℤ ((s + a) / p) := by
  intro hint
  have htr := Algebra.isIntegral_trace (L := ℚ) (F := K) hint
  have hval : Algebra.trace ℚ K ((s + a) / p) = 2 * a / p := by
    have e : (s + a) / p = (1 / (p : ℚ)) • s + algebraMap ℚ K ((a : ℚ) / p) := by
      rw [Algebra.smul_def]
      push_cast
      field_simp
      simp
    rw [e, map_add, map_smul, trace_sqrt hs hk, Algebra.trace_algebraMap, hK]
    simp
    ring
  rw [hval] at htr
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2a : (2 * a : ℤ) = p * y := by
    have : ((2 * a : ℤ) : ℚ) = ((p * y : ℤ) : ℚ) := by
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hy
      rw [hy]
      field_simp
    exact_mod_cast this
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ 2 * a := ⟨y, h2a⟩
  rcases hpi.dvd_or_dvd hdvd with h | h
  · have : p ∣ 2 := by exact_mod_cast h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  · apply hpk
    have h2 : (p : ℤ) ∣ a ^ 2 := dvd_pow h (by norm_num)
    have : k = a ^ 2 - (a ^ 2 - k) := by ring
    rw [this]
    exact dvd_sub h2 hpa

/-- The square root as an integral element. -/
def sqrtInt {s : K} {k : ℤ} (hs : s ^ 2 = (k : K)) : 𝓞 K :=
  ⟨s, ⟨X ^ 2 - C k, monic_X_pow_sub_C _ (by norm_num), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hs]; simp⟩⟩

omit [NumberField K] in
theorem sqrtInt_coe {s : K} {k : ℤ} (hs : s ^ 2 = (k : K)) : ((sqrtInt hs : 𝓞 K) : K) = s := rfl

/-- **The ideal `(p, s − a)` is proper.** PROVED. -/
theorem span_ne_top (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ} (hs : s ^ 2 = (k : K))
    (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (hpk : ¬ (p : ℤ) ∣ k) (hpa : (p : ℤ) ∣ a ^ 2 - k) :
    Ideal.span {(p : 𝓞 K), sqrtInt hs - a} ≠ ⊤ := by
  intro htop
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {(p : 𝓞 K), sqrtInt hs - a} := by rw [htop]; trivial
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨x, y, hxy⟩ := h1
  obtain ⟨m, hm⟩ := hpa
  apply not_isIntegral_sqrt_add_div hK hs hk hp hp2 hpk ⟨m, hm⟩
  -- `s + a = p (x (s + a) - m y)`
  have key : (sqrtInt hs + a : 𝓞 K) = p * (x * (sqrtInt hs + a) - m * y) := by
    have hsq : (sqrtInt hs : 𝓞 K) ^ 2 = k := by
      apply RingOfIntegers.coe_injective
      simp [sqrtInt_coe, hs]
    have hm' : ((a : 𝓞 K)) ^ 2 - (k : 𝓞 K) = (p : 𝓞 K) * (m : 𝓞 K) := by
      have := congrArg (Int.cast (R := 𝓞 K)) hm
      push_cast at this
      exact this
    linear_combination -(sqrtInt hs + a) * hxy + y * hsq - y * hm'
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := congrArg (algebraMap (𝓞 K) K) key
  rw [map_add, map_intCast, map_mul, map_natCast] at h1
  have h2 : algebraMap (𝓞 K) K (sqrtInt hs) = s := rfl
  rw [h2] at h1
  rw [h1, mul_div_cancel_left₀ _ hp0]
  exact (x * (sqrtInt hs + a) - m * y).isIntegral_coe

/-- **A place above `p` containing `s − a`.** PROVED. -/
theorem exists_place_sqrt_sub (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ} (hs : s ^ 2 = (k : K))
    (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (hpk : ¬ (p : ℤ) ∣ k) (hpa : (p : ℤ) ∣ a ^ 2 - k) :
    ∃ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal ∧ sqrtInt hs - a ∈ v.asIdeal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (span_ne_top hK hs hk hp hp2 hpk hpa)
  have hpM : (p : 𝓞 K) ∈ M := hle (Ideal.subset_span (by simp))
  have hsM : sqrtInt hs - a ∈ M := hle (Ideal.subset_span (by simp))
  have hne : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpM
    exact hp.ne_zero (by exact_mod_cast hpM)
  exact ⟨⟨M, hM.isPrime, hne⟩, hpM, hsM⟩

/-- **The norm facts for two distinct places above a prime of a quadratic field**: each has
residue cardinality `p`, and `p` lies in neither square. PROVED. -/
theorem card_and_not_mem_sq (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w) (hv : (p : 𝓞 K) ∈ v.asIdeal)
    (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = p ∧ (p : 𝓞 K) ∉ v.asIdeal ^ 2 := by
  have hcop : v.asIdeal ⊔ w.asIdeal = ⊤ :=
    Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal
      (fun h => hvw (HeightOneSpectrum.ext h))
  have hnormp : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, hK]
    simp
  have hle : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal * w.asIdeal := by
    rw [Ideal.mul_eq_inf_of_coprime hcop, Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hv, hw⟩
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnormp, map_mul] at hdvd
  obtain ⟨i, hi, hvi⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (dvd_mul_right _ _) hdvd)
  obtain ⟨j, hj, hwj⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (dvd_mul_left _ _) hdvd)
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hvi
    exact v.isPrime.ne_top hvi
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hwj
    exact w.isPrime.ne_top hwj
  rw [hvi, hwj, ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd
  have hi1 : i = 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hvi, hi1, pow_one]
  · intro hsq
    have hcop2 : v.asIdeal ^ 2 ⊔ w.asIdeal = ⊤ := by
      rw [← Ideal.isCoprime_iff_sup_eq] at hcop ⊢
      exact hcop.pow_left
    have hle2 : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal ^ 2 * w.asIdeal := by
      rw [Ideal.mul_eq_inf_of_coprime hcop2, Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hsq, hw⟩
    have hdvd2 := Ideal.absNorm_dvd_absNorm_of_le hle2
    rw [hnormp, map_mul, map_pow, hvi, hwj, hi1, ← pow_mul, ← pow_add,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd2
    omega

/-- **The split criterion**: an odd prime `p ∤ k` with `k` a square modulo `p` has two distinct
places above it, each of residue cardinality `p`, neither containing `p` in its square.
PROVED. -/
theorem exists_split_places (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ} (hs : s ^ 2 = (k : K))
    (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (hpk : ¬ (p : ℤ) ∣ k) (hpa : (p : ℤ) ∣ a ^ 2 - k) :
    ∃ v w : HeightOneSpectrum (𝓞 K), v ≠ w ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ (p : 𝓞 K) ∈ w.asIdeal ∧
      Nat.card (𝓞 K ⧸ v.asIdeal) = p ∧ Nat.card (𝓞 K ⧸ w.asIdeal) = p ∧
      (p : 𝓞 K) ∉ v.asIdeal ^ 2 ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2 := by
  obtain ⟨v, hv, hsv⟩ := exists_place_sqrt_sub hK hs hk hp hp2 hpk hpa
  have hpa' : (p : ℤ) ∣ (-a) ^ 2 - k := by rw [neg_sq]; exact hpa
  obtain ⟨w, hw, hsw⟩ := exists_place_sqrt_sub hK hs hk hp hp2 hpk hpa'
  have hvw : v ≠ w := by
    rintro rfl
    have h2a : ((2 * a : ℤ) : 𝓞 K) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem hsw hsv
      push_cast at this ⊢
      convert this using 1
      ring
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnd : ¬ (p : ℤ) ∣ 2 * a := by
      intro h
      rcases hpi.dvd_or_dvd h with h | h
      · have : p ∣ 2 := by exact_mod_cast h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · apply hpk
        have h2 : (p : ℤ) ∣ a ^ 2 := dvd_pow h (by norm_num)
        have : k = a ^ 2 - (a ^ 2 - k) := by ring
        rw [this]
        exact dvd_sub h2 hpa
    have hcop : IsCoprime (p : ℤ) (2 * a) := hpi.irreducible.coprime_iff_not_dvd.mpr hnd
    obtain ⟨u, t, hut⟩ := hcop
    have h1 : ((u * p + t * (2 * a) : ℤ) : 𝓞 K) ∈ v.asIdeal := by
      push_cast
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by exact_mod_cast hv))
        (v.asIdeal.mul_mem_left _ (by push_cast at h2a; exact h2a))
    rw [hut, Int.cast_one] at h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨hcv, hsqv⟩ := card_and_not_mem_sq hK hp hvw hv hw
  obtain ⟨hcw, hsqw⟩ := card_and_not_mem_sq hK hp hvw.symm hw hv
  exact ⟨v, w, hvw, hv, hw, hcv, hcw, hsqv, hsqw⟩

/-- **The split criterion from the Jacobi symbol** (`(k/p) = 1`, `p` an odd prime). PROVED. -/
theorem exists_split_places_of_jacobi (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ}
    (hs : s ^ 2 = (k : K)) (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : jacobiSym k p = 1) :
    ∃ v w : HeightOneSpectrum (𝓞 K), v ≠ w ∧ (p : 𝓞 K) ∈ v.asIdeal ∧ (p : 𝓞 K) ∈ w.asIdeal ∧
      Nat.card (𝓞 K ⧸ v.asIdeal) = p ∧ Nat.card (𝓞 K ⧸ w.asIdeal) = p ∧
      (p : 𝓞 K) ∉ v.asIdeal ^ 2 ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2 := by
  have := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hj
  have hk0 : ((k : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [← legendreSym.eq_zero_iff] at h
    rw [h] at hj
    exact zero_ne_one hj
  obtain ⟨c, hc⟩ := (legendreSym.eq_one_iff p hk0).mp hj
  have hpk : ¬ (p : ℤ) ∣ k := fun h => hk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr h)
  have hpa : (p : ℤ) ∣ (c.val : ℤ) ^ 2 - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hc]
    ring
  exact exists_split_places hK hs hk hp hp2 hpk hpa

/-- A negative integer is not a rational square. PROVED. -/
theorem not_sq_of_neg {k : ℤ} (hk : k < 0) (q : ℚ) : q ^ 2 ≠ (k : ℚ) := by
  intro h
  have h1 : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
  have h2 : (k : ℚ) < 0 := by exact_mod_cast hk
  linarith

/-- **Two split places above a prime**, with their norm facts. Kind: definition (data). -/
structure SplitPlaces (K : Type) [Field K] [NumberField K] (p : ℕ) : Type where
  /-- the first place above `p` -/
  v : HeightOneSpectrum (𝓞 K)
  /-- the second place above `p` -/
  w : HeightOneSpectrum (𝓞 K)
  hne : v ≠ w
  hv : (p : 𝓞 K) ∈ v.asIdeal
  hw : (p : 𝓞 K) ∈ w.asIdeal
  hcv : Nat.card (𝓞 K ⧸ v.asIdeal) = p
  hcw : Nat.card (𝓞 K ⧸ w.asIdeal) = p
  hsqv : (p : 𝓞 K) ∉ v.asIdeal ^ 2
  hsqw : (p : 𝓞 K) ∉ w.asIdeal ^ 2

/-- The split places of an odd prime `p` with `(k/p) = 1` (`exists_split_places_of_jacobi`).
Definition. -/
def SplitPlaces.ofJacobi (hK : Module.finrank ℚ K = 2) {s : K} {k : ℤ} (hs : s ^ 2 = (k : K))
    (hk : ∀ q : ℚ, q ^ 2 ≠ (k : ℚ)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : jacobiSym k p = 1) : SplitPlaces K p :=
  let h := exists_split_places_of_jacobi hK hs hk hp hp2 hj
  { v := h.choose
    w := h.choose_spec.choose
    hne := h.choose_spec.choose_spec.1
    hv := h.choose_spec.choose_spec.2.1
    hw := h.choose_spec.choose_spec.2.2.1
    hcv := h.choose_spec.choose_spec.2.2.2.1
    hcw := h.choose_spec.choose_spec.2.2.2.2.1
    hsqv := h.choose_spec.choose_spec.2.2.2.2.2.1
    hsqw := h.choose_spec.choose_spec.2.2.2.2.2.2 }

end ZInQ.Contrib.OneProof.Ms7E5.Glue
