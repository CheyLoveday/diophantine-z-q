import ZInQKernel.Contrib.OneProof.HRankTwist.UnramifiedChar

/-!
# Unramified characters of `Gal(ℚ̄_p/ℚ_p)` with an arbitrary unit value

Let `G = Gal(ℚ̄_p/ℚ_p)`, and let `ℓ` be a prime (`ℓ = p` is allowed here).

Main result, `exists_unramifiedChar_of_norm_eq_one`: for every `u ∈ ℚ̄_ℓ` with `‖u‖ = 1` there is a
continuous homomorphism `χ : G → ℚ̄_ℓ^×` that is `1` at every residually trivial `σ` and equals `u`
at every residual Frobenius `σ`. It is the limit
`χ(σ) = lim_k u ^ e_k(σ)`, where `e_k(σ) ∈ ℤ/n_k` is the exponent of the Frobenius power by which
`σ` acts on `𝔽_{p^{n_k}}` (`UnramChar.expo`), for the levels `n_k = M ℓ^k` with `‖u^M - 1‖ < 1`.

* `exists_pow_norm_sub_one_lt_one`: some `u ^ M` with `M > 0` is `≡ 1` (the closed unit ball of the
  finite extension `ℚ_ℓ(u)` is compact).
* `norm_pow_prime_pow_sub_one_le`: `‖v ^ (ℓ ^ k) - 1‖ ≤ r ρ ^ k` for `‖v‖ ≤ 1` and
  `‖v - 1‖ ≤ r`, with `ρ = max ‖ℓ‖ r` (`< 1` for `v = u ^ M`, `r = ‖u ^ M - 1‖`).
* `expo_eq_val_expo`: the exponents are compatible along `m ∣ m'`.
* `exists_char_of_limit`: the limit is a continuous character (the limit exists in the complete
  field `ℚ_ℓ(u)`).

Also, for the coefficients of newforms:
* `isUnit_of_sq_pow_eq_one`: if `a²` is a root of unity, `a` is a unit;
* `norm_algebraMap_eq_one_of_forall_norm_eq_sqrt`: an algebraic integer `a` with `|ι a| = √p` at
  every complex embedding `ι` has `‖ιL a‖ = 1` for every embedding `ιL` into `ℚ̄_ℓ`, `ℓ ≠ p` (its
  minimal polynomial has constant term `c` with `c² = p^d`, and `a ∣ c` among algebraic integers).
-/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.PoleS12.HRankTwist.UnramCharLim

open UnramSign UnramChar Filter Topology Polynomial

/-! ### Powers of units of `ℚ̄_ℓ` -/

section Powers

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- `‖v ^ i - 1‖ ≤ ‖v - 1‖` for `‖v‖ ≤ 1`. -/
theorem norm_pow_sub_one_le {v : PadicAlgCl ℓ} (hv : ‖v‖ ≤ 1) (i : ℕ) :
    ‖v ^ i - 1‖ ≤ ‖v - 1‖ := by
  have hs : ‖∑ j ∈ Finset.range i, v ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hv
  rw [← geom_sum_mul, norm_mul]
  nlinarith [norm_nonneg (v - 1), norm_nonneg (∑ j ∈ Finset.range i, v ^ j)]

/-- `‖v ^ ℓ - 1‖ ≤ ‖v - 1‖ · max ‖ℓ‖ ‖v - 1‖` for `‖v‖ ≤ 1`: `v ^ ℓ - 1 = (v - 1) Σ_{j < ℓ} v ^ j`
and `Σ_{j < ℓ} v ^ j = ℓ + Σ_{j < ℓ} (v ^ j - 1)`. -/
theorem norm_pow_prime_sub_one_le {v : PadicAlgCl ℓ} (hv : ‖v‖ ≤ 1) :
    ‖v ^ ℓ - 1‖ ≤ ‖v - 1‖ * max ‖(ℓ : PadicAlgCl ℓ)‖ ‖v - 1‖ := by
  have e : ∑ j ∈ Finset.range ℓ, v ^ j =
      (ℓ : PadicAlgCl ℓ) + ∑ j ∈ Finset.range ℓ, (v ^ j - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hs : ‖∑ j ∈ Finset.range ℓ, v ^ j‖ ≤ max ‖(ℓ : PadicAlgCl ℓ)‖ ‖v - 1‖ := by
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j _ => norm_pow_sub_one_le hv j
  rw [← geom_sum_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- `‖v ^ (ℓ ^ k) - 1‖ ≤ r · ρ ^ k` with `ρ = max ‖ℓ‖ r`, for `‖v‖ ≤ 1` and `‖v - 1‖ ≤ r`. -/
theorem norm_pow_prime_pow_sub_one_le {v : PadicAlgCl ℓ} (hv : ‖v‖ ≤ 1) {r : ℝ}
    (hr : ‖v - 1‖ ≤ r) (k : ℕ) :
    ‖v ^ (ℓ ^ k) - 1‖ ≤ r * max ‖(ℓ : PadicAlgCl ℓ)‖ r ^ k := by
  induction k with
  | zero => simpa using hr
  | succ k ih =>
    have hvk : ‖v ^ (ℓ ^ k)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hv
    have h1 := norm_pow_prime_sub_one_le hvk
    rw [← pow_mul, ← pow_succ] at h1
    have h2 : ‖v ^ (ℓ ^ k) - 1‖ ≤ r := (norm_pow_sub_one_le hv _).trans hr
    have h3 : max ‖(ℓ : PadicAlgCl ℓ)‖ ‖v ^ (ℓ ^ k) - 1‖ ≤ max ‖(ℓ : PadicAlgCl ℓ)‖ r :=
      max_le_max le_rfl h2
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hr
    have hρ0 : 0 ≤ max ‖(ℓ : PadicAlgCl ℓ)‖ r := le_max_of_le_left (norm_nonneg _)
    calc ‖v ^ ℓ ^ (k + 1) - 1‖
        ≤ ‖v ^ (ℓ ^ k) - 1‖ * max ‖(ℓ : PadicAlgCl ℓ)‖ ‖v ^ (ℓ ^ k) - 1‖ := h1
      _ ≤ (r * max ‖(ℓ : PadicAlgCl ℓ)‖ r ^ k) * max ‖(ℓ : PadicAlgCl ℓ)‖ r :=
        mul_le_mul ih h3 (le_max_of_le_left (norm_nonneg _))
          (mul_nonneg hr0 (pow_nonneg hρ0 k))
      _ = r * max ‖(ℓ : PadicAlgCl ℓ)‖ r ^ (k + 1) := by ring

/-- Congruent exponents give close powers: `‖u ^ a - u ^ b‖ ≤ ‖u ^ n - 1‖` if `a ≡ b (mod n)` and
`‖u‖ = 1`. -/
theorem norm_pow_sub_pow_le_of_mod_eq {u : PadicAlgCl ℓ} (hu : ‖u‖ = 1) {n a b : ℕ}
    (h : a % n = b % n) : ‖u ^ a - u ^ b‖ ≤ ‖u ^ n - 1‖ := by
  have key : ∀ a b : ℕ, b ≤ a → a % n = b % n → ‖u ^ a - u ^ b‖ ≤ ‖u ^ n - 1‖ := by
    intro a b hba hab
    obtain ⟨t, ht⟩ : n ∣ a - b := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hab)
    have e : u ^ a - u ^ b = u ^ b * ((u ^ n) ^ t - 1) := by
      rw [mul_sub, mul_one, ← pow_mul, ← ht, ← pow_add, Nat.add_sub_cancel' hba]
    rw [e, norm_mul, norm_pow, hu, one_pow, one_mul]
    exact norm_pow_sub_one_le (by rw [norm_pow, hu, one_pow]) t
  rcases le_total b a with hba | hab
  · exact key a b hba h
  · rw [norm_sub_rev]
    exact key b a hab h.symm

/-- **Some power of a unit is `≡ 1`.** For `‖u‖ = 1` there is `M > 0` with `‖u ^ M - 1‖ < 1`: the
powers of `u` lie in the closed unit ball of the finite extension `ℚ_ℓ(u)`, which is compact. -/
theorem exists_pow_norm_sub_one_lt_one {u : PadicAlgCl ℓ} (hu : ‖u‖ = 1) :
    ∃ M : ℕ, 0 < M ∧ ‖u ^ M - 1‖ < 1 := by
  set K := IntermediateField.adjoin ℚ_[ℓ] {u} with hK
  have hint : IsIntegral ℚ_[ℓ] u := (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  have : FiniteDimensional ℚ_[ℓ] K := IntermediateField.adjoin.finiteDimensional hint
  have : ProperSpace K := FiniteDimensional.proper ℚ_[ℓ] K
  have huK : u ∈ K := IntermediateField.mem_adjoin_simple_self _ u
  set s : ℕ → K := fun n => (⟨u, huK⟩ : K) ^ n with hs
  have hsn : ∀ n, ((s n : K) : PadicAlgCl ℓ) = u ^ n := fun n => rfl
  have hmem : ∀ n, s n ∈ Metric.closedBall (0 : K) 1 := by
    intro n
    rw [mem_closedBall_zero_iff]
    change ‖((s n : K) : PadicAlgCl ℓ)‖ ≤ 1
    rw [hsn, norm_pow, hu, one_pow]
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) 1).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
  have h1 : dist (s (φ N)) a < 1 / 2 := hN N le_rfl
  have h2 : dist (s (φ (N + 1))) a < 1 / 2 := hN (N + 1) (Nat.le_succ N)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, Nat.sub_pos_of_lt hlt, ?_⟩
  have hd : dist (s (φ (N + 1))) (s (φ N)) < 1 := by
    calc dist (s (φ (N + 1))) (s (φ N))
        ≤ dist (s (φ (N + 1))) a + dist (s (φ N)) a := dist_triangle_right _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
      _ = 1 := by norm_num
  have e : dist (s (φ (N + 1))) (s (φ N)) = ‖u ^ φ (N + 1) - u ^ φ N‖ := by
    rw [dist_eq_norm]
    rfl
  have e2 : u ^ φ (N + 1) - u ^ φ N = u ^ φ N * (u ^ (φ (N + 1) - φ N) - 1) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [e, e2, norm_mul, norm_pow, hu, one_pow, one_mul] at hd
  exact hd

/-- The finite extension `ℚ_ℓ(u)` is complete. -/
theorem isComplete_adjoin (u : PadicAlgCl ℓ) :
    IsComplete ((IntermediateField.adjoin ℚ_[ℓ] {u} : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
      Set (PadicAlgCl ℓ)) := by
  have hint : IsIntegral ℚ_[ℓ] u := (Algebra.IsAlgebraic.isAlgebraic u).isIntegral
  have : FiniteDimensional ℚ_[ℓ] (IntermediateField.adjoin ℚ_[ℓ] {u}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : CompleteSpace (IntermediateField.adjoin ℚ_[ℓ] {u}) :=
    FiniteDimensional.complete ℚ_[ℓ] (IntermediateField.adjoin ℚ_[ℓ] {u})
  exact completeSpace_coe_iff_isComplete.1 this

end Powers

/-! ### Characters as limits -/

/-- **A limit of powers is a continuous character.** Let `n_k > 0` be levels and `a_k : G → ℕ`
exponents that are compatible (`a_j ≡ a_k mod n_k` for `k ≤ j`), multiplicative modulo
`n_k`, and `0` modulo `n_k` on an open neighbourhood of `1`. Let `‖u‖ = 1`, with all powers of
`u` in a complete set and `‖u ^ n_k - 1‖ ≤ ε_k → 0`. Then `χ(σ) = lim_k u ^ a_k(σ)` is a
continuous homomorphism `G → ℚ̄_ℓ^×`, equal to `1` where all `a_k ≡ 0` and to `u` where all
`a_k ≡ 1`. -/
theorem exists_char_of_limit {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {ℓ : ℕ} [Fact ℓ.Prime] {u : PadicAlgCl ℓ} (hu : ‖u‖ = 1)
    {S : Set (PadicAlgCl ℓ)} (hS : IsComplete S) (hSu : ∀ i : ℕ, u ^ i ∈ S)
    (n : ℕ → ℕ) (ε : ℕ → ℝ) (hεu : ∀ k, ‖u ^ n k - 1‖ ≤ ε k) (hε : Tendsto ε atTop (𝓝 0))
    (a : ℕ → G → ℕ)
    (hcompat : ∀ k j σ, k ≤ j → a j σ % n k = a k σ % n k)
    (hmul : ∀ k σ τ, a k (σ * τ) % n k = (a k σ + a k τ) % n k)
    (hopen : ∀ k, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ∀ σ ∈ U, a k σ % n k = 0) :
    ∃ χ : G →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ, (∀ k, a k σ % n k = 0) → χ σ = 1) ∧
      ∀ σ, (∀ k, a k σ % n k = 1 % n k) → (χ σ : PadicAlgCl ℓ) = u := by
  -- the sequences are Cauchy
  have hcauchy : ∀ σ, CauchySeq (fun k => u ^ a k σ) := by
    intro σ
    rw [Metric.cauchySeq_iff']
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε δ hδ
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((norm_pow_sub_pow_le_of_mod_eq hu (hcompat N j σ hj)).trans (hεu N))
      (lt_of_le_of_lt (le_abs_self _) h1)
  choose L hLS hL using fun σ =>
    cauchySeq_tendsto_of_isComplete hS (fun k => hSu (a k σ)) (hcauchy σ)
  -- tail estimate
  have htail : ∀ σ k, ‖L σ - u ^ a k σ‖ ≤ ε k := by
    intro σ k
    have h1 : Tendsto (fun j => ‖u ^ a j σ - u ^ a k σ‖) atTop (𝓝 ‖L σ - u ^ a k σ‖) :=
      ((hL σ).sub_const _).norm
    refine le_of_tendsto h1 (eventually_atTop.2 ⟨k, fun j hj => ?_⟩)
    exact (norm_pow_sub_pow_le_of_mod_eq hu (hcompat k j σ hj)).trans (hεu k)
  -- the limit of a sequence congruent to a constant exponent
  have hconst : ∀ σ (c : ℕ), (∀ k, a k σ % n k = c % n k) → L σ = u ^ c := by
    intro σ c hc
    refine tendsto_nhds_unique (hL σ) ?_
    refine (tendsto_const_nhds (x := u ^ c)).congr_dist ?_
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hε
    rw [dist_eq_norm]
    exact (norm_pow_sub_pow_le_of_mod_eq hu (hc k).symm).trans (hεu k)
  -- norm one
  have hLnorm : ∀ σ, ‖L σ‖ = 1 := by
    intro σ
    have h1 : Tendsto (fun j => ‖u ^ a j σ‖) atTop (𝓝 ‖L σ‖) := (hL σ).norm
    have h2 : (fun j => ‖u ^ a j σ‖) = fun _ => (1 : ℝ) := by
      funext j
      rw [norm_pow, hu, one_pow]
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hL0 : ∀ σ, L σ ≠ 0 := fun σ h => by
    have h1 := hLnorm σ
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  -- multiplicativity
  have hLmul : ∀ σ τ, L (σ * τ) = L σ * L τ := by
    intro σ τ
    have h1 : Tendsto (fun j => u ^ a j σ * u ^ a j τ) atTop (𝓝 (L σ * L τ)) :=
      (hL σ).mul (hL τ)
    have h2 : Tendsto (fun j => u ^ a j (σ * τ)) atTop (𝓝 (L σ * L τ)) := by
      refine h1.congr_dist ?_
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hε
      rw [dist_eq_norm, ← pow_add]
      exact (norm_pow_sub_pow_le_of_mod_eq hu (hmul j σ τ).symm).trans (hεu j)
    exact tendsto_nhds_unique (hL (σ * τ)) h2
  -- the character
  let χ : G →* (PadicAlgCl ℓ)ˣ :=
    MonoidHom.mk' (fun σ => Units.mk0 (L σ) (hL0 σ)) fun σ τ =>
      Units.ext (by rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, hLmul])
  have hχ : ∀ σ, (χ σ : PadicAlgCl ℓ) = L σ := fun σ => rfl
  have hL1 : L 1 = 1 := by
    rw [hconst 1 0 fun k => by
      obtain ⟨U, -, h1U, hU⟩ := hopen k
      rw [Nat.zero_mod]
      exact hU 1 h1U, pow_zero]
  refine ⟨χ, ?_, fun σ hσ => Units.ext ?_, fun σ hσ => ?_⟩
  · refine continuous_of_continuousAt_one χ ?_
    rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
    have hval : (Units.val ∘ χ) = L := funext hχ
    rw [hval, ContinuousAt, hL1, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hε (δ / 2) (by positivity)
    obtain ⟨U, hUo, h1U, hU⟩ := hopen N
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    have hεN : ε N < δ / 2 := lt_of_le_of_lt (le_abs_self _) h1
    refine Filter.eventually_of_mem (hUo.mem_nhds h1U) fun σ hσ => ?_
    have h2 : ‖u ^ a N σ - 1‖ ≤ ε N := by
      have h3 := norm_pow_sub_pow_le_of_mod_eq hu (n := n N) (a := a N σ) (b := 0)
        (by rw [Nat.zero_mod]; exact hU σ hσ)
      rw [pow_zero] at h3
      exact h3.trans (hεu N)
    rw [dist_eq_norm]
    calc ‖L σ - 1‖ = ‖(L σ - u ^ a N σ) + (u ^ a N σ - 1)‖ := by ring_nf
      _ ≤ ‖L σ - u ^ a N σ‖ + ‖u ^ a N σ - 1‖ := norm_add_le _ _
      _ ≤ ε N + ε N := add_le_add (htail σ N) h2
      _ < δ := by linarith
  · rw [Units.val_one]
    change L σ = 1
    rw [hconst σ 0 fun k => by rw [Nat.zero_mod]; exact hσ k, pow_zero]
  · rw [hχ, hconst σ 1 hσ, pow_one]

/-! ### Compatibility of the exponents -/

section Compat

variable {p : ℕ} [Fact p.Prime]

/-- The exponent does not depend on the primitive root of unity. -/
theorem expo_eq_expo {m : ℕ} (hm : 0 < m) {ζ ξ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ m - 1)) (hξ : IsPrimitiveRoot ξ (p ^ m - 1))
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : expo hm hζ σ = expo hm hξ σ := by
  have : NeZero (p ^ m - 1) := ⟨by
    have := one_lt_pow_prime (p := p) hm
    omega⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  symm
  rw [← ZMod.natCast_zmod_val (expo hm hζ σ), expo_eq_iff, ← hj, map_pow,
    apply_eq_pow_pow_expo hm hζ σ, ← pow_mul, ← pow_mul, mul_comm]

/-- **Compatibility**: for `m ∣ m'`, the exponent at level `m` is the reduction of the exponent at
level `m'` (use the primitive `(p ^ m - 1)`-th root `ζ' ^ ((p ^ m' - 1) / (p ^ m - 1))`). -/
theorem expo_eq_val_expo {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (hdvd : m ∣ m')
    {ζ ζ' : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ m - 1))
    (hζ' : IsPrimitiveRoot ζ' (p ^ m' - 1)) (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    expo hm hζ σ = ((expo hm' hζ' σ).val : ZMod m) := by
  obtain ⟨d, rfl⟩ := hdvd
  have hdv : p ^ m - 1 ∣ p ^ (m * d) - 1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one (p ^ m) d
  have hN' : p ^ (m * d) - 1 ≠ 0 := by
    have := one_lt_pow_prime (p := p) hm'
    omega
  have hN : p ^ m - 1 ≠ 0 := by
    have := one_lt_pow_prime (p := p) hm
    omega
  set c := (p ^ (m * d) - 1) / (p ^ m - 1) with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel hdv
    rw [← hc, h0, zero_mul] at this
    exact hN' this.symm
  have hcd : c ∣ p ^ (m * d) - 1 := Nat.div_dvd_of_dvd hdv
  have hξ : IsPrimitiveRoot (ζ' ^ c) (p ^ m - 1) := by
    have h1 := hζ'.pow_of_dvd hc0 hcd
    rwa [hc, Nat.div_div_self hdv hN'] at h1
  rw [expo_eq_expo hm hζ hξ σ, expo_eq_iff, map_pow, apply_eq_pow_pow_expo hm' hζ' σ, ← pow_mul,
    ← pow_mul, mul_comm]

end Compat

/-! ### The main result -/

/-- **Unramified characters with a unit value.** For primes `p`, `ℓ` and `u ∈ ℚ̄_ℓ` with
`‖u‖ = 1` there is a continuous homomorphism `χ : Gal(ℚ̄_p/ℚ_p) → ℚ̄_ℓ^×` that is `1` at every
residually trivial `σ` (`‖σ x - x‖ < 1` for `‖x‖ ≤ 1`) and equals `u` at every residual Frobenius
`σ` (`‖σ x - x ^ p‖ < 1` for `‖x‖ ≤ 1`): `χ(σ) = lim_k u ^ e_k(σ)` with `e_k` the exponent at
level `M ℓ ^ k`, where `‖u ^ M - 1‖ < 1`. -/
theorem exists_unramifiedChar_of_norm_eq_one {p : ℕ} [Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime]
    (u : PadicAlgCl ℓ) (hu : ‖u‖ = 1) :
    ∃ χ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) →* (PadicAlgCl ℓ)ˣ, Continuous χ ∧
      (∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → χ σ = 1) ∧
      ∀ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
        (∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1) → (χ σ : PadicAlgCl ℓ) = u := by
  obtain ⟨M, hM0, hM1⟩ := exists_pow_norm_sub_one_lt_one hu
  set r := ‖u ^ M - 1‖ with hr
  set ρ := max ‖(ℓ : PadicAlgCl ℓ)‖ r with hρ
  have hρ1 : ρ < 1 := max_lt (norm_natCast_p_lt_one (p := ℓ)) hM1
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (norm_nonneg _)
  set n : ℕ → ℕ := fun k => M * ℓ ^ k with hn_def
  have hn : ∀ k, 0 < n k := fun k => Nat.mul_pos hM0 (pow_pos (Fact.out : ℓ.Prime).pos k)
  have hεu : ∀ k, ‖u ^ n k - 1‖ ≤ r * ρ ^ k := by
    intro k
    have h1 := norm_pow_prime_pow_sub_one_le (v := u ^ M) (by rw [norm_pow, hu, one_pow])
      (le_refl r) k
    rwa [← pow_mul] at h1
  have hε : Tendsto (fun k => r * ρ ^ k) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul r
    rwa [mul_zero] at h1
  choose ζ hζ using fun k => exists_primitiveRoot (p := p) (hn k)
  have hdvd : ∀ k j, k ≤ j → n k ∣ n j := fun k j hkj =>
    Nat.mul_dvd_mul_left M (pow_dvd_pow ℓ hkj)
  have hcompat : ∀ k j (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), k ≤ j →
      (expo (hn j) (hζ j) σ).val % n k = (expo (hn k) (hζ k) σ).val % n k := by
    intro k j σ hkj
    rw [expo_eq_val_expo (hn k) (hn j) (hdvd k j hkj) (hζ k) (hζ j) σ, ZMod.val_natCast,
      Nat.mod_mod]
  have hmul : ∀ k (σ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      (expo (hn k) (hζ k) (σ * τ)).val % n k =
        ((expo (hn k) (hζ k) σ).val + (expo (hn k) (hζ k) τ).val) % n k := by
    intro k σ τ
    have : NeZero (n k) := ⟨(hn k).ne'⟩
    rw [expo_mul, ZMod.val_add, Nat.mod_mod]
  have hopen : ∀ k, ∃ U : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), IsOpen U ∧ 1 ∈ U ∧
      ∀ σ ∈ U, (expo (hn k) (hζ k) σ).val % n k = 0 := by
    intro k
    have hint : IsIntegral ℚ_[p] (ζ k) := (Algebra.IsAlgebraic.isAlgebraic (ζ k)).isIntegral
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ζ k}) :=
      IntermediateField.adjoin.finiteDimensional hint
    refine ⟨((IntermediateField.adjoin ℚ_[p] {ζ k}).fixingSubgroup : Set _),
      IntermediateField.fixingSubgroup_isOpen _, Subgroup.one_mem _, fun σ hσ => ?_⟩
    have hσζ : σ (ζ k) = ζ k := (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ (ζ k)
      (IntermediateField.mem_adjoin_simple_self _ _)
    rw [expo_eq_zero_of_fix (hn k) (hζ k) hσζ, ZMod.val_zero, Nat.zero_mod]
  obtain ⟨χ, hc, hI, hF⟩ := exists_char_of_limit hu (isComplete_adjoin u)
    (fun i => pow_mem (IntermediateField.mem_adjoin_simple_self _ u) i) n (fun k => r * ρ ^ k)
    hεu hε (fun k σ => (expo (hn k) (hζ k) σ).val) hcompat hmul hopen
  refine ⟨χ, hc, fun σ hσ => hI σ fun k => ?_, fun σ hσ => hF σ fun k => ?_⟩
  · rw [expo_eq_zero_of_residually_trivial (hn k) (hζ k) hσ, ZMod.val_zero, Nat.zero_mod]
  · rw [expo_eq_one_of_residual_frobenius (hn k) (hζ k) hσ, ZMod.val_one_eq_one_mod, Nat.mod_mod]

/-! ### Coefficients that are `ℓ`-adic units -/

/-- If `a ^ 2` is a root of unity, `a` is a unit. -/
theorem isUnit_of_sq_pow_eq_one {M : Type*} [Monoid M] {a : M} {n : ℕ} (hn : 0 < n)
    (h : (a ^ 2) ^ n = 1) : IsUnit a := by
  have h1 : a * a ^ (2 * n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_mul, h]
  have h2 : a ^ (2 * n - 1) * a = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul, h]
  exact ⟨⟨a, a ^ (2 * n - 1), h1, h2⟩, rfl⟩

/-- An element of `ℚ̄_ℓ` that is integral over `ℤ` has norm at most `1`. -/
theorem norm_le_one_of_isIntegral {ℓ : ℕ} [Fact ℓ.Prime] {x : PadicAlgCl ℓ}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  obtain ⟨P, hPm, hP⟩ := hx
  refine not_lt.1 fun hlt => ?_
  have hsum : x ^ P.natDegree =
      -∑ i ∈ Finset.range P.natDegree, (P.coeff i : PadicAlgCl ℓ) * x ^ i := by
    have h1 := hP
    rw [hPm.as_sum, eval₂_add, eval₂_finsetSum, eval₂_X_pow] at h1
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at h1
    simp only [eq_intCast] at h1
    linear_combination h1
  have hd0 : P.natDegree ≠ 0 := by
    intro h0
    rw [h0, Finset.range_zero, Finset.sum_empty, neg_zero, pow_zero] at hsum
    exact one_ne_zero hsum
  have hle : ‖x ^ P.natDegree‖ ≤ ‖x‖ ^ (P.natDegree - 1) := by
    rw [hsum, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    have hi' : i ≤ P.natDegree - 1 := by
      have := Finset.mem_range.1 hi
      omega
    calc ‖(P.coeff i : PadicAlgCl ℓ)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (P.natDegree - 1) :=
          mul_le_mul (norm_intCast_le_one _) (pow_le_pow_right₀ hlt.le hi')
            (by positivity) zero_le_one
      _ = ‖x‖ ^ (P.natDegree - 1) := one_mul _
  rw [norm_pow] at hle
  have h2 : ‖x‖ ^ (P.natDegree - 1) < ‖x‖ ^ P.natDegree := pow_lt_pow_right₀ hlt (by omega)
  linarith

/-- A polynomial with integer coefficients in an algebraic integer is an algebraic integer. -/
theorem isIntegral_aeval {A : Type*} [CommRing A] {x : A} (hx : IsIntegral ℤ x) (q : ℤ[X]) :
    IsIntegral ℤ (aeval x q) := by
  have h := aeval_algHom_apply (integralClosure ℤ A).val (⟨x, hx⟩ : integralClosure ℤ A) q
  change aeval x q = _ at h
  rw [h]
  exact (aeval (⟨x, hx⟩ : integralClosure ℤ A) q).2

/-- Every embedding of a subfield `K` of `ℚ̄` into `ℂ` extends to `ℚ̄`. -/
theorem exists_algHom_extend (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (σ : K →ₐ[ℚ] ℂ) : ∃ ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ, ∀ x : K, ι x = σ x := by
  let _ : Algebra K ℂ := σ.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  have _ : Algebra.IsAlgebraic K (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let ι' : AlgebraicClosure ℚ →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨ι'.restrictScalars ℚ, fun x => ι'.commutes x⟩

/-- **An algebraic integer of absolute value `√p` at every complex embedding is an `ℓ`-adic unit**
for `ℓ ≠ p`. Let `P` be its minimal polynomial over `ℤ` and `c = P(0)`. The norm from `ℚ(a)` is
`±c` and the product of the `d = [ℚ(a) : ℚ]` conjugates, so `|c| = √p ^ d` and `c² = p ^ d`;
hence `ℓ ∤ c`. Writing `P = X · Q + c` gives `a · Q(a) = -c` with `Q(a)` integral, and in `ℚ̄_ℓ`
both factors have norm at most `1`, so `‖ιL a‖ = 1`. -/
theorem norm_algebraMap_eq_one_of_forall_norm_eq_sqrt {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) (ιL : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl ℓ) {a : AlgebraicClosure ℚ}
    (ha : IsIntegral ℤ a) (habs : ∀ ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ, ‖ι a‖ = Real.sqrt p) :
    ‖ιL a‖ = 1 := by
  have haQ : IsIntegral ℚ a := ha.tower_top
  set K := IntermediateField.adjoin ℚ {a} with hK
  set pb := IntermediateField.adjoin.powerBasis haQ with hpb
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional haQ
  set P := minpoly ℤ a with hP
  set c : ℤ := P.coeff 0 with hc
  -- the norm and the constant coefficient
  have hminQ : minpoly ℚ a = P.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha
  have hnorm : Algebra.norm ℚ pb.gen = (-1) ^ pb.dim * (c : ℚ) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hpb,
      IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hminQ,
      coeff_map, eq_intCast]
  have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ pb.gen
  have hemb : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ = Real.sqrt p := by
    intro σ
    obtain ⟨ι, hι⟩ := exists_algHom_extend K σ
    rw [← hι, hpb, IntermediateField.adjoin.powerBasis_gen]
    exact habs ι
  have habsc : |(c : ℝ)| = Real.sqrt p ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
    have h1 := congrArg norm hprod
    rw [norm_prod, Finset.prod_congr rfl fun σ _ => hemb σ, Finset.prod_const,
      Finset.card_univ, hnorm, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, eq_ratCast, Rat.cast_intCast, Complex.norm_intCast]
      at h1
    exact h1
  have hc2 : c ^ 2 = (p : ℤ) ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
    have h1 : ((c ^ 2 : ℤ) : ℝ) = (((p : ℤ) ^ Fintype.card (K →ₐ[ℚ] ℂ) : ℤ) : ℝ) := by
      push_cast
      rw [← sq_abs, habsc, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
    exact_mod_cast h1
  have hℓc : ¬ (ℓ : ℤ) ∣ c := by
    intro h
    have h1 : (ℓ : ℤ) ∣ (p : ℤ) ^ Fintype.card (K →ₐ[ℚ] ℂ) := hc2 ▸ dvd_pow h two_ne_zero
    have h2 : ℓ ∣ p ^ Fintype.card (K →ₐ[ℚ] ℂ) := by exact_mod_cast h1
    have h3 := (Fact.out : ℓ.Prime).dvd_of_dvd_pow h2
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h3)
  -- the cofactor
  set b := aeval a P.divX with hb
  have hab : a * b = -(c : AlgebraicClosure ℚ) := by
    have h1 := congrArg (aeval a) (divX_mul_X_add P)
    rw [map_add, map_mul, aeval_X, aeval_C, minpoly.aeval, eq_intCast] at h1
    linear_combination h1
  have hbint : IsIntegral ℤ b := isIntegral_aeval ha _
  have h1 : ‖ιL a‖ * ‖ιL b‖ = 1 := by
    rw [← norm_mul, ← map_mul, hab, map_neg, map_intCast, norm_neg]
    exact norm_intCast_eq_one hℓc
  have h2 : ‖ιL a‖ ≤ 1 := norm_le_one_of_isIntegral (ha.map ιL)
  have h3 : ‖ιL b‖ ≤ 1 := norm_le_one_of_isIntegral (hbint.map ιL)
  nlinarith [norm_nonneg (ιL a), norm_nonneg (ιL b)]

end ZInQ.Manuscript.PoleS12.HRankTwist.UnramCharLim
