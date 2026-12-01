import ZInQKernel.Contrib.OneProof.MsKSplit.Ring

/-!
# Arithmetic of the shell recurrence, the unit sieve and the unary series

Kernel lemmas behind the integrality of the singleton division (manuscript App F, tex
9568–9632, the two integral shell calculations and (O.11), used in App G at tex 10338–10344).

* `apr_odd`, `apr_sub_odd`, `apr_sub_modFour` (PROVED): for an even `a_q`, a prime `q` and the
  shell sequence `b_{s+1} = a_q b_s - q b_{s-1}` (`Even.Apr`), every `b_s` is odd when `κ` is odd;
  every `b_{s+1} - b_s` is odd when `κ` is even; and when `a_q ≡ q + 1 (mod 4)` and `κ` is odd,
  every `b_{s+1} - b_s` is congruent to `a_q - κ - 1` modulo four (tex 9604–9612).
* `sieve_mul_sq` (PROVED): the unit sieve does not see a square factor prime to the support.
* `unaryTheta_mul_sq`, `unaryTheta_eq_zero_of_factorization` (PROVED): the coefficients of the
  unary series.
* `In2` and its closure lemmas: membership in `2^j 𝒪_coef`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit ZInQ.Manuscript.RC.KSplitSeed Finset

/-! ## The shell sequence -/

theorem apr_zero (a : ℤ) (q : ℕ) (c : ℤ) : Apr a q c 0 = 1 := rfl
theorem apr_one (a : ℤ) (q : ℕ) (c : ℤ) : Apr a q c 1 = a - c := rfl
theorem apr_add_two (a : ℤ) (q : ℕ) (c : ℤ) (x : ℕ) :
    Apr a q c (x + 2) = a * Apr a q c (x + 1) - q * Apr a q c x := rfl

/-- Every shell value is odd when `a_q` is even and `κ` is odd. -/
theorem apr_odd {a c : ℤ} {q : ℕ} (ha : Even a) (hc : Odd c) (hq : Odd (q : ℤ)) :
    ∀ x, Odd (Apr a q c x)
  | 0 => by rw [apr_zero]; exact odd_one
  | 1 => by rw [apr_one]; exact ha.sub_odd hc
  | x + 2 => by
    rw [apr_add_two]
    exact (ha.mul_right _).sub_odd (hq.mul (apr_odd ha hc hq x))

/-- Every shell difference is odd when `a_q` is even and `κ` is even. -/
theorem apr_sub_odd {a c : ℤ} {q : ℕ} (ha : Even a) (hc : Even c) (hq : Odd (q : ℤ)) :
    ∀ x, Odd (Apr a q c (x + 1) - Apr a q c x)
  | 0 => by
    rw [apr_one, apr_zero]
    exact (ha.sub hc).sub_odd odd_one
  | x + 1 => by
    have ih := apr_sub_odd ha hc hq x
    have he : Even (a * Apr a q c (x + 1) - ((q : ℤ) + 1) * Apr a q c x) :=
      (ha.mul_right _).sub ((hq.add_one).mul_right _)
    have heq : Apr a q c (x + 1 + 1) - Apr a q c (x + 1) =
        (a * Apr a q c (x + 1) - ((q : ℤ) + 1) * Apr a q c x) -
          (Apr a q c (x + 1) - Apr a q c x) := by
      rw [show x + 1 + 1 = x + 2 from rfl, apr_add_two]; ring
    rw [heq]
    exact he.sub_odd ih

/-- When `a_q ≡ q + 1 (mod 4)` and `κ` is odd, every shell difference is congruent to
`a_q - κ - 1` modulo four (tex 9606–9611). -/
theorem apr_sub_modFour {a c : ℤ} {q : ℕ} (ha : ∃ u, a - q - 1 = 4 * u) (hc : Odd c)
    (hq : Odd (q : ℤ)) :
    ∀ x, ∃ v, Apr a q c (x + 1) - Apr a q c x - (a - c - 1) = 4 * v
  | 0 => ⟨0, by rw [apr_one, apr_zero]; ring⟩
  | x + 1 => by
    obtain ⟨v, hv⟩ := apr_sub_modFour ha hc hq x
    obtain ⟨u, hu⟩ := ha
    obtain ⟨z, hz⟩ : ∃ z, (q : ℤ) - 1 = 2 * z := by
      obtain ⟨z, hz⟩ := hq; exact ⟨z, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, a - c - 1 = 2 * w := by
      obtain ⟨t, ht⟩ := hc
      exact ⟨2 * u + z - t, by omega⟩
    refine ⟨z * w + 2 * z * v + v + u * Apr a q c (x + 1), ?_⟩
    rw [show x + 1 + 1 = x + 2 from rfl, apr_add_two]
    linear_combination (Apr a q c (x + 1)) * hu + (q : ℤ) * hv + ((q : ℤ) - 1) * hw +
      (2 * w + 4 * v) * hz

/-! ## The unit sieve -/

theorem sq_mod_eight_of_odd {y : ℕ} (hy : ¬ 2 ∣ y) : y ^ 2 % 8 = 1 := by
  have h : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : y % 2 = 1 := by omega
  rw [Nat.pow_mod]
  interval_cases hr : y % 8 <;> omega

/-- The unit sieve does not see a square factor prime to the support (PROVED). -/
theorem sieve_mul_sq {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (h2 : 2 ∈ S) {x y : ℕ}
    (hy : ∀ q ∈ S, ¬ q ∣ y) : evenUnitSieve S (x * y ^ 2) ↔ evenUnitSieve S x := by
  have hdiv : ∀ q ∈ S, (q ∣ x * y ^ 2 ↔ q ∣ x) := by
    intro q hq
    constructor
    · intro h
      rcases (hS q hq).dvd_mul.mp h with h | h
      · exact h
      · exact absurd ((hS q hq).dvd_of_dvd_pow h) (hy q hq)
    · intro h; exact dvd_mul_of_dvd_left h _
  have hy2 : y ^ 2 % 8 = 1 := sq_mod_eight_of_odd (hy 2 h2)
  have hmod : x * y ^ 2 % 8 = x % 8 := by
    rw [Nat.mul_mod, hy2, mul_one, Nat.mod_mod]
  have hsq : ∀ q ∈ S, q ≠ 2 → (IsSquare ((x * y ^ 2 : ℕ) : ZMod q) ↔ IsSquare ((x : ℕ) : ZMod q)) := by
    intro q hq _
    have : Fact q.Prime := ⟨hS q hq⟩
    have hy0 : ((y : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hy q hq
    push_cast
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s / (y : ZMod q), ?_⟩
      field_simp
      linear_combination hs
    · rintro ⟨s, hs⟩
      exact ⟨s * y, by rw [hs]; ring⟩
  unfold evenUnitSieve
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨fun q hq hd => h1 q hq ((hdiv q hq).mpr hd), fun q hq => ⟨fun hq2 => ?_, fun hq2 => ?_⟩⟩
    · rw [← hmod]; exact (h3 q hq).1 hq2
    · exact (hsq q hq hq2).mp ((h3 q hq).2 hq2)
  · rintro ⟨h1, h3⟩
    refine ⟨fun q hq hd => h1 q hq ((hdiv q hq).mp hd), fun q hq => ⟨fun hq2 => ?_, fun hq2 => ?_⟩⟩
    · rw [hmod]; exact (h3 q hq).1 hq2
    · exact (hsq q hq hq2).mpr ((h3 q hq).2 hq2)

/-- A number divisible by a support prime is outside the unit sieve. -/
theorem not_sieve_of_dvd {S : Finset ℕ} {q x : ℕ} (hq : q ∈ S) (h : q ∣ x) :
    ¬ evenUnitSieve S x := fun hs => hs.1 q hq h

/-! ## The unary series -/

theorem unaryTheta_mul_sq (η : ℕ → ℂ) (M J m₀ : ℕ) (hJ : 0 < J) (hm₀ : 0 < m₀) :
    unaryTheta η M J (J * m₀ ^ 2) = if m₀.Coprime M then η m₀ * m₀ else 0 := by
  unfold unaryTheta
  rw [Finset.sum_filter]
  rw [Finset.sum_eq_single m₀]
  · by_cases h : m₀.Coprime M
    · simp [hm₀]
    · simp [h]
  · intro b _ hb
    rw [ite_eq_right_iff.mpr]
    intro hcond
    exfalso
    revert hcond
    rintro ⟨_, _, he⟩
    apply hb
    have : b ^ 2 = m₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hJ he
    exact (Nat.pow_left_injective two_ne_zero) this
  · intro h
    exfalso; apply h
    rw [Finset.mem_range]
    have : m₀ ≤ J * m₀ ^ 2 := by
      calc m₀ ≤ m₀ ^ 2 := Nat.le_self_pow two_ne_zero m₀
        _ ≤ J * m₀ ^ 2 := Nat.le_mul_of_pos_left _ hJ
    omega

theorem unaryTheta_eq_zero_of_factorization (η : ℕ → ℂ) (M J n q : ℕ)
    (h : ∀ m : ℕ, 0 < m → (J * m ^ 2).factorization q ≠ n.factorization q) :
    unaryTheta η M J n = 0 := by
  unfold unaryTheta
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  obtain ⟨_, hm0, _, he⟩ := hm
  exact absurd (congrArg (fun t => t.factorization q) he) (h m hm0)

theorem unaryTheta_eq_zero_of_dvd (η : ℕ → ℂ) (M J n q : ℕ) (hq : q.Prime) (hqM : q ∣ M)
    (hqn : q ∣ n) (hqJ : ¬ q ∣ J) : unaryTheta η M J n = 0 := by
  unfold unaryTheta
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_filter] at hm
  obtain ⟨_, _, hcop, he⟩ := hm
  exfalso
  rw [← he] at hqn
  rcases hq.dvd_mul.mp hqn with h | h
  · exact hqJ h
  · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq.dvd_of_dvd_pow h, hqM⟩ hcop

/-! ## Membership in `2^j 𝒪_coef` -/

/-- `x ∈ 2^j 𝒪_coef`. -/
def In2 (j : ℕ) (x : ℂ) : Prop := ∃ y ∈ coefRing, x = 2 ^ j * y

theorem In2.zero (j : ℕ) : In2 j 0 := ⟨0, coefRing.zero_mem, by simp⟩

theorem In2.of_mem {x : ℂ} (hx : x ∈ coefRing) : In2 0 x := ⟨x, hx, by simp⟩

theorem In2.mem {x : ℂ} {j : ℕ} (h : In2 j x) : x ∈ coefRing := by
  obtain ⟨y, hy, rfl⟩ := h
  exact coefRing.mul_mem _ _ (coefRing.pow_mem (by exact_mod_cast coefRing_natCast 2) _) hy

theorem In2.add {x y : ℂ} {j : ℕ} (hx : In2 j x) (hy : In2 j y) : In2 j (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, coefRing.add_mem _ _ ha hb, by ring⟩

theorem In2.neg {x : ℂ} {j : ℕ} (hx : In2 j x) : In2 j (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, coefRing.neg_mem _ ha, by ring⟩

theorem In2.sub {x y : ℂ} {j : ℕ} (hx : In2 j x) (hy : In2 j y) : In2 j (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem In2.mul {x y : ℂ} {i j : ℕ} (hx : In2 i x) (hy : In2 j y) : In2 (i + j) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, coefRing.mul_mem _ _ ha hb, by ring⟩

theorem In2.mul_mem {x y : ℂ} {j : ℕ} (hx : In2 j x) (hy : y ∈ coefRing) : In2 j (x * y) := by
  simpa using hx.mul (In2.of_mem hy)

theorem In2.mem_mul {x y : ℂ} {j : ℕ} (hx : x ∈ coefRing) (hy : In2 j y) : In2 j (x * y) := by
  rw [mul_comm]; exact hy.mul_mem hx

theorem In2.mono {x : ℂ} {i j : ℕ} (hx : In2 i x) (h : j ≤ i) : In2 j x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨2 ^ (i - j) * a, coefRing.mul_mem _ _
    (coefRing.pow_mem (by exact_mod_cast coefRing_natCast 2) _) ha, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

theorem In2.intCast {k : ℤ} {j : ℕ} (h : (2 : ℤ) ^ j ∣ k) : In2 j (k : ℂ) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, coefRing_intCast t, by push_cast; ring⟩

theorem In2.div_pow {x : ℂ} {j : ℕ} (h : In2 j x) : x / 2 ^ j ∈ coefRing := by
  obtain ⟨a, ha, rfl⟩ := h
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

end ZInQ.Manuscript.RC.MsKSplit
