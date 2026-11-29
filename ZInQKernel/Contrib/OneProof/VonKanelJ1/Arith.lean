import Mathlib

/-! # von Känel's Lemma 4.1: the arithmetic step of the `J₀(N)` bound

**Source.** R. von Känel, *The effective Shafarevich conjecture for abelian varieties of
`GL₂`-type*, Forum of Mathematics, Sigma 9 (2021), e39, DOI 10.1017/fms.2021.29: Lemma 4.1
(stated p. 8, proved p. 9) and its inputs (4.1) and (4.2) (p. 8). F. Diamond and J. Shurman,
*A First Course in Modular Forms* (von Känel's reference [16]), §3.9, pp. 106–108: the index
and genus formulas for `Γ₀(N)`.

**The step.** Lemma 4.1 states `h_F(J₀(N)) ≤ 7 · 10⁷ (N log N)⁶` for every integer `N ≥ 1`.
For `N ≥ 3` its proof (p. 9) combines (4.2), `h_F(J(Γ)) ≤ 13 · 10⁶ d_Γ⁵ g_Γ`, with a cited
formula and with `∏_{p ∣ N} (1 + 1/p) ≤ 1 + log N`, and leaves the arithmetic implicit. This
file proves that arithmetic. The index `d`, the number of cusps `ε` (that is, `ε∞`), the genus
`g` and the height `h` are real variables, constrained by hypotheses in the shapes of (4.1),
(4.2) and the Diamond–Shurman formulas. The file imports only Mathlib; it does not use the
tree's modular curves or Jacobians.

**Contents.**
* `prod_primeFactors_one_add_inv_le`: `∏_{p ∣ N} (1 + 1/p) ≤ 1 + log N` for `N ≥ 1`, through
  `∏_{p ∣ N} (1 + 1/p) ≤ ∑_{k ∣ N} 1/k ≤ H_N` and Mathlib's `harmonic_le_one_add_log`.
* `vonKanelJ0Arith`: the printed `J₀(N)` bound for every `N`, from (4.1), (4.2), `ε∞ ≥ 2` for
  `N ≥ 3`, `g ≤ 0` for `N ≤ 2`, and `d ≤ N (1 + log N)`.
* `vonKanelJ0Arith_of_index`: the same for `N ≥ 1` with the index formula
  `d = N ∏_{p ∣ N} (1 + 1/p)` in place of `d ≤ N (1 + log N)`.

**Arithmetic.** For `N ≥ 3`, `log N ≥ 1` (as `e < 3`), so `d ≤ N (1 + log N) ≤ 2 N log N`, and
(4.1) with `ε ≥ 2` gives `g ≤ d / 12`. Hence
`13 · 10⁶ d⁵ g ≤ (13 · 10⁶ / 12) (2 N log N)⁶ = (832 / 12) · 10⁶ (N log N)⁶ ≤ 7 · 10⁷ (N log N)⁶`.
(It suffices that `(1 + 1 / log N)⁶ ≤ 840 / 13 ≈ 64.6`; here `(1 + 1 / log N)⁶ ≤ 2⁶ = 64`.)
For `N ≤ 2` the genus is `0`, and `g ≤ 0` gives `h ≤ 0`.

No placeholder proofs and no new axioms. -/

namespace VonKanelJ1

/-- **`∏_{p ∣ N} (1 + 1/p) ≤ ∑_{k ∣ N} 1/k` for `N ≠ 0`**, the first step of
`prod_primeFactors_one_add_inv_le` (the product inequality of the proof of von Känel's
Lemma 4.1, p. 9). The product expands to `∑_t (∏_{p ∈ t} p)⁻¹` over the sets `t` of primes
dividing `N`; distinct `t` give distinct divisors `∏_{p ∈ t} p` of `N`, and the other divisors
of `N` add nonnegative terms. -/
private theorem prod_primeFactors_one_add_inv_le_sum_divisors_inv {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) ≤ ∑ k ∈ N.divisors, (k : ℝ)⁻¹ := by
  classical
  have hexp : ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) =
      ∑ t ∈ N.primeFactors.powerset, ((∏ p ∈ t, p : ℕ) : ℝ)⁻¹ := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) ↑N.primeFactors.powerset := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h₁ : ∀ p ∈ t₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₁ hp)
    have h₂ : ∀ p ∈ t₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht₂ hp)
    rw [← Nat.primeFactors_prod h₁, ← Nat.primeFactors_prod h₂]
    exact congrArg Nat.primeFactors heq
  calc ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹)
      = ∑ t ∈ N.primeFactors.powerset, ((∏ p ∈ t, p : ℕ) : ℝ)⁻¹ := hexp
    _ = ∑ k ∈ N.primeFactors.powerset.image (fun t => ∏ p ∈ t, p), (k : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hinj).symm
    _ ≤ ∑ k ∈ N.divisors, (k : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
        exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset t N.primeFactors
          (fun p => p) (Finset.mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd N), hN⟩

/-- **`∑_{k ∣ N} 1/k ≤ H_N` for every natural number `N`**, the second step of
`prod_primeFactors_one_add_inv_le` (the product inequality of the proof of von Känel's
Lemma 4.1, p. 9): the divisors of `N` lie in `{1, …, N}`, and `H_N = ∑_{k=1}^{N} 1/k` is
Mathlib's `harmonic N`. -/
private theorem sum_divisors_inv_le_harmonic (N : ℕ) :
    ∑ k ∈ N.divisors, (k : ℝ)⁻¹ ≤ harmonic N := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk, Nat.divisor_le hk⟩)
    fun k _ _ => by positivity

/-- **`∏_{p ∣ N} (1 + 1/p) ≤ 1 + log N` for every natural number `N ≥ 1`** (`hN : 1 ≤ N`), where
`N.primeFactors` is the set of primes dividing `N` and `log` is `Real.log`. It is the product
inequality used in the proof of von Känel's Lemma 4.1 (Forum Math. Sigma 9 (2021) e39, p. 9) to
bound the index of `Γ₀(N)`, in the step that also uses (4.1) and (4.2) (p. 8). Proof:
`∏_{p ∣ N} (1 + 1/p) ≤ ∑_{k ∣ N} 1/k ≤ H_N ≤ 1 + log N`, the last step being Mathlib's
`harmonic_le_one_add_log`. -/
theorem prod_primeFactors_one_add_inv_le (N : ℕ) (hN : 1 ≤ N) :
    ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) ≤ 1 + Real.log N :=
  (prod_primeFactors_one_add_inv_le_sum_divisors_inv (Nat.one_le_iff_ne_zero.mp hN)).trans
    ((sum_divisors_inv_le_harmonic N).trans (harmonic_le_one_add_log N))

/-- **`1 ≤ log N` for every natural number `N ≥ 3`**, since `e < 3`; used for the case `N ≥ 3`
of the proof of von Känel's Lemma 4.1 (p. 9). -/
private theorem one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have he : Real.exp 1 ≤ N := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) he

/-- **The case `g ≤ 0`** of `vonKanelJ0Arith` (von Känel, proof of Lemma 4.1, p. 9, with (4.2),
p. 8). For every natural number `N` and real numbers `d`, `g`, `h` with `hd0 : 0 ≤ d`,
`hg : g ≤ 0` and `hh : h ≤ 13 · 10⁶ d⁵ g`, the right side of `hh` is at most `0`, so
`h ≤ 0 ≤ 7 · 10⁷ (N log N)⁶`. It covers `N ≤ 2`, where `g(X₀(N)) = 0`. -/
private theorem vonKanelJ0Arith_of_genus_nonpos (N : ℕ) (d g h : ℝ) (hd0 : 0 ≤ d)
    (hg : g ≤ 0) (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 := by
  have h1 : 13 * 10 ^ 6 * d ^ 5 * g ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (pow_nonneg hd0 5)) hg
  have h2 : (0 : ℝ) ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 := by positivity
  linarith

/-- **The case `N ≥ 3`** of `vonKanelJ0Arith` (von Känel, proof of Lemma 4.1, p. 9; (4.1) and
(4.2), p. 8). For a natural number `N ≥ 3` and real numbers `d`, `ε`, `g`, `h` with
`hd0 : 0 ≤ d`, `hd : d ≤ N (1 + log N)`, `hε : 2 ≤ ε`, `hg : g ≤ 1 + d / 12 − ε / 2` and
`hh : h ≤ 13 · 10⁶ d⁵ g`, we have `h ≤ 7 · 10⁷ (N log N)⁶`. Since `log N ≥ 1`,
`d ≤ 2 N log N`; `hg` and `hε` give `g ≤ d / 12`; so
`13 · 10⁶ d⁵ g ≤ (13 · 10⁶ · 64 / 12) (N log N)⁶ ≤ 7 · 10⁷ (N log N)⁶`. -/
private theorem vonKanelJ0Arith_of_three_le (N : ℕ) (hN : 3 ≤ N) (d ε g h : ℝ) (hd0 : 0 ≤ d)
    (hd : d ≤ N * (1 + Real.log N)) (hε : 2 ≤ ε) (hg : g ≤ 1 + d / 12 - ε / 2)
    (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 := by
  have hL : 1 ≤ Real.log N := one_le_log_of_three_le hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg12 : g ≤ d / 12 := by linarith
  have hd2 : d ≤ 2 * ((N : ℝ) * Real.log N) := by
    nlinarith [mul_nonneg hN0 (sub_nonneg.mpr hL)]
  calc h ≤ 13 * 10 ^ 6 * d ^ 5 * g := hh
    _ ≤ 13 * 10 ^ 6 * d ^ 5 * (d / 12) :=
        mul_le_mul_of_nonneg_left hg12 (mul_nonneg (by norm_num) (pow_nonneg hd0 5))
    _ = 13 * 10 ^ 6 / 12 * d ^ 6 := by ring
    _ ≤ 13 * 10 ^ 6 / 12 * (2 * ((N : ℝ) * Real.log N)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd2 6) (by norm_num)
    _ = 13 * 10 ^ 6 * 64 / 12 * ((N : ℝ) * Real.log N) ^ 6 := by ring
    _ ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **The arithmetic step of von Känel's Lemma 4.1 for `J₀(N)`** (Forum Math. Sigma 9 (2021) e39:
proof of Lemma 4.1, p. 9; inputs (4.1) and (4.2), p. 8). Let `N` be a natural number and `d`,
`ε`, `g`, `h` real numbers such that:
* `hd0 : 0 ≤ d` and `hd : d ≤ N (1 + log N)`. Here `d` is the index `d_Γ` of (4.1) for
  `Γ = Γ₀(N)`, which is `[SL₂(ℤ) : Γ₀(N)]` because `−id ∈ Γ₀(N)` (von Känel (4.1), p. 8). The
  index formula `d = N ∏_{p ∣ N} (1 + 1/p)` (Diamond–Shurman §3.9) and
  `prod_primeFactors_one_add_inv_le` give `hd`; see `vonKanelJ0Arith_of_index`.
* `hε : 3 ≤ N → 2 ≤ ε`. Here `ε` is the number of cusps `ε∞(Γ₀(N))`, which is at least `2`
  (the cusps `0` and `∞`). The hypothesis is conditional because at `N = 1` and `N = 2` the
  curve has fewer than two cusps or genus `0`.
* `hg : g ≤ 1 + d / 12 − ε / 2`: the genus bound (4.1), p. 8, for the genus `g` of `X₀(N)`.
* `hsmall : N ≤ 2 → g ≤ 0`. The print gets `J₀(N) = 0` for small `N` from the genus formulas
  of Diamond–Shurman (p. 108); `g(X₀(N)) = 0` holds for `N ≤ 10`, so `N ≤ 2` is a subset.
* `hh : h ≤ 13 · 10⁶ d⁵ g`: (4.2), p. 8, as printed, for the height `h = h_F(J₀(N))`.

Then `h ≤ 7 · 10⁷ (N log N)⁶`, the printed `J₀(N)` bound of Lemma 4.1, with `log = Real.log`.
No lower bound on `N` is assumed, so this covers every `N ≥ 1`. -/
theorem vonKanelJ0Arith (N : ℕ) (d ε g h : ℝ) (hd0 : 0 ≤ d)
    (hd : d ≤ N * (1 + Real.log N)) (hε : 3 ≤ N → 2 ≤ ε) (hg : g ≤ 1 + d / 12 - ε / 2)
    (hsmall : N ≤ 2 → g ≤ 0) (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 := by
  rcases le_or_gt 3 N with hN | hN
  · exact vonKanelJ0Arith_of_three_le N hN d ε g h hd0 hd (hε hN) hg hh
  · exact vonKanelJ0Arith_of_genus_nonpos N d g h hd0 (hsmall (by omega)) hh

/-- **von Känel's `J₀(N)` step with the index formula** (Forum Math. Sigma 9 (2021) e39: proof of
Lemma 4.1, p. 9; inputs (4.1) and (4.2), p. 8). Let `N ≥ 1` be a natural number (`hN`) and `d`,
`ε`, `g`, `h` real numbers such that:
* `hd : d = N ∏_{p ∣ N} (1 + 1/p)`: the index formula for `[SL₂(ℤ) : Γ₀(N)]`
  (Diamond–Shurman §3.9), which is the index `d_Γ` of (4.1) because `−id ∈ Γ₀(N)` (von Känel
  (4.1), p. 8);
* `hε : 3 ≤ N → 2 ≤ ε`: the number of cusps `ε = ε∞(Γ₀(N))` is at least `2` (the cusps `0` and
  `∞`); conditional because at `N = 1` and `N = 2` the curve has fewer than two cusps or
  genus `0`;
* `hg : g ≤ 1 + d / 12 − ε / 2`: the genus bound (4.1), p. 8;
* `hsmall : N ≤ 2 → g ≤ 0`: the print gets `J₀(N) = 0` for small `N` from the genus formulas of
  Diamond–Shurman (p. 108); `g(X₀(N)) = 0` holds for `N ≤ 10`, so `N ≤ 2` is a subset;
* `hh : h ≤ 13 · 10⁶ d⁵ g`: (4.2), p. 8, as printed.

Then `h ≤ 7 · 10⁷ (N log N)⁶`, with `log = Real.log`. This is `vonKanelJ0Arith`, with `0 ≤ d`
and `d ≤ N (1 + log N)` obtained from `hd` and `prod_primeFactors_one_add_inv_le`. -/
theorem vonKanelJ0Arith_of_index (N : ℕ) (hN : 1 ≤ N) (d ε g h : ℝ)
    (hd : d = N * ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹)) (hε : 3 ≤ N → 2 ≤ ε)
    (hg : g ≤ 1 + d / 12 - ε / 2) (hsmall : N ≤ 2 → g ≤ 0)
    (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 7 * 10 ^ 7 * ((N : ℝ) * Real.log N) ^ 6 := by
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact mul_nonneg (Nat.cast_nonneg N) (Finset.prod_nonneg fun p _ => by positivity)
  have hd' : d ≤ N * (1 + Real.log N) := by
    rw [hd]
    exact mul_le_mul_of_nonneg_left (prod_primeFactors_one_add_inv_le N hN) (Nat.cast_nonneg N)
  exact vonKanelJ0Arith N d ε g h hd0 hd' hε hg hsmall hh

end VonKanelJ1
