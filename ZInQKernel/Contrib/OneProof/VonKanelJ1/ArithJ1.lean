import Mathlib

/-! # von Känel's Lemma 5.2: the arithmetic step of the `J₁(N)` and `J(N)` bounds

**Source.** R. von Känel, *Modularity and integral points on moduli schemes*,
arXiv:1310.7263v2: Lemma 5.2 (p. 30), with (5.10) (p. 29) and (5.11) (p. 30). The index
formulas: W. Stein, *Modular Forms: A Computational Approach*, AMS Graduate Studies in Mathematics
79 (2007), Proposition 8.6 (p. 127: the right cosets of `Γ₁(N)` in `SL₂(ℤ)` are in bijection with
the pairs `(c, d) mod N` with `gcd(c, d, N) = 1`, so `[SL₂(ℤ) : Γ₁(N)] = N² ∏_{p ∣ N} (1 − p⁻²)`),
and, for `Γ(N)`, the kernel of `Γ₁(N) → ℤ/N`, upper-right entry mod `N`, so
`[SL₂(ℤ) : Γ(N)] = N³ ∏_{p ∣ N} (1 − p⁻²)`.

**The step.** Lemma 5.2 states `h_F(J₁(N)) ≤ 17 · 10³ N¹²` and `h_F(J(N)) ≤ 17 · 10³ N¹⁸` for every
integer `N ≥ 1`. Its proof combines the index formulas, the number of cusps, (5.10)
`g ≤ 1 + d/12 − ε∞/2` with `d = [SL₂(ℤ) : Γ]` if `−id ∈ Γ` and `d = [SL₂(ℤ) : Γ]/2` otherwise,
and (5.11) `h_F(J(Γ)) ≤ 13 · 10⁶ d⁵ g`, and leaves the arithmetic implicit. This file proves that
arithmetic. The linear index `I`, the degree `d`, the number of cusps `ε`, the genus `g` and the
height `h` are real variables, constrained by hypotheses in the printed shapes. The file imports
only Mathlib.

**Arithmetic.** For `N ≥ 3`, `−id ∉ Γ₁(N)` and `−id ∉ Γ(N)`, so `d = I/2`. Since
`∏_{p ∣ N} (1 − p⁻²) ≤ 1`, `I ≤ N^a` (`a = 2` for `Γ₁(N)`, `a = 3` for `Γ(N)`), so `d ≤ N^a / 2`.
With at least two cusps (`0` and `∞` are inequivalent), (5.10) gives `g ≤ d / 12`, and
`13 · 10⁶ d⁵ g ≤ (13 · 10⁶ / 12) (N^a / 2)⁶ = (13 · 10⁶ / 768) N^{6a} ≤ 17 · 10³ N^{6a}`
(`13 · 10⁶ / 768 = 16927.08…`). For `N ≤ 2` the curves have genus `0`, and `g ≤ 0` gives
`h ≤ 0`; there `−id` lies in the group, so `d = I ≥ 0`.

No placeholder proofs and no new axioms. -/

namespace VonKanelJ1

/-- **`0 ≤ ∏_{p ∣ N} (1 − p⁻²) ≤ 1`** for every natural number `N` (each factor lies in `[0, 1]`,
as every prime factor is at least `1`). -/
theorem prod_primeFactors_one_sub_inv_sq_mem (N : ℕ) :
    0 ≤ ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) ∧
      ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) ≤ 1 := by
  have hf : ∀ p ∈ N.primeFactors, 0 ≤ 1 - ((p : ℝ) ^ 2)⁻¹ ∧ 1 - ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      nlinarith
    have h2 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ ((p : ℝ) ^ 2)⁻¹ := by positivity
    constructor <;> linarith
  exact ⟨Finset.prod_nonneg fun p hp => (hf p hp).1,
    Finset.prod_le_one₀ (fun p hp => (hf p hp).1) fun p hp => (hf p hp).2⟩

/-- **The arithmetic step of von Känel's Lemma 5.2, for an index bounded by `N^a`**
(arXiv:1310.7263v2: Lemma 5.2, p. 30; (5.10), p. 29; (5.11), p. 30). Let `a` and `N` be natural
numbers and `I`, `d`, `ε`, `g`, `h` real numbers such that:
* `hI0 : 0 ≤ I` and `hI : I ≤ N^a`: the linear index `I = [SL₂(ℤ) : Γ]`;
* `hdbig : 3 ≤ N → d = I / 2` and `hdsmall : N ≤ 2 → d = I`: the degree `d = d_Γ` of (5.10),
  `−id` lying in `Γ₁(N)` and in `Γ(N)` exactly when `N ≤ 2`;
* `hε : 3 ≤ N → 2 ≤ ε`: the number of cusps `ε = ε∞` is at least `2` (the cusps `0` and `∞`);
* `hg : g ≤ 1 + d / 12 − ε / 2`: the genus bound (5.10);
* `hsmall : N ≤ 2 → g ≤ 0`: the curves have genus `0` for `N ≤ 2`;
* `hh : h ≤ 13 · 10⁶ d⁵ g`: (5.11), for `h = h_F(J(Γ))`.

Then `h ≤ 17 · 10³ N^{6a}`. -/
theorem vonKanelJArith (a N : ℕ) (I d ε g h : ℝ) (hI0 : 0 ≤ I) (hI : I ≤ (N : ℝ) ^ a)
    (hdbig : 3 ≤ N → d = I / 2) (hdsmall : N ≤ 2 → d = I) (hε : 3 ≤ N → 2 ≤ ε)
    (hg : g ≤ 1 + d / 12 - ε / 2) (hsmall : N ≤ 2 → g ≤ 0)
    (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 17 * 10 ^ 3 * (N : ℝ) ^ (6 * a) := by
  have hR : (0 : ℝ) ≤ 17 * 10 ^ 3 * (N : ℝ) ^ (6 * a) := by positivity
  rcases le_or_gt 3 N with hN | hN
  · have hd : d = I / 2 := hdbig hN
    have hd0 : 0 ≤ d := by rw [hd]; positivity
    have hd2 : d ≤ (N : ℝ) ^ a / 2 := by rw [hd]; linarith
    have hg12 : g ≤ d / 12 := by linarith [hε hN]
    calc h ≤ 13 * 10 ^ 6 * d ^ 5 * g := hh
      _ ≤ 13 * 10 ^ 6 * d ^ 5 * (d / 12) :=
          mul_le_mul_of_nonneg_left hg12 (mul_nonneg (by norm_num) (pow_nonneg hd0 5))
      _ = 13 * 10 ^ 6 / 12 * d ^ 6 := by ring
      _ ≤ 13 * 10 ^ 6 / 12 * ((N : ℝ) ^ a / 2) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd2 6) (by norm_num)
      _ = 13 * 10 ^ 6 / 768 * (N : ℝ) ^ (6 * a) := by rw [mul_comm 6 a, pow_mul]; ring
      _ ≤ 17 * 10 ^ 3 * (N : ℝ) ^ (6 * a) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hd0 : 0 ≤ d := by rw [hdsmall (by omega)]; exact hI0
    have h1 : 13 * 10 ^ 6 * d ^ 5 * g ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (pow_nonneg hd0 5))
        (hsmall (by omega))
    linarith

/-- **von Känel's `J₁(N)` step with the index formula** (arXiv:1310.7263v2: Lemma 5.2, p. 30;
(5.10), p. 29; (5.11), p. 30). Let `N` be a natural number and `I`, `d`, `ε`, `g`, `h` real
numbers such that:
* `hI : I = N² ∏_{p ∣ N} (1 − p⁻²)`: the index of `Γ₁(N)` in `SL₂(ℤ)` (Stein, GSM 79,
  Proposition 8.6, p. 127, counting the pairs `(c, d) mod N` with `gcd(c, d, N) = 1`);
* `hdbig : 3 ≤ N → d = I / 2`, `hdsmall : N ≤ 2 → d = I`: the degree `d_Γ` of (5.10), with
  `−id ∈ Γ₁(N)` exactly when `N ≤ 2`;
* `hε : 3 ≤ N → 2 ≤ ε`: at least two cusps;
* `hg : g ≤ 1 + d / 12 − ε / 2`: (5.10);
* `hsmall : N ≤ 2 → g ≤ 0`: `X₁(1)` and `X₁(2)` have genus `0`;
* `hh : h ≤ 13 · 10⁶ d⁵ g`: (5.11), for `h = h_F(J₁(N))`.

Then `h ≤ 17 · 10³ N¹²`, the printed `J₁(N)` bound of Lemma 5.2. No lower bound on `N` is
assumed, so this covers every `N ≥ 1`. -/
theorem vonKanelJ1Arith_of_index (N : ℕ) (I d ε g h : ℝ)
    (hI : I = (N : ℝ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹))
    (hdbig : 3 ≤ N → d = I / 2) (hdsmall : N ≤ 2 → d = I) (hε : 3 ≤ N → 2 ≤ ε)
    (hg : g ≤ 1 + d / 12 - ε / 2) (hsmall : N ≤ 2 → g ≤ 0)
    (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 17 * 10 ^ 3 * (N : ℝ) ^ 12 := by
  obtain ⟨hp0, hp1⟩ := prod_primeFactors_one_sub_inv_sq_mem N
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hI0 : 0 ≤ I := by rw [hI]; exact mul_nonneg hN2 hp0
  have hIle : I ≤ (N : ℝ) ^ 2 := by
    rw [hI]; exact mul_le_of_le_one_right hN2 hp1
  exact vonKanelJArith 2 N I d ε g h hI0 hIle hdbig hdsmall hε hg hsmall hh

/-- **von Känel's `J(N)` step with the index formula** (arXiv:1310.7263v2: Lemma 5.2, p. 30;
(5.10), p. 29; (5.11), p. 30). As `vonKanelJ1Arith_of_index`, for the principal congruence
subgroup:
* `hI : I = N³ ∏_{p ∣ N} (1 − p⁻²)`: the index of `Γ(N)` in `SL₂(ℤ)` (`Γ(N)` is the kernel of the
  upper-right entry mod `N` on `Γ₁(N)`, onto `ℤ/N`, with Stein's Proposition 8.6 for `Γ₁(N)`);
* `hdbig`, `hdsmall`: `−id ∈ Γ(N)` exactly when `N ≤ 2`;
* `hε`, `hg`, `hsmall` (`X(1)` and `X(2)` have genus `0`), `hh` for `h = h_F(J(N))`.

Then `h ≤ 17 · 10³ N¹⁸`, the printed `J(N)` bound of Lemma 5.2, for every `N`. -/
theorem vonKanelJFullArith_of_index (N : ℕ) (I d ε g h : ℝ)
    (hI : I = (N : ℝ) ^ 3 * ∏ p ∈ N.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹))
    (hdbig : 3 ≤ N → d = I / 2) (hdsmall : N ≤ 2 → d = I) (hε : 3 ≤ N → 2 ≤ ε)
    (hg : g ≤ 1 + d / 12 - ε / 2) (hsmall : N ≤ 2 → g ≤ 0)
    (hh : h ≤ 13 * 10 ^ 6 * d ^ 5 * g) :
    h ≤ 17 * 10 ^ 3 * (N : ℝ) ^ 18 := by
  obtain ⟨hp0, hp1⟩ := prod_primeFactors_one_sub_inv_sq_mem N
  have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
  have hI0 : 0 ≤ I := by rw [hI]; exact mul_nonneg hN3 hp0
  have hIle : I ≤ (N : ℝ) ^ 3 := by
    rw [hI]; exact mul_le_of_le_one_right hN3 hp1
  exact vonKanelJArith 3 N I d ε g h hI0 hIle hdbig hdsmall hε hg hsmall hh

end VonKanelJ1
