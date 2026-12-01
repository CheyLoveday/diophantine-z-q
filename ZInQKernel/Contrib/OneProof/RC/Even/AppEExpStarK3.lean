import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarCore

/-!
# App E, lane (d): the valuation bookkeeping of (K3) and the bound `recBd`

Tex 6877–6889, (K3): "`v₂ exp*(F_E(Z_F)_x(0)) = v₂ L_*(h) + Σ_{q∣F, q∤h} v₂ #E^h(𝔽_q) + 2e + v₂ F_E(0) +
ε_h`, … The numbers `ε_h` belong to a bounded set depending only on the fixed curve, period conventions and
local types at two. A zero central `L`-value gives zero dual exponential." Tex 7755–7766: "Absorb the fixed
smoothing and old-support factors into `ε_rec`. Then `v₂ exp* z = v₂ L_*(h) + Σ_{q unused} v₂ #E^h(𝔽_q) +
ε_rec`, `|ε_rec| ≤ C_E`."

The value of the dual exponential at the retained class is the explicit product (tex (E.1) at `t = 0`,
(K12)–(K14), and (K9) at `t = 0` for the unused primes):
`exp* z = 2^{-k} · F_E(0) · ∏_{q unused} (N_q / q) · s_F · b_ε · ℓ_h · L_*(h) / h`,
with `N_q = #E^h(𝔽_q)`, `s_F` the smoothing factor (K6), `b_ε` the fixed Betti coefficient (K13), `ℓ_h` the
omitted local factors at `2N` (K14). This file proves (PROVED, native):

* `valuation_value_eq` — the valuation identity (K3) with
  `ε_rec = v₂ F_E(0) + v₂ s_F + v₂ b_ε + v₂ ℓ_h − k` (`epsRec`);
* `value_eq_zero_iff` — the value vanishes exactly when `L_*(h) = 0`;
* `abs_epsRec_le` — `recBd`: `|ε_rec| ≤ C_E` from bounds on the fixed factors.

The identification of `exp* z` with this product (from Kato's Theorems 9.7 and 6.6) is the separate step
`KatoK3Value` of the consumer.
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-- The valuation of a finite product of nonzero elements of `ℚ₂` is the sum of the valuations. -/
theorem valuation_prod {ι : Type u} (s : Finset ι) (f : ι → ℚ_[2]) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).valuation = ∑ i ∈ s, (f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Padic.valuation_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Padic.valuation_mul hfa (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- `v₂ (N / q) = v₂ N` for an odd natural number `q` and `N ≠ 0`. -/
theorem valuation_natCast_div_odd {N q : ℕ} (hN : N ≠ 0) (hq : Odd q) :
    (((N : ℚ) / q : ℚ) : ℚ_[2]).valuation = (padicValNat 2 N : ℤ) := by
  have hq0 : (q : ℚ) ≠ 0 := by
    have : q ≠ 0 := fun h => by simp [h] at hq
    exact_mod_cast this
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  rw [Padic.valuation_ratCast, padicValRat.div hN0 hq0, padicValRat.of_nat, padicValRat.of_nat]
  have : padicValNat 2 q = 0 := padicValNat.eq_zero_of_not_dvd (fun h2 => by
    obtain ⟨k, rfl⟩ := h2
    exact (Nat.not_even_iff_odd.mpr hq) (even_two_mul k))
  rw [this]
  simp

/-- The rational class factor `2^{-k}` has valuation `−k`. -/
theorem valuation_inv_two_pow (k : ℕ) : (((2 : ℚ_[2]) ^ k)⁻¹).valuation = -(k : ℤ) := by
  have h2v : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2)
    rwa [Nat.cast_ofNat] at this
  rw [Padic.valuation_inv, Padic.valuation_pow, h2v, mul_one]

/-- The bounded error of (K3): `ε_rec = v₂ F_E(0) + v₂ s_F + v₂ b_ε + v₂ ℓ_h − k`. -/
def epsRec (k : ℕ) (FE0 : ℚ_[2]) (sF bε lh : ℚ) : ℤ :=
  FE0.valuation + padicValRat 2 sF + padicValRat 2 bε + padicValRat 2 lh - k

/-- The explicit value of the dual exponential at the retained class (tex (E.1), (K12)–(K14), (K9)). -/
def k3Value (k : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (sF bε lh Lst : ℚ) (h : ℤ) :
    ℚ_[2] :=
  ((2 : ℚ_[2]) ^ k)⁻¹ * FE0 * (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) *
    (((sF * bε * lh * (Lst / h) : ℚ)) : ℚ_[2])

/-- **(K3), valuation form** (PROVED): if the factors `F_E(0), s_F, b_ε, ℓ_h` and the point counts are
nonzero, the unused primes are odd and `h` is odd, then at `L_*(h) ≠ 0`
`v₂ (exp* z) = v₂ L_*(h) + Σ_{q unused} v₂ N_q + ε_rec`. -/
theorem valuation_value_eq (k : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (sF bε lh Lst : ℚ)
    (h : ℤ) (hFE0 : FE0 ≠ 0) (hN : ∀ q ∈ unused, N q ≠ 0) (hq : ∀ q ∈ unused, Odd q) (hsF : sF ≠ 0)
    (hbε : bε ≠ 0) (hlh : lh ≠ 0) (hh : Odd h) (hL : Lst ≠ 0) :
    (k3Value k FE0 unused N sF bε lh Lst h).valuation =
      padicValRat 2 Lst + ∑ q ∈ unused, (padicValNat 2 (N q) : ℤ) + epsRec k FE0 sF bε lh := by
  have hh0 : (h : ℚ) ≠ 0 := by
    have : h ≠ 0 := fun h0 => by simp [h0] at hh
    exact_mod_cast this
  have hq0 : ∀ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2]) ≠ 0 := by
    intro q hq'
    have hqq : (q : ℚ) ≠ 0 := by
      have : q ≠ 0 := fun h0 => by have := hq q hq'; simp [h0] at this
      exact_mod_cast this
    have h1 : ((N q : ℚ) / q : ℚ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (hN q hq')) hqq
    exact (Rat.cast_ne_zero (α := ℚ_[2])).mpr h1
  have hprod := valuation_prod unused _ hq0
  have h2k : ((2 : ℚ_[2]) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hrat : (sF * bε * lh * (Lst / h) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hsF hbε) hlh) (div_ne_zero hL hh0)
  have hpr : (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq0
  unfold k3Value
  rw [Padic.valuation_mul (mul_ne_zero (mul_ne_zero h2k hFE0) hpr) (by exact_mod_cast hrat),
    Padic.valuation_mul (mul_ne_zero h2k hFE0) hpr, Padic.valuation_mul h2k hFE0, valuation_inv_two_pow,
    hprod, Padic.valuation_ratCast, padicValRat.mul (mul_ne_zero (mul_ne_zero hsF hbε) hlh)
      (div_ne_zero hL hh0), padicValRat.mul (mul_ne_zero hsF hbε) hlh, padicValRat.mul hsF hbε,
    padicValRat.div hL hh0, padicValRat.of_int]
  have hvh : padicValInt 2 h = 0 := padicValInt.eq_zero_of_not_dvd (fun h2 => by
    obtain ⟨j, rfl⟩ := h2
    exact (Int.not_even_iff_odd.mpr hh) ⟨j, by push_cast; ring⟩)
  have hsum : ∑ q ∈ unused, ((((N q : ℚ) / q : ℚ) : ℚ_[2])).valuation =
      ∑ q ∈ unused, (padicValNat 2 (N q) : ℤ) :=
    Finset.sum_congr rfl fun q hq' => valuation_natCast_div_odd (hN q hq') (hq q hq')
  rw [hsum, hvh, epsRec]
  push_cast
  ring

/-- **A zero central value gives zero dual exponential, and conversely** (PROVED): with the fixed factors
nonzero, `exp* z = 0 ↔ L_*(h) = 0`. -/
theorem value_eq_zero_iff (k : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (N : ℕ → ℕ) (sF bε lh Lst : ℚ)
    (h : ℤ) (hFE0 : FE0 ≠ 0) (hN : ∀ q ∈ unused, N q ≠ 0) (hq : ∀ q ∈ unused, q ≠ 0) (hsF : sF ≠ 0)
    (hbε : bε ≠ 0) (hlh : lh ≠ 0) (hh : h ≠ 0) :
    k3Value k FE0 unused N sF bε lh Lst h = 0 ↔ Lst = 0 := by
  have hh0 : (h : ℚ) ≠ 0 := by exact_mod_cast hh
  have hq0 : ∀ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2]) ≠ 0 := by
    intro q hq'
    have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq q hq'
    have h1 : ((N q : ℚ) / q : ℚ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (hN q hq')) hqq
    exact (Rat.cast_ne_zero (α := ℚ_[2])).mpr h1
  have h2k : ((2 : ℚ_[2]) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have hpr : (∏ q ∈ unused, (((N q : ℚ) / q : ℚ) : ℚ_[2])) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq0
  unfold k3Value
  constructor
  · intro h0
    have h1 : (((sF * bε * lh * (Lst / h) : ℚ)) : ℚ_[2]) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero h2k hFE0) hpr)
    have h2 : (sF * bε * lh * (Lst / h) : ℚ) = 0 := by exact_mod_cast h1
    have h3 : Lst / h = 0 := (mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero hsF hbε) hlh)
    exact (div_eq_zero_iff.mp h3).resolve_right hh0
  · intro hL
    rw [hL, zero_div, mul_zero, Rat.cast_zero, mul_zero]

/-- **`recBd`** (PROVED): `|ε_rec| ≤ B_F + 2e + B_b + B_ℓ + k` from `|v₂ F_E(0)| ≤ B_F`, `v₂ s_F = 2e` (K6),
`|v₂ b_ε| ≤ B_b` and `|v₂ ℓ_h| ≤ B_ℓ` (the fixed finite lists of tex 7196–7203). -/
theorem abs_epsRec_le (k : ℕ) (FE0 : ℚ_[2]) (sF bε lh : ℚ) (e BF Bb Bl : ℤ)
    (hF : |FE0.valuation| ≤ BF) (hs : padicValRat 2 sF = 2 * e) (he : 0 ≤ e)
    (hb : |padicValRat 2 bε| ≤ Bb) (hl : |padicValRat 2 lh| ≤ Bl) :
    |epsRec k FE0 sF bε lh| ≤ BF + 2 * e + Bb + Bl + k := by
  unfold epsRec
  rw [hs]
  have h1 := abs_le.mp hF
  have h2 := abs_le.mp hb
  have h3 := abs_le.mp hl
  rw [abs_le]
  constructor <;> omega

end ZInQ.Manuscript.RC.Even.ExpStar
