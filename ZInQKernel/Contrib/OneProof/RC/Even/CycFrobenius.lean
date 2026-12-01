import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import ZInQKernel.Contrib.OneProof.RC.Even.CycFrobeniusOrder

/-!
# Theorem 5.3, Lane RC11-even: the cyclotomic Frobenius `cycFrob q n ∈ Γ_n`

`Γ_n = Gal(ℚ_n/ℚ)` is the `n`-th layer of the cyclotomic `ℤ₂`-extension, cyclic of order `2^n`.
It is identified with `(1 + 4ℤ)/(1 + 2^{n+2}ℤ) ⊆ (ℤ/2^{n+2})^×` and written as
`Multiplicative (ZMod (2^n))`, with `a ↦ 5^a`. For an odd integer `q`, `cycFrob q n` is the unique
`a` with `5^a ≡ ε q (mod 2^{n+2})`, where `ε = ±1` is chosen so that `ε q ≡ 1 (mod 4)`. For a
prime `q` this is the image of the arithmetic Frobenius of `q`, which acts on `2^{n+2}`-th roots of
unity by `ζ ↦ ζ^q`.

Proved here, from elementary arithmetic only:

* `exists_five_pow_dvd`: every `x ≡ 1 (mod 4)` is `≡ 5^a (mod 2^{n+2})` for some `a`;
* `two_pow_dvd_of_five_pow`: `5^c ≡ 1 (mod 2^{n+2})` implies `2^n ∣ c`, so `5` has order `2^n`;
* `cycFrob`, `cycFrob_spec`: the definition and its defining congruence;
* `cycFrob_transition`: the reduction `ZMod (2^{n+1}) → ZMod (2^n)` maps `cycFrob q (n+1)` to
  `cycFrob q n`;
* `exists_cycFrob_order`: for `q² ≠ 1`, some level has `cycFrob q n ≠ 1` and `(cycFrob q n)² ≠ 1`.
-/

namespace ZInQ.Manuscript.RC.Even

/-- `(1 + y)^d - 1 - d y` is divisible by `y²`. -/
theorem one_add_pow_sub (y : ℤ) (d : ℕ) : y ^ 2 ∣ (1 + y) ^ d - 1 - d * y := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(1 + y) * c + d, ?_⟩
    have : (1 + y) ^ (d + 1) - 1 - ((d + 1 : ℕ) : ℤ) * y =
        (1 + y) * ((1 + y) ^ d - 1 - d * y) + d * y ^ 2 := by
      push_cast
      ring
    rw [this, hc]
    ring

/-- `5^{2^m} = 1 + 2^{m+2} u` with `u` odd. -/
theorem five_pow_two_pow_eq (m : ℕ) : ∃ u : ℤ, Odd u ∧ (5 : ℤ) ^ 2 ^ m = 1 + 2 ^ (m + 2) * u := by
  induction m with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ m ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 ^ (m + 1) * u ^ 2, ?_, ?_⟩
    · exact hu.add_even ⟨2 ^ m * u ^ 2, by ring⟩
    · have e : (5 : ℤ) ^ 2 ^ (m + 1) = ((5 : ℤ) ^ 2 ^ m) ^ 2 := by
        rw [← pow_mul, ← pow_succ]
      rw [e, h]
      ring

/-- For odd `d`, `5^{2^m d} ≢ 1 (mod 2^{m+3})`. -/
theorem not_dvd_five_pow_sub_one (m d : ℕ) (hd : Odd d) :
    ¬ (2 : ℤ) ^ (m + 3) ∣ 5 ^ (2 ^ m * d) - 1 := by
  obtain ⟨u, hu, h⟩ := five_pow_two_pow_eq m
  rw [pow_mul, h]
  intro hdiv
  obtain ⟨c, hc⟩ := one_add_pow_sub (2 ^ (m + 2) * u) d
  have hsq : (2 : ℤ) ^ (m + 3) ∣ (2 ^ (m + 2) * u) ^ 2 :=
    ⟨2 ^ (m + 1) * u ^ 2, by ring⟩
  have h1 : (2 : ℤ) ^ (m + 3) ∣ (d : ℤ) * (2 ^ (m + 2) * u) := by
    have := dvd_sub hdiv (dvd_mul_of_dvd_left hsq c)
    have e : (1 + 2 ^ (m + 2) * u) ^ d - 1 - (2 ^ (m + 2) * u) ^ 2 * c = (d : ℤ) * (2 ^ (m + 2) * u) := by
      linear_combination hc
    rwa [e] at this
  have h2 : (2 : ℤ) ∣ (d : ℤ) * u := by
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have h4 : (2 : ℤ) ^ (m + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    apply mul_left_cancel₀ h4
    calc (2 : ℤ) ^ (m + 2) * ((d : ℤ) * u) = (d : ℤ) * (2 ^ (m + 2) * u) := by ring
      _ = 2 ^ (m + 3) * k := hk
      _ = 2 ^ (m + 2) * (2 * k) := by ring
  have hdu : Odd ((d : ℤ) * u) := (Int.odd_coe_nat d |>.mpr hd).mul hu
  exact (Int.not_even_iff_odd.mpr hdu) (even_iff_two_dvd.mpr h2)

/-- **`5` has order `2^n` modulo `2^{n+2}`** (PROVED): `5^c ≡ 1 (mod 2^{n+2})` implies `2^n ∣ c`. -/
theorem two_pow_dvd_of_five_pow {n c : ℕ} (h : (2 : ℤ) ^ (n + 2) ∣ 5 ^ c - 1) : 2 ^ n ∣ c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact dvd_zero _
  obtain ⟨m, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  by_contra hn
  have hm : m < n := by
    by_contra hmn
    exact hn (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (not_lt.mp hmn)) d)
  exact not_dvd_five_pow_sub_one m d hd
    (dvd_trans (pow_dvd_pow 2 (by omega)) h)

/-- **Every `x ≡ 1 (mod 4)` is a power of `5` modulo `2^{n+2}`** (PROVED). -/
theorem exists_five_pow_dvd (n : ℕ) (x : ℤ) (hx : x % 4 = 1) :
    ∃ a : ℕ, (2 : ℤ) ^ (n + 2) ∣ 5 ^ a - x := by
  induction n with
  | zero => exact ⟨0, by norm_num; omega⟩
  | succ n ih =>
    obtain ⟨a, k, hk⟩ := ih
    obtain ⟨u, hu, h5⟩ := five_pow_two_pow_eq n
    rcases Int.even_or_odd k with ⟨j, hj⟩ | hko
    · exact ⟨a, ⟨j, by rw [hk, hj]; ring⟩⟩
    · refine ⟨a + 2 ^ n, ?_⟩
      obtain ⟨j, hj⟩ := hko
      -- `5^{a+2^n} - x = (x + 2^{n+2} k)(1 + 2^{n+2} u) - x`
      have hxodd : Odd x := by
        refine ⟨x / 2, ?_⟩
        omega
      obtain ⟨xo, hxo⟩ := hxodd
      obtain ⟨uo, huo⟩ := hu
      refine ⟨(j + 1 + xo * (2 * uo + 1) + uo) + 2 ^ (n + 1) * k * (2 * uo + 1), ?_⟩
      have e5 : (5 : ℤ) ^ (a + 2 ^ n) = 5 ^ a * 5 ^ 2 ^ n := pow_add _ _ _
      have ha : (5 : ℤ) ^ a = x + 2 ^ (n + 2) * k := by linarith
      rw [e5, ha, h5, hj, huo, hxo]
      ring

/-- The sign `ε = ±1` with `ε q ≡ 1 (mod 4)` for odd `q`. -/
def cycSign (q : ℤ) : ℤ := if q % 4 = 1 then 1 else -1

theorem cycSign_mul_emod (q : ℤ) (hq : Odd q) : (cycSign q * q) % 4 = 1 := by
  unfold cycSign
  obtain ⟨k, rfl⟩ := hq
  split_ifs with h
  · simpa using h
  · omega

/-- The least exponent `a` with `5^a ≡ ε q (mod 2^{n+2})`. -/
noncomputable def cycFrobExp (q : ℤ) (hq : Odd q) (n : ℕ) : ℕ :=
  Nat.find (exists_five_pow_dvd n (cycSign q * q) (cycSign_mul_emod q hq))

theorem cycFrobExp_spec (q : ℤ) (hq : Odd q) (n : ℕ) :
    (2 : ℤ) ^ (n + 2) ∣ 5 ^ cycFrobExp q hq n - cycSign q * q :=
  Nat.find_spec (exists_five_pow_dvd n (cycSign q * q) (cycSign_mul_emod q hq))

theorem cycFrobExp_lt (q : ℤ) (hq : Odd q) (n : ℕ) : cycFrobExp q hq n < 2 ^ n := by
  by_contra h'
  have h : 2 ^ n ≤ cycFrobExp q hq n := not_lt.mp h'
  have hspec := cycFrobExp_spec q hq n
  have hmin := Nat.find_min (exists_five_pow_dvd n (cycSign q * q) (cycSign_mul_emod q hq))
    (m := cycFrobExp q hq n - 2 ^ n) (by
      have := pow_pos (by norm_num : 0 < 2) n
      unfold cycFrobExp at h ⊢
      omega)
  apply hmin
  have e : (5 : ℤ) ^ cycFrobExp q hq n = 5 ^ (cycFrobExp q hq n - 2 ^ n) * 5 ^ 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h]
  obtain ⟨c, hc⟩ := two_pow_dvd_five_pow_two_pow_sub_one n
  obtain ⟨k, hk⟩ := hspec
  refine ⟨k - 5 ^ (cycFrobExp q hq n - 2 ^ n) * c, ?_⟩
  have h5 : (5 : ℤ) ^ 2 ^ n = 1 + 2 ^ (n + 2) * c := by linarith
  rw [e, h5] at hk
  linear_combination hk

/-- **The cyclotomic Frobenius of `q` in `Γ_n`.** -/
noncomputable def cycFrob (q : ℤ) (hq : Odd q) (n : ℕ) : Multiplicative (ZMod (2 ^ n)) :=
  Multiplicative.ofAdd (cycFrobExp q hq n : ZMod (2 ^ n))

theorem cycFrob_val (q : ℤ) (hq : Odd q) (n : ℕ) :
    (Multiplicative.toAdd (cycFrob q hq n)).val = cycFrobExp q hq n := by
  simp only [cycFrob, toAdd_ofAdd]
  exact ZMod.val_cast_of_lt (cycFrobExp_lt q hq n)

/-- **The defining congruence** (PROVED): `5^{cycFrob q n} = ε q` in `ℤ/2^{n+2}`. -/
theorem cycFrob_spec (q : ℤ) (hq : Odd q) (n : ℕ) :
    (5 : ZMod (2 ^ (n + 2))) ^ (Multiplicative.toAdd (cycFrob q hq n)).val =
      ((cycSign q * q : ℤ) : ZMod (2 ^ (n + 2))) := by
  rw [cycFrob_val]
  have h := cycFrobExp_spec q hq n
  have h' : (((5 : ℤ) ^ cycFrobExp q hq n - cycSign q * q : ℤ) : ZMod (2 ^ (n + 2))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h' ⊢
  exact sub_eq_zero.mp h'

theorem cycSign_sq (q : ℤ) : cycSign q ^ 2 = 1 := by
  unfold cycSign
  split_ifs <;> norm_num

/-- **Large order** (PROVED): for odd `q` with `q² ≠ 1` some level has `σ ≠ 1` and `σ² ≠ 1`. -/
theorem exists_cycFrob_order (q : ℤ) (hq : Odd q) (hq1 : q ^ 2 ≠ 1) :
    ∃ n, cycFrob q hq n ≠ 1 ∧ cycFrob q hq n ^ 2 ≠ 1 := by
  have hq1' : (cycSign q * q) ^ 2 ≠ 1 := by
    rwa [mul_pow, cycSign_sq, one_mul]
  obtain ⟨n, hn⟩ := exists_level_cycFrob (cycSign q * q) hq1'
  exact ⟨n, cycFrob_mul_ne_one (cycFrob q hq n) (cycSign q * q)
    (Or.inl (cycFrob_spec q hq n)) hn⟩

/-- **Compatibility along the tower** (PROVED): reduction `ZMod (2^{n+1}) → ZMod (2^n)` maps
`cycFrob q (n+1)` to `cycFrob q n`. -/
theorem cycFrob_transition (q : ℤ) (hq : Odd q) (n : ℕ) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2 ^ n))
        (Multiplicative.toAdd (cycFrob q hq (n + 1))) =
      Multiplicative.toAdd (cycFrob q hq n) := by
  simp only [cycFrob, toAdd_ofAdd]
  rw [map_natCast, ZMod.natCast_eq_natCast_iff']
  set a := cycFrobExp q hq (n + 1)
  set b := cycFrobExp q hq n
  have ha' : (2 : ℤ) ^ (n + 2) ∣ 5 ^ a - cycSign q * q :=
    dvd_trans (pow_dvd_pow 2 (by omega)) (cycFrobExp_spec q hq (n + 1))
  have hab : (2 : ℤ) ^ (n + 2) ∣ 5 ^ a - 5 ^ b := by
    have := dvd_sub ha' (cycFrobExp_spec q hq n)
    rwa [sub_sub_sub_cancel_right] at this
  have key : ∀ x y : ℕ, y ≤ x → (2 : ℤ) ^ (n + 2) ∣ 5 ^ x - 5 ^ y → 2 ^ n ∣ x - y := by
    intro x y hyx h
    have e : (5 : ℤ) ^ x - 5 ^ y = 5 ^ y * (5 ^ (x - y) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hyx, mul_one]
    rw [e] at h
    have hcop : IsCoprime ((2 : ℤ) ^ (n + 2)) (5 ^ y) :=
      IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
    exact two_pow_dvd_of_five_pow (hcop.dvd_of_dvd_mul_left h)
  rcases le_total b a with hle | hle
  · exact ((Nat.modEq_iff_dvd' hle).mpr (key a b hle hab)).symm
  · have hba : (2 : ℤ) ^ (n + 2) ∣ 5 ^ b - 5 ^ a := by
      have := (dvd_neg).mpr hab
      rwa [neg_sub] at this
    exact (Nat.modEq_iff_dvd' hle).mpr (key b a hle hba)

end ZInQ.Manuscript.RC.Even
