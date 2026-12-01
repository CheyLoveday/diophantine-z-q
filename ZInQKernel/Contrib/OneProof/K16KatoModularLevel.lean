import ZInQKernel.Contrib.OneProof.K16KatoH2TorsionEll

/-! # The level of the newform: BCDT's "level `N(E)`", prime-support form

`KatoLevelBCDT W` (a predicate on the shared witness, to be conjoined inside the modularity leaf
`KatoModularWith E' P`): the primes dividing the level `W.N` are exactly the primes of bad
reduction of `E'`. Printed source: BCDT, J. AMS 14 (2001), Introduction (author manuscript),
condition "(2) The L-function L(E, s) of E equals the L-function L(f, s) for some eigenform f of
weight 2 and level N(E)", one of the six equivalent conditions defining "modular", and Theorem A
"If E/ℚ is an elliptic curve, then E is modular." Only the prime support of `N(E)` is used: the
conductor's primes are the primes of bad reduction (TRANSCRIPTION of the definition of the
conductor; no exponent is used).

`EllGoodAt E' p`: some integral Weierstrass model of `E'` (up to a change of variables over `ℚ`) has
discriminant prime to `p`.

PROVED: **`ecurve_goodAt_iff`**: for `ℓ > 0` squarefree and `p` prime, `E_ℓ` has good reduction at
`p` iff `p ∤ 6ℓ` (`Δ(E_ℓ) = 2⁸·3²·ℓ⁶`, and `v_p(Δ)` changes by multiples of `12` under changes of
variables); **`katoLevel_ecurve`**: under `KatoLevelBCDT W` for `E' = E_ℓ`, `p ∣ W.N ↔ p ∣ 6ℓ`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open WeierstrassCurve
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.K16KatoModular

/-- **Good reduction at `p`**: some integral model of `E'` (up to a rational change of variables)
has discriminant prime to `p`. -/
def EllGoodAt (E' : WeierstrassCurve ℚ) (p : ℕ) : Prop :=
  ∃ (Wz : WeierstrassCurve ℤ) (C : VariableChange ℚ),
    C • Wz.map (Int.castRingHom ℚ) = E' ∧ ¬ (p : ℤ) ∣ Wz.Δ

/-- **BCDT's level, prime-support form**: `p ∣ N(f) ↔ E'` has bad reduction at `p`. -/
def KatoLevelBCDT {E' : WeierstrassCurve ℚ} (W : KatoNewformRep E') : Prop :=
  ∀ p : ℕ, p.Prime → (p ∣ W.N ↔ ¬ EllGoodAt E' p)

/-- The integral model `⟨0, 2ℓ, 0, −3ℓ², 0⟩` of `E_ℓ`. -/
def katoEcurveZ (ℓ : ℕ) : WeierstrassCurve ℤ := ⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩

theorem katoEcurveZ_map (ℓ : ℕ) : (katoEcurveZ ℓ).map (Int.castRingHom ℚ) = Ecurve ℓ := by
  ext <;> simp [katoEcurveZ, Ecurve, ZInQ.Manuscript.curve]

theorem katoEcurveZ_Δ (ℓ : ℕ) : (katoEcurveZ ℓ).Δ = 2304 * (ℓ : ℤ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, katoEcurveZ]
  ring

theorem katoEcurve_Δ (ℓ : ℕ) : (Ecurve ℓ).Δ = 2304 * (ℓ : ℚ) ^ 6 := by
  rw [← katoEcurveZ_map, map_Δ, katoEcurveZ_Δ, map_mul, map_pow, map_natCast]
  norm_num

/-- `v_p` of `Δ(E_ℓ)` for `ℓ` squarefree is not a multiple of `12` when `p ∣ 6ℓ`. -/
theorem katoEcurve_val_not_dvd {ℓ : ℕ} (hℓ : 0 < ℓ) (hsq : Squarefree ℓ) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ 6 * ℓ) : ¬ (12 : ℤ) ∣ padicValRat p ((Ecurve ℓ).Δ) := by
  have := Fact.mk hp
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [katoEcurve_Δ, padicValRat.mul (by norm_num) (pow_ne_zero 6 hℓ0), padicValRat.pow,
    show (2304 : ℚ) = ((2304 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, padicValRat.of_nat]
  have hvℓ : padicValNat p ℓ ≤ 1 := by
    by_contra hc
    push Not at hc
    have h2 : p ^ 2 ∣ ℓ := (padicValNat_dvd_iff_le hℓ.ne').mpr hc
    have hu := hsq p (by rw [← pow_two]; exact h2)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp hu)
  have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h6 | hl
  · have : p = 2 ∨ p = 3 := by
      have h6' : p ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    rcases this with rfl | rfl
    · rw [h2304, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3 ^ 2)]
      interval_cases (padicValNat 2 ℓ) <;> omega
    · rw [h2304, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 8)]
      interval_cases (padicValNat 3 ℓ) <;> omega
  · have h1 : padicValNat p ℓ = 1 := by
      have := (padicValNat_dvd_iff_le (p := p) hℓ.ne').mp (by rw [pow_one]; exact hl)
      omega
    rw [h1]
    by_cases hp23 : p = 2 ∨ p = 3
    · rcases hp23 with rfl | rfl
      · rw [h2304, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3 ^ 2)]
        omega
      · rw [h2304, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 8)]
        omega
    · push Not at hp23
      have hnd : ¬ p ∣ 2304 := by
        rw [h2304]
        intro hd
        rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
        · exact hp23.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
        · exact hp23.2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
      rw [padicValNat.eq_zero_of_not_dvd hnd]
      omega

/-- **`E_ℓ` has good reduction at `p` iff `p ∤ 6ℓ`** (`ℓ > 0` squarefree, `p` prime). -/
theorem ecurve_goodAt_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (hsq : Squarefree ℓ) {p : ℕ} (hp : p.Prime) :
    EllGoodAt (Ecurve ℓ) p ↔ ¬ p ∣ 6 * ℓ := by
  have := Fact.mk hp
  constructor
  · rintro ⟨Wz, C, hC, hpΔ⟩ hpd
    apply katoEcurve_val_not_dvd hℓ hsq hp hpd
    have hΔ : (Ecurve ℓ).Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (Wz.Δ : ℚ) := by
      rw [← hC, variableChange_Δ, map_Δ]
      rfl
    have hW0 : (Wz.Δ : ℚ) ≠ 0 := by
      intro h0
      have hne : (Ecurve ℓ).Δ ≠ 0 := by
        rw [katoEcurve_Δ]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (by exact_mod_cast hℓ.ne'))
      exact hne (by rw [hΔ, h0, mul_zero])
    have hv0 : padicValRat p (Wz.Δ : ℚ) = 0 := by
      rw [padicValRat.of_int]
      have : padicValInt p Wz.Δ = 0 := padicValInt.eq_zero_of_not_dvd hpΔ
      rw [this, Nat.cast_zero]
    rw [hΔ, padicValRat.mul (pow_ne_zero 12 (Units.ne_zero _)) hW0,
      padicValRat.pow, hv0, add_zero]
    exact dvd_mul_of_dvd_left (by norm_num) _
  · intro hpd
    refine ⟨katoEcurveZ ℓ, 1, by rw [one_smul, katoEcurveZ_map], ?_⟩
    rw [katoEcurveZ_Δ]
    intro hd
    apply hpd
    have h2304 : (2304 : ℤ) = 6 ^ 2 * 2 ^ 6 := by norm_num
    rw [h2304] at hd
    rcases (Int.Prime.dvd_mul' hp hd) with h | h
    · rcases (Int.Prime.dvd_mul' hp h) with h' | h'
      · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp h')) _
      · exact dvd_mul_of_dvd_left (dvd_trans (Int.natCast_dvd_natCast.mp
          (Int.Prime.dvd_pow' hp h')) (by norm_num)) _
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp h)) _

/-- **The level of `E_ℓ`'s newform**: `p ∣ W.N ↔ p ∣ 6ℓ`, from `KatoLevelBCDT`. -/
theorem katoLevel_ecurve {ℓ : ℕ} (hℓ : 0 < ℓ) (hsq : Squarefree ℓ) (W : KatoNewformRep (Ecurve ℓ))
    (hW : KatoLevelBCDT W) {p : ℕ} (hp : p.Prime) : p ∣ W.N ↔ p ∣ 6 * ℓ := by
  rw [hW p hp, ecurve_goodAt_iff hℓ hsq hp, not_not]

end ZInQ.Contrib.K16KatoTwist
