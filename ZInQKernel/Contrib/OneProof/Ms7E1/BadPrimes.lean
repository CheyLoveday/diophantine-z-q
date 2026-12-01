import ZInQKernel.Contrib.OneProof.Ms7E1.Level

/-!
# The primes of `3ℓ` are minimal bad primes of the model of `E_ℓ`

Manuscript `diophantine_zq.tex`: `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` for positive squarefree
`ℓ ≡ 11 (mod 12)`, with `Δ = 2304ℓ⁶` (tex 1761–1767).

`LevelSupport3` (in `Level.lean`) asks every prime dividing `3ℓ` to divide the curve's level
`N₀ ℓ`. Its arithmetic half is proved here: at an admissible `ℓ`, every prime `p ∣ 3ℓ` has
`0 < v_p(Δ) < 12` for the integral model `Ecurve ℓ` (`v₃(Δ) = 2` since `3 ∤ ℓ`; `v_p(Δ) = 6` at
`p ∣ ℓ`, since `p ∤ 6` and `p ∥ ℓ`). A model with integral coefficients and `v_p(Δ) < 12` is minimal
at `p`, so `p ∣ Δ` means bad reduction at `p`. What remains is the passage from a minimal bad prime
to the level, isolated as `MinimalBadDividesLevel`:

* `ecurveDeltaNat`, `ecurve_Δ_eq`, `padicValRat_ecurve_Δ` (definition, PROVED): `Δ(E_ℓ) = 2304ℓ⁶`;
* `padicValNat_ecurveDeltaNat_of_dvd` (PROVED): the valuations above;
* `MinimalBadDividesLevel` (definition, a Prop; isolated, kind I): at an admissible `ℓ`, a prime at
  which the integral model of `E_ℓ` has `0 < v_p(Δ) < 12` divides `N₀ ℓ`;
* `levelSupport3_of_minimalBad` (PROVED): `MinimalBadDividesLevel → LevelSupport3`.

Kinds: definitions, one isolated statement (`MinimalBadDividesLevel`), PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7E1

open ZInQ.Contrib.CloudB3RC53 (Ecurve Adm)

/-- The discriminant of the integral model `y² = x(x − ℓ)(x + 3ℓ)` as a natural number,
`2304 ℓ⁶` (definition). -/
def ecurveDeltaNat (ℓ : ℕ) : ℕ := 2304 * ℓ ^ 6

/-- **`Δ(E_ℓ) = 2304 ℓ⁶`** (PROVED; tex 1765). -/
theorem ecurve_Δ_eq (ℓ : ℕ) : (Ecurve ℓ).Δ = (ecurveDeltaNat ℓ : ℚ) := by
  have h : (Ecurve ℓ).Δ = 2304 * (ℓ : ℚ) ^ 6 := by
    simp [ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h, ecurveDeltaNat]
  push_cast
  ring

/-- The valuation of `Δ(E_ℓ)` is that of `2304 ℓ⁶` (PROVED). -/
theorem padicValRat_ecurve_Δ (ℓ p : ℕ) :
    padicValRat p (Ecurve ℓ).Δ = padicValNat p (ecurveDeltaNat ℓ) := by
  rw [ecurve_Δ_eq, padicValRat.of_nat]

/-- **At an admissible `ℓ`, every prime dividing `3ℓ` has `0 < v_p(2304ℓ⁶) < 12`** (PROVED):
`v₃ = 2`, as `3 ∤ ℓ`; and `v_p = 6` at a prime `p ∣ ℓ`, as `p ∤ 6` (`ℓ ≡ 11 (mod 12)`) and
`p ∥ ℓ` (`ℓ` squarefree). -/
theorem padicValNat_ecurveDeltaNat_of_dvd {ℓ : ℕ} (hadm : Adm ℓ) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 3 * ℓ) :
    0 < padicValNat p (ecurveDeltaNat ℓ) ∧ padicValNat p (ecurveDeltaNat ℓ) < 12 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpos, hsq, hmod⟩ := hadm
  have hℓ : ℓ ≠ 0 := hpos.ne'
  have hval : padicValNat p (ecurveDeltaNat ℓ) = padicValNat p 2304 + 6 * padicValNat p ℓ := by
    rw [ecurveDeltaNat, padicValNat.mul (by norm_num) (pow_ne_zero 6 hℓ), padicValNat.pow ℓ 6]
  have hle : padicValNat p ℓ ≤ 1 := by
    have h1 := Squarefree.natFactorization_le_one p hsq
    rwa [Nat.factorization_def ℓ hp] at h1
  have h2304 : (2304 : ℕ) = 3 ^ 2 * 2 ^ 8 := by norm_num
  by_cases h3 : p = 3
  · subst h3
    have h3ℓ : ¬ 3 ∣ ℓ := by omega
    have hℓ0 : padicValNat 3 ℓ = 0 := padicValNat.eq_zero_of_not_dvd h3ℓ
    have h3v : padicValNat 3 2304 = 2 := by
      rw [h2304, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2 ^ 8)]
    rw [hval, hℓ0, h3v]
    omega
  · have hpℓ : p ∣ ℓ := by
      rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h) h3
      · exact h
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hp2304 : ¬ p ∣ 2304 := by
      rw [h2304]
      intro h
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))
    have hge : 1 ≤ padicValNat p ℓ := one_le_padicValNat_of_dvd hℓ hpℓ
    rw [hval, padicValNat.eq_zero_of_not_dvd hp2304]
    omega

/-- **A minimal bad prime of the model of `E_ℓ` divides the curve's level** (definition, a Prop;
isolated, kind I): at every admissible `ℓ`, a prime `p` at which the integral model `Ecurve ℓ` has
`0 < v_p(Δ) < 12` divides `N₀ ℓ`.

Why it holds (not formalized; sources UNREAD): an integral Weierstrass model with `v_p(Δ) < 12` is
minimal at `p` (Silverman, AEC, VII.1, the remark after Prop. VII.1.3), so `p ∣ Δ` is bad reduction
at `p` (AEC VII.5); the primes of bad reduction are the primes of the conductor
(Néron–Ogg–Shafarevich; Serre–Tate 1968; Ogg's formula); and the level `N₀ ℓ` is the conductor
(the least level of a cusp form with the coefficients of `E_ℓ`: BCDT, Theorem A; Carayol 1986,
Théorème (A); Atkin–Lehner–Li). The manuscript reads the level as the conductor (tex 1780). -/
def MinimalBadDividesLevel : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → ∀ p : ℕ, p.Prime → 0 < padicValRat p (Ecurve ℓ).Δ →
    padicValRat p (Ecurve ℓ).Δ < 12 → p ∣ ZInQ.Manuscript.RC.EvenUpperText.N₀ ℓ

/-- **The level support from the minimal bad primes** (PROVED): every prime of `3ℓ` is a minimal
bad prime of the model at an admissible `ℓ` (`padicValNat_ecurveDeltaNat_of_dvd`). -/
theorem levelSupport3_of_minimalBad (h : MinimalBadDividesLevel) : LevelSupport3 := by
  intro ℓ hadm p hp hdvd
  obtain ⟨h0, h12⟩ := padicValNat_ecurveDeltaNat_of_dvd hadm hp hdvd
  refine h ℓ hadm p hp ?_ ?_
  · rw [padicValRat_ecurve_Δ]
    exact_mod_cast h0
  · rw [padicValRat_ecurve_Δ]
    exact_mod_cast h12

end ZInQ.Contrib.OneProof.Ms7E1
