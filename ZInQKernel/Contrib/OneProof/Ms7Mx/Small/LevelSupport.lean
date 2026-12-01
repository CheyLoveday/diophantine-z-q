import ZInQKernel.Contrib.OneProof.Ms74Final.Inputs
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes
import ZInQKernel.Contrib.OneProof.Ms3Interface.FinalAll

/-!
# Theorem 5.3, item 7 (i): the level support of `E_ℓ` from the modular newform print

Manuscript `diophantine_zq.tex`, Section 3 (tex 1761–1784): `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` with
`Δ = 2304ℓ⁶`; by BCDT the curve is modular and `N` is its conductor, the level of the attached
newform. The leaves of Theorem 5.3 ask `hmb`, that a minimal bad prime of the integral model divides
the level `N₀ ℓ = newformLevel (Ecurve ℓ)`: at the primes of `3ℓ` in edition MS7.4
(`Ms74Final.MinimalBadDividesLevel3`), at every prime in editions MS7.2 and MS7.3
(`Ms7E1.MinimalBadDividesLevel`).

Both are PROVED here from the print `PrintsAnalytic.ModularNewform` alone.

* At the primes of `3ℓ`, main's `CalibrationLeaf.prime_dvd_newformLevel` is used unchanged: the
  integral model is minimal at `p ∣ 3ℓ` (`p¹² ∤ 2304ℓ⁶`), its discriminant is not a unit there, so
  `E_ℓ` has bad reduction at `p`, and the newform print gives good reduction off the level.
* At `p = 2`, the one new case, `v₂(2304ℓ⁶) = 8 < 12` and the same minimal-model argument applies
  (`not_goodAt_of_minimalBad`: the argument of main's `CalibrationLeaf.not_goodAt_Ecurve`, with its
  hypothesis `p ∣ 3ℓ` replaced by `p ∣ 2304ℓ⁶` and `p¹² ∤ 2304ℓ⁶`).
* A prime with `0 < v_p(Δ)` divides `2304ℓ⁶ = 2⁸ · (3ℓ)² · ℓ⁴`, so it is `2` or divides `3ℓ`.

The leaves bind `Lv : GenusLeaves`, and `Ms3Interface.hM3 Lv : ModularNewform` is the print they
already use (`modular := hM3 Lv` in the even-side inputs), so both forms of `hmb` follow from the
leaves' own `Lv` (`hmb3_of_genusLeaves`, `hmb_of_genusLeaves`).

* `padicValNat_two_ecurveDeltaNat` (PROVED): `v₂(2304ℓ⁶) = 8` at admissible `ℓ`;
* `not_goodAt_of_minimalBad`, `prime_dvd_newformLevel_of_minimalBad`, `two_dvd_newformLevel`
  (PROVED);
* `levelSupport3_of_modularNewform`, `minimalBadDividesLevel3_of_modularNewform`,
  `minimalBadDividesLevel_of_modularNewform` (PROVED);
* `hmb3_of_genusLeaves`, `hmb_of_genusLeaves` (PROVED);
* `admEleven`, `minimalBad_premises_at_eleven`, `levelPrimes_at_eleven` (PROVED): the check at
  `ℓ = 11`.

Kinds: PROVED theorems.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.Small

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open WeierstrassCurve

/-! ### The discriminant at `2` -/

/-- **`v₂(2304 ℓ⁶) = 8`** at admissible `ℓ` (PROVED): `2304 = 2⁸ · 3²` and `ℓ` is odd. -/
theorem padicValNat_two_ecurveDeltaNat {ℓ : ℕ} (hadm : Adm ℓ) :
    padicValNat 2 (Ms7E1.ecurveDeltaNat ℓ) = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hpos, -, hmod⟩ := hadm
  have hℓ : ℓ ≠ 0 := hpos.ne'
  have h2ℓ : ¬ 2 ∣ ℓ := by omega
  have hval : padicValNat 2 (Ms7E1.ecurveDeltaNat ℓ) =
      padicValNat 2 2304 + 6 * padicValNat 2 ℓ := by
    rw [Ms7E1.ecurveDeltaNat, padicValNat.mul (by norm_num) (pow_ne_zero 6 hℓ),
      padicValNat.pow ℓ 6]
  have h2304 : padicValNat 2 2304 = 8 := by
    rw [show (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3 ^ 2)]
  rw [hval, h2304, padicValNat.eq_zero_of_not_dvd h2ℓ]

/-! ### The local lemma at a minimal bad prime -/

/-- **A minimal bad prime of the integral model of `E_ℓ` is a prime of bad reduction** (PROVED):
if `p ∣ 2304ℓ⁶` and `p¹² ∤ 2304ℓ⁶`, the integral model `(0, 2ℓ, 0, −3ℓ², 0)` over `𝓞_v`
(`natGenerator v = p`) is minimal and its discriminant is not a unit, so `E_ℓ` does not have good
reduction at `v`. This is the argument of `CalibrationLeaf.not_goodAt_Ecurve` with its hypothesis
`p ∣ 3ℓ` replaced by these two. -/
theorem not_goodAt_of_minimalBad {ℓ p : ℕ} (hadm : Adm ℓ) (hd : p ∣ 2304 * ℓ ^ 6)
    (h12 : ¬ p ^ 12 ∣ 2304 * ℓ ^ 6) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : natGenerator v = p) :
    ¬ GenusOdd.GoodAt (Ecurve ℓ) v := by
  intro hg
  subst hv
  let W : WeierstrassCurve (v.adicCompletionIntegers ℚ) := ⟨0, 2 * ℓ, 0, -3 * ℓ ^ 2, 0⟩
  have hW : W.baseChange (v.adicCompletion ℚ) = (Ecurve ℓ).baseChange (v.adicCompletion ℚ) := by
    ext <;> simp only [W, ZInQ.Manuscript.curve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul, map_ofNat, map_natCast, map_neg,
      map_pow, map_zero]
  have hWΔ : W.Δ = ((2304 * ℓ ^ 6 : ℕ) : v.adicCompletionIntegers ℚ) := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    push_cast
    ring
  have hΔeq : ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        ((2304 * ℓ ^ 6 : ℕ) : v.adicCompletionIntegers ℚ) := by
    rw [← hW, WeierstrassCurve.baseChange, map_Δ, hWΔ]
  have hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) := by
    rw [← hW]
    apply ZInQ.Literature.isMinimal_baseChange_of_notMem
    rw [hWΔ, ← Int.cast_natCast, ZInQ.Literature.intCast_mem_maximalIdeal_pow_iff]
    intro h
    exact h12 (by exact_mod_cast h)
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hadm.1.ne'
  have hΔ0 : ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    refine (map_ne_zero _).mpr ?_
    rw [Ecurve, curve_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hℓ0)
  have h1 := hg.goodReduction
  rw [ZInQ.Literature.vK_minimal_Δ _ hΔ0, hΔeq, valuation_of_algebraMap,
    intValuation_eq_one_iff] at h1
  exact h1 ((ZInQ.Literature.natCast_mem_maximalIdeal_iff v _).mpr hd)

/-- **A minimal bad prime divides the level** (PROVED, from `ModularNewform`): the newform print
gives good reduction at every prime not dividing the level
(`GenusOdd.goodReductionOffLevel_of_modularNewform`), and `not_goodAt_of_minimalBad` excludes it. -/
theorem prime_dvd_newformLevel_of_minimalBad (hMN : ModularNewform) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hd : p ∣ 2304 * ℓ ^ 6) (h12 : ¬ p ^ 12 ∣ 2304 * ℓ ^ 6) :
    p ∣ CST.newformLevel (Ecurve ℓ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hadm.1
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq p
  by_contra h
  exact not_goodAt_of_minimalBad hadm hd h12 v hv
    (GenusOdd.goodReductionOffLevel_of_modularNewform hMN (Ecurve ℓ) v (by rw [hv]; exact h))

/-- **`2` divides the level of `E_ℓ`** (PROVED, from `ModularNewform`): `v₂(2304ℓ⁶) = 8 < 12`. -/
theorem two_dvd_newformLevel (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    2 ∣ CST.newformLevel (Ecurve ℓ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : 2304 * ℓ ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hadm.1.ne')
  refine prime_dvd_newformLevel_of_minimalBad hMN hadm Nat.prime_two
    (Dvd.dvd.mul_right (by norm_num) _) ?_
  rw [padicValNat_dvd_iff_le hne]
  have h8 := padicValNat_two_ecurveDeltaNat hadm
  rw [Ms7E1.ecurveDeltaNat] at h8
  omega

/-! ### The two forms of `hmb` -/

/-- **`LevelSupport3` from the modular newform print** (PROVED): main's
`CalibrationLeaf.prime_dvd_newformLevel`; `N₀ ℓ` is `newformLevel (Ecurve ℓ)` by definition. -/
theorem levelSupport3_of_modularNewform (hMN : ModularNewform) : Ms7E1.LevelSupport3 :=
  fun _ hadm _ hp hpℓ => CalibrationLeaf.prime_dvd_newformLevel hMN hadm hp hpℓ

/-- **The field `hmb` of edition MS7.4** (PROVED, from `ModularNewform`), through
`Ms74Final.minimalBadDividesLevel3_iff`. -/
theorem minimalBadDividesLevel3_of_modularNewform (hMN : ModularNewform) :
    Ms74Final.MinimalBadDividesLevel3 :=
  Ms74Final.minimalBadDividesLevel3_iff.2 (levelSupport3_of_modularNewform hMN)

/-- **The field `hmb` of editions MS7.2 and MS7.3** (PROVED, from `ModularNewform`): a prime with
`0 < v_p(Δ)` divides `2304ℓ⁶ = 2⁸ · (3ℓ)² · ℓ⁴`, so it is `2` (`two_dvd_newformLevel`) or divides
`3ℓ` (`CalibrationLeaf.prime_dvd_newformLevel`); the bound `v_p(Δ) < 12` is not needed. -/
theorem minimalBadDividesLevel_of_modularNewform (hMN : ModularNewform) :
    Ms7E1.MinimalBadDividesLevel := by
  intro ℓ hadm p hp h0 _
  rw [Ms7E1.padicValRat_ecurve_Δ] at h0
  have hd : p ∣ 2304 * ℓ ^ 6 := by
    have : Fact p.Prime := ⟨hp⟩
    have h1 : 0 < padicValNat p (Ms7E1.ecurveDeltaNat ℓ) := by exact_mod_cast h0
    exact dvd_of_one_le_padicValNat (Nat.succ_le_of_lt h1)
  have hsplit : 2304 * ℓ ^ 6 = 2 ^ 8 * ((3 * ℓ) ^ 2 * ℓ ^ 4) := by ring
  rw [hsplit] at hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h2 | h3ℓ
  · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
    subst hp2
    exact two_dvd_newformLevel hMN hadm
  · have hpℓ : p ∣ 3 * ℓ := by
      rcases (Nat.Prime.dvd_mul hp).1 h3ℓ with h | h
      · exact hp.dvd_of_dvd_pow h
      · exact (hp.dvd_of_dvd_pow h).trans (dvd_mul_left ℓ 3)
    exact CalibrationLeaf.prime_dvd_newformLevel hMN hadm hp hpℓ

/-- **The field `hmb` of edition MS7.4 from the leaves' own `Lv`** (PROVED): `hM3 Lv` is the modular
newform print carried by the genus leaves. -/
theorem hmb3_of_genusLeaves (Lv : GenusData.GenusLeaves) : Ms74Final.MinimalBadDividesLevel3 :=
  minimalBadDividesLevel3_of_modularNewform (Ms3Interface.hM3 Lv)

/-- **The field `hmb` of editions MS7.2 and MS7.3 from the leaves' own `Lv`** (PROVED). -/
theorem hmb_of_genusLeaves (Lv : GenusData.GenusLeaves) : Ms7E1.MinimalBadDividesLevel :=
  minimalBadDividesLevel_of_modularNewform (Ms3Interface.hM3 Lv)

/-! ### The check at `ℓ = 11` -/

/-- **`ℓ = 11` is admissible** (PROVED): `11` is positive and prime, hence squarefree, and
`11 ≡ 11 (mod 12)`. -/
theorem admEleven : Adm 11 :=
  ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by norm_num⟩

/-- **The premises of the full form are met at `ℓ = 11`** (PROVED): `v₂ = 8`, `v₃ = 2` and
`v₁₁ = 6` for `Δ(E₁₁) = 2304 · 11⁶`, all in `(0, 12)`. -/
theorem minimalBad_premises_at_eleven :
    (0 < padicValRat 2 (Ecurve 11).Δ ∧ padicValRat 2 (Ecurve 11).Δ < 12) ∧
    (0 < padicValRat 3 (Ecurve 11).Δ ∧ padicValRat 3 (Ecurve 11).Δ < 12) ∧
    (0 < padicValRat 11 (Ecurve 11).Δ ∧ padicValRat 11 (Ecurve 11).Δ < 12) := by
  have h3 := Ms7E1.padicValNat_ecurveDeltaNat_of_dvd admEleven Nat.prime_three
    (by norm_num : 3 ∣ 3 * 11)
  have h11 := Ms7E1.padicValNat_ecurveDeltaNat_of_dvd admEleven
    (by norm_num : Nat.Prime 11) (by norm_num : 11 ∣ 3 * 11)
  have h2 := padicValNat_two_ecurveDeltaNat admEleven
  simp only [Ms7E1.padicValRat_ecurve_Δ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h2]
    norm_num
  · rw [h2]
    norm_num
  · exact_mod_cast h3.1
  · exact_mod_cast h3.2
  · exact_mod_cast h11.1
  · exact_mod_cast h11.2

/-- **The level primes at `ℓ = 11`** (PROVED, from `ModularNewform`): the full form, applied at the
premises of `minimalBad_premises_at_eleven`, gives `2`, `3` and `11` dividing `N₀ 11`; this answers
the question `3 ∣ N₀ 11 ∧ 11 ∣ N₀ 11` of the MS7.4 sweep
(`Ms74Final.minimalBadDividesLevel3_at_eleven_iff`). -/
theorem levelPrimes_at_eleven (hMN : ModularNewform) :
    2 ∣ EvenUpperText.N₀ 11 ∧ 3 ∣ EvenUpperText.N₀ 11 ∧ 11 ∣ EvenUpperText.N₀ 11 := by
  obtain ⟨⟨a0, a12⟩, ⟨b0, b12⟩, ⟨c0, c12⟩⟩ := minimalBad_premises_at_eleven
  have H := minimalBadDividesLevel_of_modularNewform hMN 11 admEleven
  exact ⟨H 2 Nat.prime_two a0 a12, H 3 Nat.prime_three b0 b12, H 11 (by norm_num) c0 c12⟩

end ZInQ.Contrib.OneProof.Ms7Mx.Small
