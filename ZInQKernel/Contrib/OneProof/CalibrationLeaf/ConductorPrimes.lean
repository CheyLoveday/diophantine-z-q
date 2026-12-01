import ZInQKernel.Contrib.OneProof.CalibrationLeaf.UnifiedModel
import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.LevelGood
import ZInQKernel.RouteK.Rank.LFunctionCd
import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Curve

/-!
# The calibration leaf: the primes of `3ℓ` divide the level of `E_ℓ`

The calibration leaf (`CheapFields.lean`, `UnifiedModel.lean`) uses the hypothesis that every
prime of `3ℓ` divides `2N`, `N = newformLevel E_ℓ`. This file proves it for admissible `ℓ` from the
printed leaf `ModularNewform` alone, and restates the consumers with the hypothesis discharged.

* `not_pow_twelve_dvd`: for `ℓ` admissible and `p ∣ 3ℓ` prime, `p¹² ∤ 2304 ℓ⁶ = Δ(E_ℓ)`
  (`v₃(Δ) = 2`; `v_p(Δ) = 6` at `p ∣ ℓ`, `ℓ` squarefree and prime to `6`).
* `not_goodAt_Ecurve` (the local lemma): over `𝓞_v`, `p = natGenerator v ∣ 3ℓ`, the integral model
  `W = (0, 2ℓ, 0, −3ℓ², 0)` has `Δ_W ∉ 𝔪¹²`, so it is minimal (`isMinimal_baseChange_of_notMem`);
  every minimal model then has the valuation of `Δ_W` (`vK_minimal_Δ`), which is `< 1` since
  `p ∣ Δ_W`. So the minimal model of `E_ℓ` over `ℚ_v` does not have good reduction.
* `prime_dvd_newformLevel`: with `ModularNewform`, `p ∤ N` would give good reduction at `p`
  (`goodReductionOffLevel_of_modularNewform`), so `p ∣ N`.
* `prime_dvd_two_mul_newformLevel`, `primes_three_ell_dvd_two_newformLevel`: the corollary
  `p ∣ 2N`, the second in exactly the form of the leaf's hypothesis `hN`.
* `three_mul_dvd_newformLevel`: `3ℓ ∣ N` (`3ℓ` is squarefree).
* The consumers with `hN` discharged: `companion_not_dvd_three_ell_admissible`,
  `primes_three_ell_of_dvd_admissible`, `companion_not_dvd_six_admissible`,
  `goodModel_of_companion_admissible`, `calibrationInputsH_of_U_admissible`,
  `calibrationTarget_of_U_admissible`, `calibrationTarget_of_U_companion_admissible`.

Kind: PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Manuscript.RC.Wiring (CalibrationTarget CalibrationInputsH)
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open WeierstrassCurve

/-! ### The arithmetic of `Δ(E_ℓ)` -/

/-- **`p¹² ∤ 2304 ℓ⁶`** for `ℓ` admissible and `p ∣ 3ℓ` prime. PROVED. -/
theorem not_pow_twelve_dvd {ℓ p : ℕ} (hadm : Adm ℓ) (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ) :
    ¬ p ^ 12 ∣ 2304 * ℓ ^ 6 := by
  obtain ⟨-, hsq, h11⟩ := hadm
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp hpℓ with h3 | hpl
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    subst hp3
    have hcop : Nat.Coprime (3 ^ 12) (ℓ ^ 6) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega))
    have h' := hcop.dvd_of_dvd_mul_right h
    norm_num at h'
  · have hp2 : p ≠ 2 := by rintro rfl; omega
    have hp3 : p ≠ 3 := by rintro rfl; omega
    have hcop : Nat.Coprime (p ^ 12) 2304 := by
      apply Nat.Coprime.pow_left
      rw [show (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 by norm_num]
      exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2))
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_three).2 hp3))
    have h' : (p ^ 2) ^ 6 ∣ ℓ ^ 6 := by
      rw [← pow_mul]
      exact hcop.dvd_of_dvd_mul_left h
    rw [Nat.pow_dvd_pow_iff (by norm_num)] at h'
    have := hsq p (by rw [← pow_two]; exact h')
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)

/-! ### The local lemma -/

/-- **`E_ℓ` does not have good reduction at the primes of `3ℓ`** (`ℓ` admissible): the integral
model `(0, 2ℓ, 0, −3ℓ², 0)` over `𝓞_v` is minimal and its discriminant `2304 ℓ⁶` is not a unit.
PROVED. -/
theorem not_goodAt_Ecurve {ℓ p : ℕ} (hadm : Adm ℓ) (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : natGenerator v = p) :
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
    exact not_pow_twelve_dvd hadm hp hpℓ (by exact_mod_cast h)
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hadm.1.ne'
  have hΔ0 : ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    refine (map_ne_zero _).mpr ?_
    rw [Ecurve, curve_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hℓ0)
  have h1 := hg.goodReduction
  rw [ZInQ.Literature.vK_minimal_Δ _ hΔ0, hΔeq, valuation_of_algebraMap,
    intValuation_eq_one_iff] at h1
  exact h1 ((ZInQ.Literature.natCast_mem_maximalIdeal_iff v _).mpr
    (hpℓ.trans ⟨768 * ℓ ^ 5, by ring⟩))

/-! ### The level -/

/-- **The primes of `3ℓ` divide the level of `E_ℓ`** (`ℓ` admissible), from `ModularNewform`.
PROVED. -/
theorem prime_dvd_newformLevel (hMN : ModularNewform) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ) : p ∣ CST.newformLevel (Ecurve ℓ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hadm.1
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq p
  by_contra h
  exact not_goodAt_Ecurve hadm hp hpℓ v hv
    (GenusOdd.goodReductionOffLevel_of_modularNewform hMN (Ecurve ℓ) v (by rw [hv]; exact h))

/-- **The primes of `3ℓ` divide `2N`.** PROVED. -/
theorem prime_dvd_two_mul_newformLevel (hMN : ModularNewform) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hpℓ : p ∣ 3 * ℓ) : p ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  (prime_dvd_newformLevel hMN hadm hp hpℓ).trans (dvd_mul_left _ _)

/-- **The hypothesis `hN` of the calibration leaf**, for `ℓ` admissible, from `ModularNewform`.
PROVED. -/
theorem primes_three_ell_dvd_two_newformLevel (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  fun _ hq hqℓ => prime_dvd_two_mul_newformLevel hMN hadm hq hqℓ

/-- **`3ℓ ∣ N`** (`ℓ` admissible), from `ModularNewform`: `3ℓ` is squarefree and each of its primes
divides `N`. PROVED. -/
theorem three_mul_dvd_newformLevel (hMN : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    3 * ℓ ∣ CST.newformLevel (Ecurve ℓ) := by
  have hsq : Squarefree (3 * ℓ) := by
    obtain ⟨-, hsq, h11⟩ := hadm
    exact Nat.squarefree_mul_iff.mpr
      ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega), Nat.prime_three.squarefree,
        hsq⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact Finset.prod_primes_dvd _ (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime)
    (fun q hq => prime_dvd_newformLevel hMN hadm (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq))

/-! ### The calibration leaf with `hN` discharged -/

variable {ℓ : ℕ} {D : RCData ℓ}

/-- **`p ∤ 3ℓ` for `p ∣ k`** (`ℓ` admissible). PROVED. -/
theorem companion_not_dvd_three_ell_admissible (hMN : ModularNewform) (hadm : Adm ℓ)
    (hc : CompanionFacts D) : ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ (p ∣ 3 * ℓ) :=
  companion_not_dvd_three_ell hc (primes_three_ell_dvd_two_newformLevel hMN hadm)

/-- **The hypothesis `3ℓ ∣ N` of `primes_three_ell_of_dvd`, discharged** (`ℓ` admissible).
PROVED. -/
theorem primes_three_ell_of_dvd_admissible (hMN : ModularNewform) (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  primes_three_ell_of_dvd (three_mul_dvd_newformLevel hMN hadm)

/-- **`p ∤ 6 h_x ℓ` for `p ∣ k`** (`ℓ` admissible). PROVED. -/
theorem companion_not_dvd_six_admissible (hMN : ModularNewform) (hadm : Adm ℓ)
    (hc : CompanionFacts D) {F : Family} (hF : F.Admissible D.S D.kfin) (x : Addr F.b) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ∣ 6 * F.h x * ℓ) :=
  companion_not_dvd_six hc (primes_three_ell_dvd_two_newformLevel hMN hadm) hF x

/-- **The field `goodModel`** (`ℓ` admissible). PROVED. -/
def goodModel_of_companion_admissible (hMN : ModularNewform) (hadm : Adm ℓ)
    (hc : CompanionFacts D) {F : Family} (hF : F.Admissible D.S D.kfin) (x : Addr F.b) :
    ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (F.h x : ℚ)) p :=
  goodModel_of_companion hc (primes_three_ell_dvd_two_newformLevel hMN hadm) hF x

/-- **`CalibrationInputsH` from the unified leaf and the companion facts**, for `ℓ` admissible,
with the hypothesis on the primes of `3ℓ` discharged by `ModularNewform`. PROVED. -/
theorem calibrationInputsH_of_U_admissible (hMN : ModularNewform) (hadm : Adm ℓ)
    (hc : CompanionFacts D) (h : CalibrationInputsU D hc.neg) : CalibrationInputsH D :=
  calibrationInputsH_of_U hc (primes_three_ell_dvd_two_newformLevel hMN hadm) h

/-- **`RCSteps.calibration` from the unified leaf** (`ℓ` admissible). PROVED. -/
theorem calibrationTarget_of_U_admissible (Pr : Prints) (hMN : ModularNewform) (hadm : Adm ℓ)
    (hc : CompanionFacts D) (h : CalibrationInputsU D hc.neg) : CalibrationTarget D :=
  calibrationTarget_of_U Pr hadm.1 hc (primes_three_ell_dvd_two_newformLevel hMN hadm) h

/-- **`RCSteps.calibration` from the companion step and the unified leaf** (`ℓ` admissible), with
`3ℓ ∣ N` discharged. PROVED. -/
theorem calibrationTarget_of_U_companion_admissible (Pr : Prints) (hMN : ModularNewform)
    (hadm : Adm ℓ) (hcomp : Wiring.CompanionTarget D) (hne : ¬ D.OddEmptyUnit)
    (h : CalibrationInputsU D (CompanionFacts.of_target hcomp hne).neg) : CalibrationTarget D :=
  calibrationTarget_of_U_companion Pr hadm.1 hcomp hne (three_mul_dvd_newformLevel hMN hadm) h

end ZInQ.Manuscript.RC.CalibrationLeaf
