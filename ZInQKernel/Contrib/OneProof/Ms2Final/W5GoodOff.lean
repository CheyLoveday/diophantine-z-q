import ZInQKernel.Contrib.OneProof.Ms2ThetaRows.Leaves
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes

/-!
# The theta-rows field `GoodReductionOffLevel` from modularity

For `ℓ` admissible and `N = newformLevel E_ℓ`, the curve `E_ℓ` itself (the model
`y² = x³ + 2ℓ x² − 3ℓ² x`, not merely its minimal model) has good reduction over `ℤ_v` at every
place `v` with `p = natGenerator v ∤ N`.

* `w5g_not_goodAt`: if `p ∣ Δ = 2304 ℓ⁶` and `p¹² ∤ Δ`, the minimal model of `E_ℓ` over `ℚ_v` does
  not have good reduction (the integral model `(0, 2ℓ, 0, −3ℓ², 0)` is minimal and its
  discriminant is not a unit).
* `w5g_prime_dvd_level`: from `ModularNewform`, every prime of `6ℓ` divides `N` (`p = 2`:
  `v₂(Δ) = 8 < 12` since `ℓ` is odd; `p ∣ 3ℓ`: the calibration leaf).
* `w5g_hasGoodReduction_of_not_dvd`: if `p ∤ Δ`, the model of `E_ℓ` is integral with unit
  discriminant, hence minimal with good reduction.
* `w5g_goodOff`: the field `Ms2ThetaRows.GoodReductionOffLevel ℓ`.

Kind: PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open WeierstrassCurve

/-- The integral model `(0, 2ℓ, 0, −3ℓ², 0)` of `E_ℓ` over `𝓞_v`. -/
def w5gModel (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    WeierstrassCurve (v.adicCompletionIntegers ℚ) :=
  ⟨0, 2 * ℓ, 0, -3 * ℓ ^ 2, 0⟩

/-- The integral model base-changes to `E_ℓ` over `ℚ_v`. PROVED. -/
theorem w5gModel_baseChange (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (w5gModel ℓ v).baseChange (v.adicCompletion ℚ) =
      (Ecurve ℓ).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp only [w5gModel, ZInQ.Manuscript.curve, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_mul, map_ofNat, map_natCast, map_neg,
    map_pow, map_zero]

/-- The discriminant of the integral model is `2304 ℓ⁶`. PROVED. -/
theorem w5gModel_Δ (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (w5gModel ℓ v).Δ = ((2304 * ℓ ^ 6 : ℕ) : v.adicCompletionIntegers ℚ) := by
  simp only [w5gModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

/-- The discriminant of `E_ℓ` over `ℚ_v` is the image of `2304 ℓ⁶ ∈ 𝓞_v`. PROVED. -/
theorem w5g_Δ_eq (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
        ((2304 * ℓ ^ 6 : ℕ) : v.adicCompletionIntegers ℚ) := by
  rw [← w5gModel_baseChange, WeierstrassCurve.baseChange, map_Δ, w5gModel_Δ]

/-- **No good reduction at a prime `p` with `p ∣ 2304 ℓ⁶` and `p¹² ∤ 2304 ℓ⁶`.** PROVED. -/
theorem w5g_not_goodAt {ℓ p : ℕ} (hℓ : 0 < ℓ) (hpΔ : p ∣ 2304 * ℓ ^ 6)
    (h12 : ¬ p ^ 12 ∣ 2304 * ℓ ^ 6) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : natGenerator v = p) :
    ¬ GenusOdd.GoodAt (Ecurve ℓ) v := by
  intro hg
  subst hv
  have hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) := by
    rw [← w5gModel_baseChange]
    apply ZInQ.Literature.isMinimal_baseChange_of_notMem
    rw [w5gModel_Δ, ← Int.cast_natCast, ZInQ.Literature.intCast_mem_maximalIdeal_pow_iff]
    intro h
    exact h12 (by exact_mod_cast h)
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hΔ0 : ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    refine (map_ne_zero _).mpr ?_
    rw [Ecurve, curve_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hℓ0)
  have h1 := hg.goodReduction
  rw [ZInQ.Literature.vK_minimal_Δ _ hΔ0, w5g_Δ_eq, valuation_of_algebraMap,
    intValuation_eq_one_iff] at h1
  exact h1 ((ZInQ.Literature.natCast_mem_maximalIdeal_iff v _).mpr hpΔ)

/-- **`2¹² ∤ 2304 ℓ⁶`** for `ℓ` admissible (`ℓ` is odd, `v₂(2304) = 8`). PROVED. -/
theorem w5g_two_not_pow_twelve {ℓ : ℕ} (hadm : Adm ℓ) : ¬ 2 ^ 12 ∣ 2304 * ℓ ^ 6 := by
  obtain ⟨-, -, h11⟩ := hadm
  intro h
  have hcop : Nat.Coprime (2 ^ 12) (ℓ ^ 6) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have h' := hcop.dvd_of_dvd_mul_right h
  norm_num at h'

/-- **`2` divides the level of `E_ℓ`** (`ℓ` admissible), from `ModularNewform`. PROVED. -/
theorem w5g_two_dvd_level (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    2 ∣ CST.newformLevel (Ecurve ℓ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (Ecurve ℓ).IsElliptic := Nonvanishing.curve_nat_isElliptic hadm.1
  obtain ⟨v, hv⟩ := ZInQ.Literature.exists_natGenerator_eq 2
  by_contra h
  exact w5g_not_goodAt hadm.1 ⟨1152 * ℓ ^ 6, by ring⟩ (w5g_two_not_pow_twelve hadm) v hv
    (GenusOdd.goodReductionOffLevel_of_modularNewform hM (Ecurve ℓ) v (by rw [hv]; exact h))

/-- **Every prime of `6ℓ` divides the level of `E_ℓ`** (`ℓ` admissible), from
`ModularNewform`. PROVED. -/
theorem w5g_prime_dvd_level (hM : PrintsAnalytic.ModularNewform) {ℓ p : ℕ} (hadm : Adm ℓ)
    (hp : p.Prime) (hp6 : p ∣ 6 * ℓ) : p ∣ CST.newformLevel (Ecurve ℓ) := by
  rcases (Nat.Prime.dvd_mul hp).mp hp6 with h6 | hpl
  · rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from h6) with h2 | h3
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2]
      exact w5g_two_dvd_level hM hadm
    · exact CalibrationLeaf.prime_dvd_newformLevel hM hadm hp (h3.trans (dvd_mul_right 3 ℓ))
  · exact CalibrationLeaf.prime_dvd_newformLevel hM hadm hp (hpl.trans (dvd_mul_left ℓ 3))

/-- **A prime of `2304 ℓ⁶` divides `6ℓ`.** PROVED. -/
theorem w5g_dvd_six_mul {ℓ p : ℕ} (hp : p.Prime) (h : p ∣ 2304 * ℓ ^ 6) : p ∣ 6 * ℓ := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · rw [show (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 by norm_num] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact ((hp.dvd_of_dvd_pow h2).trans (by norm_num : (2 : ℕ) ∣ 6)).trans
        (dvd_mul_right 6 ℓ)
    · exact ((hp.dvd_of_dvd_pow h2).trans (by norm_num : (3 : ℕ) ∣ 6)).trans
        (dvd_mul_right 6 ℓ)
  · exact (hp.dvd_of_dvd_pow h1).trans (dvd_mul_left ℓ 6)

/-- **Good reduction of the model `E_ℓ` itself at `p ∤ 2304 ℓ⁶`**: the model is integral with
unit discriminant, hence minimal, with good reduction. PROVED. -/
theorem w5g_hasGoodReduction_of_not_dvd {ℓ : ℕ} (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ¬ natGenerator v ∣ 2304 * ℓ ^ 6) :
    HasGoodReduction (v.adicCompletionIntegers ℚ) ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) := by
  have hint : IsIntegral (v.adicCompletionIntegers ℚ)
      ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) :=
    ⟨⟨w5gModel ℓ v, (w5gModel_baseChange ℓ v).symm⟩⟩
  have hval : valuation (v.adicCompletion ℚ)
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
      ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).Δ = 1 := by
    rw [w5g_Δ_eq, valuation_of_algebraMap, intValuation_eq_one_iff]
    exact fun h => hv ((ZInQ.Literature.natCast_mem_maximalIdeal_iff v _).mp h)
  refine { val_Δ_maximal := ⟨by simpa using hint, ?_⟩, goodReduction := hval }
  intro C _ _
  dsimp only
  rw [one_smul, ← Subtype.coe_le_coe,
    valuation_Δ_aux_eq_of_isIntegral _ ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)), hval]
  exact (valuation_Δ_aux _ _).2

/-- **The theta-rows field `GoodReductionOffLevel`** for `ℓ` admissible, from
`ModularNewform`. PROVED. -/
theorem w5g_goodOff (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ)
    [NeZero (StageKummer.level ℓ)] : Ms2ThetaRows.GoodReductionOffLevel ℓ := by
  intro v hv
  apply w5g_hasGoodReduction_of_not_dvd
  have hlev : StageKummer.level ℓ = CST.newformLevel (Ecurve ℓ) :=
    congrArg CST.newformLevel (Wiring.EcurveZ_baseChange ℓ)
  rw [hlev] at hv
  intro hd
  have hp : (natGenerator v).Prime := prime_natGenerator v
  exact hv (w5g_prime_dvd_level hM hadm hp (w5g_dvd_six_mul hp hd))

end ZInQ.Contrib.OneProof.Ms2Final
