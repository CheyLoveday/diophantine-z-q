import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.Multiplier
import ZInQKernel.Contrib.CloudB3RC53.Basic
import ZInQKernel.Contrib.CloudB3RC53.Prints.CST
import ZInQKernel.Contrib.PoleRC.CRM
import ZInQKernel.Hypotheses.PoleManuscript
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Every period lattice of `E_ℓ` is non-CM

For `ℓ > 0` and any period lattice `Λ` of `E_ℓ : y² = x³ + 2ℓx² − 3ℓ²x` (in the sense
`g₂ = c₄/12`, `g₃ = c₆/216`), every multiplier of `Λ` is an integer. Indeed
`j(Λ) = c₄³/Δ = j(E_ℓ) = 35152/9`, which is not an algebraic integer, while a non-integral
multiplier would make `j(Λ)` integral (`isIntegral_jLattice_of_multiplier`).

It needs neither the integrality of rational CM `j`-invariants nor the analytic non-CM dictionary.
The drop-in for the genus-data consumer is in `R6b.EcurveGenus`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R6b

open PeriodPair ZInQ.Contrib.CloudB3RC53

/-- The `j`-invariant of a period lattice of `E` is `j(E)`. -/
theorem jLattice_eq_j (E : WeierstrassCurve ℚ) [E.IsElliptic] (Lat : PeriodPair)
    (h : CST.IsLatticeOf E Lat) : Lat.jLattice = ((E.j : ℚ) : ℂ) := by
  obtain ⟨h2, h3⟩ := h
  rw [PeriodPair.jLattice.eq_1, h2, h3, WeierstrassCurve.j_eq]
  have hΔ : (E.Δ : ℂ) ≠ 0 := by exact_mod_cast E.isUnit_Δ.ne_zero
  have hrel : (1728 : ℂ) * (E.Δ : ℂ) = (E.c₄ : ℂ) ^ 3 - (E.c₆ : ℂ) ^ 2 := by
    exact_mod_cast E.c_relation
  have hden : ((E.c₄ : ℂ) / 12) ^ 3 - 27 * ((E.c₆ : ℂ) / 216) ^ 2 = (E.Δ : ℂ) := by
    linear_combination (1 / 1728 : ℂ) * hrel.symm
  rw [hden]
  push_cast
  field_simp
  ring

/-- `j(E_ℓ) = 35152 / 9`, from `c₄ = 208 ℓ²` and `Δ = 2304 ℓ⁶`. -/
theorem curve_j_eq {ℓ : ℚ} (hℓ : ℓ ≠ 0) :
    @WeierstrassCurve.j ℚ _ (ZInQ.Manuscript.curve ℓ) (ZInQ.Manuscript.PoleRC.curve_isElliptic hℓ) =
      35152 / 9 := by
  let _ := ZInQ.Manuscript.PoleRC.curve_isElliptic hℓ
  rw [WeierstrassCurve.j_eq, ZInQ.Manuscript.curve_c₄, ZInQ.Manuscript.curve_Δ]
  field_simp
  ring

/-- A rational number which is integral over `ℤ` in `ℂ` is integral over `ℤ` in `ℚ`. -/
theorem isIntegral_rat_of_complex {q : ℚ} (h : IsIntegral ℤ (q : ℂ)) : IsIntegral ℤ q := by
  have hinj : Function.Injective ((algebraMap ℚ ℂ).toIntAlgHom) := (algebraMap ℚ ℂ).injective
  rw [← isIntegral_algHom_iff _ hinj]
  simpa using h

/-- A rational number which is integral over `ℤ` is an integer. -/
theorem exists_int_of_isIntegral_rat {q : ℚ} (h : IsIntegral ℤ q) : ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z, by simpa using hz⟩

/-- `35152 / 9` is not an algebraic integer. -/
theorem not_isIntegral_35152_div_9 : ¬ IsIntegral ℤ (((35152 / 9 : ℚ)) : ℂ) := by
  intro h
  obtain ⟨z, hz⟩ := exists_int_of_isIntegral_rat (isIntegral_rat_of_complex h)
  have h9 : (9 * z : ℚ) = 35152 := by rw [hz]; norm_num
  have h9' : (9 * z : ℤ) = 35152 := by exact_mod_cast h9
  omega

/-- **Every period lattice of `E_ℓ` (`ℓ > 0`) is non-CM.** -/
theorem isNonCMLattice_Ecurve_proved {ℓ : ℕ} (hℓ : 0 < ℓ) {Lat : PeriodPair}
    (hLat : CST.IsLatticeOf (Ecurve ℓ) Lat) : CST.IsNonCMLattice Lat := by
  have hℓ' : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  let _ := ZInQ.Manuscript.PoleRC.curve_isElliptic hℓ'
  intro α hα
  refine multiplier_int_of_not_isIntegral Lat ?_ α hα
  rw [jLattice_eq_j (Ecurve ℓ) Lat hLat]
  have := curve_j_eq hℓ'
  simp only [Ecurve] at this ⊢
  rw [this]
  exact not_isIntegral_35152_div_9

/-- **The narrowed row.** The `E_ℓ` instance of the analytic non-CM dictionary. -/
def EcurveLatticesNonCM : Prop :=
  ∀ {ℓ : ℕ}, 0 < ℓ → ∀ {Lat : PeriodPair}, CST.IsLatticeOf (Ecurve ℓ) Lat → CST.IsNonCMLattice Lat

/-- The narrowed row holds (PROVED). -/
theorem ecurveLatticesNonCM : EcurveLatticesNonCM :=
  fun hℓ _ hLat => isNonCMLattice_Ecurve_proved hℓ hLat

end ZInQ.Contrib.OneProof.Ms7Mx.R6b
