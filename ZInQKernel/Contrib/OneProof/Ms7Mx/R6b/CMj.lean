import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.Ecurve
import ZInQKernel.Contrib.OneProof.RC.PrintsArith.Serre
import ZInQKernel.Contrib.CloudB3RC53.ModularWeil.WeakWeil

/-!
# Rational CM `j`-invariants are integers, from the analytic dictionary

The integrality statement `PrintsArith.CMjInteger` (`E/ℚ` with an endomorphism of `E_ℚ̄` outside
`ℤ` has `j(E) ∈ ℤ`) is reduced here to one textbook input, the analytic dictionary
`CMLatticeDictionary`: a non-integral endomorphism of `E_ℚ̄` gives a non-integral multiplier of a
period lattice of `E`. Everything else is proved:

* a period lattice of `E/ℚ` exists (`ModularWeil.exists_isLatticeOf`);
* a lattice with a non-integral multiplier has an integral `j`-invariant
  (`isIntegral_jLattice_of_multiplier`);
* `j(Λ) = j(E)` (`jLattice_eq_j`), and a rational algebraic integer is an integer.

Classical sources for the conclusion: Weber, *Lehrbuch der Algebra* III, 2nd ed. (1908), §115,
Satz VI, p. 422 ("Die Klasseninvarianten sind ganze algebraische Zahlen"), with the singular values
of `j` defined on p. 419; here the corresponding analytic statement is proved, not cited.

Corollaries: `hasNoCM_of_not_isIntegral_j` for any `E/ℚ` whose `j` is not an algebraic integer, and
`hasNoCM_E₁` for `E₁ : y² = x³ + 2x² − 3x` (`j = 35152/9`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R6b

open PeriodPair ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.PrintsArith

/-- **Textbook input: the analytic dictionary for complex multiplication.** If `Λ` is a period
lattice of `E/ℚ` (`g₂ = c₄/12`, `g₃ = c₆/216`) and `E_ℚ̄` has an endomorphism that is not an integer
multiple of the identity, then `Λ` has a non-integral multiplier. Classical content: through
`ℚ̄ ⊂ ℂ` an endomorphism of `E_ℚ̄` is one of `E_ℂ ≅ ℂ/Λ`, the endomorphisms of `ℂ/Λ` are the maps
`z ↦ αz` with `αΛ ⊆ Λ`, and `[n]` corresponds to `α = n`. Kind: textbook glue. -/
def CMLatticeDictionary : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (Lat : PeriodPair),
    CST.IsLatticeOf E Lat → ¬ HasNoCM E → ¬ CST.IsNonCMLattice Lat

/-- **The algebraic-integer form**: rational CM `j`-invariants are algebraic integers. -/
def CMjIntegral : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasNoCM E → IsIntegral ℤ E.j

/-- `CMjIntegral` from the dictionary (PROVED from the dictionary). -/
theorem cmjIntegral_of_dictionary (hD : CMLatticeDictionary) : CMjIntegral := by
  intro E _ hE
  obtain ⟨Lat, hLat⟩ := ModularWeil.exists_isLatticeOf E
  have hNC := hD E Lat hLat hE
  have hex : ∃ α : ℂ, (∀ l ∈ Lat.lattice, α * l ∈ Lat.lattice) ∧ ∀ n : ℤ, α ≠ n := by
    by_contra hno
    apply hNC
    intro α hα
    by_contra hαn
    exact hno ⟨α, hα, fun n hn => hαn ⟨n, hn⟩⟩
  obtain ⟨α, hα, hαZ⟩ := hex
  have hI := isIntegral_jLattice_of_multiplier Lat α hα hαZ
  rw [jLattice_eq_j E Lat hLat] at hI
  exact isIntegral_rat_of_complex hI

/-- Adapter: the algebraic-integer form gives the row `CMjInteger`. -/
theorem cmjInteger_of_cmjIntegral (h : CMjIntegral) : CMjInteger := by
  intro E _ hE
  obtain ⟨z, hz⟩ := exists_int_of_isIntegral_rat (h E hE)
  exact ⟨z, hz.symm⟩

/-- **Row 13 from the dictionary alone.** -/
theorem cmjInteger_of_dictionary (hD : CMLatticeDictionary) : CMjInteger :=
  cmjInteger_of_cmjIntegral (cmjIntegral_of_dictionary hD)

/-- **No CM when `j` is not an algebraic integer**, for any `E/ℚ`. -/
theorem hasNoCM_of_not_isIntegral_j (h : CMjIntegral) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : ¬ IsIntegral ℤ E.j) : HasNoCM E := by
  by_contra hE
  exact hj (h E hE)

/-- **No CM when `j` is not an integer**, for any `E/ℚ`, from the row `CMjInteger`. -/
theorem hasNoCM_of_j_ne_int (h : CMjInteger) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hj : ∀ z : ℤ, E.j ≠ z) : HasNoCM E := by
  by_contra hE
  obtain ⟨z, hz⟩ := h E hE
  exact hj z hz

/-- `E₁ : y² = x³ + 2x² − 3x`, the member `ℓ = 1` of the family `E_ℓ`. -/
abbrev E₁ : WeierstrassCurve ℚ := ZInQ.Manuscript.curve 1

/-- `E₁` is elliptic (stated as a theorem, not registered as an instance). -/
theorem E₁_isElliptic : E₁.IsElliptic := ZInQ.Manuscript.PoleRC.curve_isElliptic one_ne_zero

/-- `j(E₁) = 35152 / 9` is not an integer. -/
theorem E₁_j_ne_int : ∀ z : ℤ, @WeierstrassCurve.j ℚ _ E₁ E₁_isElliptic ≠ z := by
  intro z hz
  have h := curve_j_eq (ℓ := 1) one_ne_zero
  have h9 : (9 * z : ℚ) = 35152 := by
    have : ((z : ℤ) : ℚ) = 35152 / 9 := by rw [← hz]; exact h
    rw [this]; norm_num
  have h9' : (9 * z : ℤ) = 35152 := by exact_mod_cast h9
  omega

/-- **`E₁` has no complex multiplication**, from the row `CMjInteger`. -/
theorem hasNoCM_E₁ (h : CMjInteger) : @HasNoCM E₁ E₁_isElliptic :=
  @hasNoCM_of_j_ne_int h E₁ E₁_isElliptic E₁_j_ne_int

/-- **`E₁` has no complex multiplication**, from the dictionary alone. -/
theorem hasNoCM_E₁_of_dictionary (hD : CMLatticeDictionary) : @HasNoCM E₁ E₁_isElliptic :=
  hasNoCM_E₁ (cmjInteger_of_dictionary hD)

end ZInQ.Contrib.OneProof.Ms7Mx.R6b
