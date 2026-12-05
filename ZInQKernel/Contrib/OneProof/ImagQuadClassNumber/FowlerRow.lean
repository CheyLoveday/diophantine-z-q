import ZInQKernel.Contrib.OneProof.FowlerUnique
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.ZeroGapBound
import ZInQKernel.Contrib.OneProof.ImagQuadClassNumber.OrderBounds

/-!
# The canonical Fowler row

`FowlerProp27PrintCanonical`, Fowler's Proposition 2.7 at the canonical order of each discriminant,
follows for every `n` from three statements that use only Mathlib and Tau Ceti notions:

* `G1Statement`, the field bound `classNumber_gt_general` (file `ZeroGapBound`): an imaginary
  quadratic field with `log |d_K| ≥ 35.0131 + 2N` has class number greater than `N`;
* `G2Statement`, `classNumber_le_card_pic` (file `OrderBounds`): the class number of `K` is at most
  the order of the Picard group of any order of `K`;
* `G3Statement`, `index_le_of_card_pic_le` (file `OrderBounds`): the index of an imaginary quadratic
  order with Picard number at most `n` is at most `72 n²`.

`fowlerProp27PrintCanonical_of` assembles the row from the three statements, and
`fowlerProp27PrintCanonical_proof` proves it.
-/

open NumberField Module TauCeti.GlobalNumberFields HDec.CMBranch.FowlerBridges

namespace ZInQ.ImagQuadClassNumber

/-- The field bound, for every threshold. -/
def G1Statement : Prop :=
  ∀ (N : ℕ) (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], finrank ℚ K = 2 →
    (350131 / 10000 : ℝ) + 2 * N ≤ Real.log |(NumberField.discr K : ℝ)| →
      N < NumberField.classNumber K

/-- The class number of `K` is at most the order of the Picard group of any order of `K`. -/
def G2Statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], finrank ℚ K = 2 →
    ∀ O : NumberFieldOrder K, NumberField.classNumber K ≤ Nat.card (Pic O)

/-- The index of an imaginary quadratic order is bounded by its Picard number. -/
def G3Statement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K], finrank ℚ K = 2 →
    ∀ (O : NumberFieldOrder K) (n : ℕ), Nat.card (Pic O) ≤ n → O.index ≤ 72 * n ^ 2

/-- The numerical step: `72 n² e^{T₀/2 + n} ≤ 2 n² e^{21000 n²}` for `n ≥ 1`. -/
theorem numeric (n : ℕ) (hn : 0 < n) :
    72 * (n : ℝ) ^ 2 * Real.exp ((350131 / 10000 + 2 * n) / 2) ≤
      2 * (n : ℝ) ^ 2 * Real.exp (21000 * (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (36 : ℝ) ≤ Real.exp 4 := by
    have h1 := Real.exp_one_gt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by
      apply pow_le_pow_left₀ (by norm_num) h1.le
    nlinarith [this]
  have hexp : 36 * Real.exp ((350131 / 10000 + 2 * n) / 2) ≤ Real.exp (21000 * (n : ℝ) ^ 2) := by
    calc 36 * Real.exp ((350131 / 10000 + 2 * n) / 2)
        ≤ Real.exp 4 * Real.exp ((350131 / 10000 + 2 * n) / 2) :=
          mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (4 + (350131 / 10000 + 2 * n) / 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (21000 * (n : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hexp hn2]

/-- **The canonical Fowler row from `G1`, `G2` and `G3`.** -/
theorem fowlerProp27PrintCanonical_of (h1 : G1Statement) (h2 : G2Statement) (h3 : G3Statement) :
    FowlerProp27PrintCanonical := by
  rw [← fowlerProp27Print_iff_canonical]
  intro Δ hneg hmod k _ _ _ hk O hO n hn hcard
  have hpic : Nat.card (Pic O) ≤ n := by
    have heq : properClassNumber O = Nat.card (Pic O) :=
      Nat.card_congr (properIdealClassesEquivClassGroup O hk)
    omega
  have hh : NumberField.classNumber k ≤ n := (h2 k hk O).trans hpic
  have hd : Real.log |(NumberField.discr k : ℝ)| < 350131 / 10000 + 2 * n := by
    by_contra hc
    have hc' : (350131 / 10000 : ℝ) + 2 * n ≤ Real.log |(NumberField.discr k : ℝ)| :=
      le_of_not_gt hc
    have := h1 n k hk hc'
    omega
  have hidx : O.index ≤ 72 * n ^ 2 := h3 k hk O n hpic
  have hdk0 : (NumberField.discr k : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero k
  have hdpos : 0 < |(NumberField.discr k : ℝ)| := abs_pos.mpr hdk0
  have hdk : |(NumberField.discr k : ℝ)| < Real.exp (350131 / 10000 + 2 * n) := by
    rw [← Real.exp_log hdpos]
    exact Real.exp_lt_exp.mpr hd
  have hΔ : (Δ : ℝ) = (O.index : ℝ) ^ 2 * (NumberField.discr k : ℝ) := by
    rw [← hO, O.discr_eq_index_sq_mul]
    push_cast
    ring
  have hsq : Real.sqrt |(Δ : ℝ)| = (O.index : ℝ) * Real.sqrt |(NumberField.discr k : ℝ)| := by
    rw [hΔ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (O.index : ℝ) ^ 2),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqd : Real.sqrt |(NumberField.discr k : ℝ)| ≤ Real.exp ((350131 / 10000 + 2 * n) / 2) := by
    have hhalf : Real.sqrt (Real.exp (350131 / 10000 + 2 * n)) =
        Real.exp ((350131 / 10000 + 2 * n) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring
    rw [← hhalf]
    exact Real.sqrt_le_sqrt hdk.le
  have hidxr : (O.index : ℝ) ≤ 72 * (n : ℝ) ^ 2 := by exact_mod_cast hidx
  rw [hsq]
  calc (O.index : ℝ) * Real.sqrt |(NumberField.discr k : ℝ)|
      ≤ 72 * (n : ℝ) ^ 2 * Real.exp ((350131 / 10000 + 2 * n) / 2) :=
        mul_le_mul hidxr hsqd (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 2 * (n : ℝ) ^ 2 * Real.exp (21000 * (n : ℝ) ^ 2) := numeric n hn

theorem g1Statement : G1Statement := fun N K _ _ _ hK h => classNumber_gt_general N K hK h

theorem g2Statement : G2Statement := fun _ _ _ _ _ O =>
  ImagQuadOrderBounds.classNumber_le_card_pic O

theorem g3Statement : G3Statement := fun _ _ _ _ hK O _ hn =>
  ImagQuadOrderBounds.index_le_of_card_pic_le hK O hn

/-- **The canonical Fowler row**, for every discriminant and every `n`. -/
theorem fowlerProp27PrintCanonical_proof : FowlerProp27PrintCanonical :=
  fowlerProp27PrintCanonical_of g1Statement g2Statement g3Statement

end ZInQ.ImagQuadClassNumber
