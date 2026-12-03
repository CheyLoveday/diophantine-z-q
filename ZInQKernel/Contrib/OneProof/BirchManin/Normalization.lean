import ZInQKernel.Contrib.OneProof.BirchManin.Curve

/-!
# Birch–Manin rationality for the odd twists of the curves `E_ℓ`, and the normalization data

`BirchManinRationalOdd E`: two positive periods and, for every `h ≠ 0` with `E^{(h)}` the twist of
`E₁` by an odd integer, one rational number equal to `√|h| F(1) / Ω^{sign h}` for every
continuation `F` of `L(E^{(h)}, s)`. It holds for every `E_ℓ`, from the genus leaves alone.

The fields of the restated central normalization are supplied separately (`omegaP`, `omegaM`,
their positivity, `lstarOdd` and `lstarOdd_anchor`), stated over generic data: the curve data of
`E₁`, its matching newform (`NewformMatch`) and the Manin–Drinfeld torsion statement for every
level. `GenusData.GenusLeaves` supplies all three (`genusLeaves_*` below; the newform from its
`Prints` record, passed unchanged to `Gz34Instance.curve_form`, and its modular-newform
statement). Provenance (c).
-/

noncomputable section

open scoped Classical
open Complex CategoryTheory MonObj PkgI3
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd

namespace ZInQ.Manuscript.RC.BirchManin

/-- **Birch–Manin rationality at odd twists.** -/
def BirchManinRationalOdd (E : WeierstrassCurve ℚ) : Prop :=
  ∃ Ωp Ωm : ℝ, 0 < Ωp ∧ 0 < Ωm ∧ ∀ h : ℤ, h ≠ 0 →
    (∃ c : ℤ, Odd c ∧ qtwist E (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)) →
    ∃ r : ℚ, ∀ F : ℂ → ℂ, IsLContinuation (qtwist E (h : ℚ)) F →
      ((r : ℝ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F 1 / ((if 0 < h then Ωp else Ωm : ℝ) : ℂ)

/-- **The odd twists of `E_ℓ`.** If `E_ℓ^{(h)}` is the twist of `E₁` by an odd `c`, then
`c = ℓh`, so `ℓ` and `h` are odd (compare `a₂ = 2ℓh = 2c`). -/
theorem odd_of_qtwist_ecurve {ℓ : ℕ} {h c : ℤ} (hc : Odd c)
    (heq : qtwist (Ecurve ℓ) (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)) : Odd ℓ ∧ Odd h := by
  rw [PoleS12.HRankV1.RouteC.qtwist_ecurve_eq ℓ h] at heq
  have h2 := congrArg WeierstrassCurve.a₂ heq
  simp only [qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₂] at h2
  have hq : (((ℓ : ℤ) * h : ℤ) : ℚ) = (c : ℚ) := by push_cast at h2 ⊢; linarith
  have hz : (ℓ : ℤ) * h = c := by exact_mod_cast hq
  rw [← hz] at hc
  obtain ⟨hℓ, hh⟩ := Int.odd_mul.mp hc
  exact ⟨by exact_mod_cast hℓ, hh⟩

/-- The twisted-curve hypothesis at an odd twist of `E_ℓ`, `ℓ` odd. -/
theorem qtwist_ecurve_odd {ℓ : ℕ} (hℓ : Odd ℓ) {h : ℤ} (hh : Odd h) :
    ∃ c : ℤ, Odd c ∧ qtwist (Ecurve ℓ) (h : ℚ) = qtwist (Ecurve 1) (c : ℚ) :=
  ⟨(ℓ : ℤ) * h, Int.odd_mul.mpr ⟨by exact_mod_cast hℓ, hh⟩,
    PoleS12.HRankV1.RouteC.qtwist_ecurve_eq ℓ h⟩

/-! ## The normalization data -/

section Data

variable (C : GenusData.CurveData 1)

/-- The positive real period of `E_ℓ`: that of `E₁` divided by `√ℓ`. -/
def omegaP (ℓ : ℕ) : ℝ := omegaPlusPos C.Lat / Real.sqrt (ℓ : ℝ)

/-- The positive imaginary period of `E_ℓ`: that of `E₁` divided by `√ℓ`. -/
def omegaM (ℓ : ℕ) : ℝ := omegaMinusPos C.Lat / Real.sqrt (ℓ : ℝ)

theorem omegaP_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < omegaP C ℓ :=
  div_pos (omegaPlusPos_pos _) (Real.sqrt_pos.mpr (by exact_mod_cast hℓ))

theorem omegaM_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < omegaM C ℓ :=
  div_pos (omegaMinusPos_pos _) (Real.sqrt_pos.mpr (by exact_mod_cast hℓ))

variable (hNM : NewformMatch C)
  (hEl : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N))

/-- The normalized central values at odd twists of `E_ℓ`, `ℓ` odd (and `0` elsewhere). -/
def lstarOdd (ℓ : ℕ) (h : ℤ) : ℚ :=
  if hh : Odd ℓ ∧ Odd h then Classical.choose (anchor_value_ecurve hEl C hNM hh.1 hh.2) else 0

/-- **The restated anchor** for `lstarOdd`. -/
theorem lstarOdd_anchor (ℓ : ℕ) (h : ℤ) (_hh : h ≠ 0)
    (hE : ∃ c : ℤ, Odd c ∧ qtwist (Ecurve ℓ) (h : ℚ) = qtwist (Ecurve 1) (c : ℚ)) (F : ℂ → ℂ)
    (hF : IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F) :
    ((lstarOdd C hNM hEl ℓ h : ℝ) : ℂ) = (Real.sqrt |(h : ℝ)| : ℂ) * F 1 /
      ((if 0 < h then omegaP C ℓ else omegaM C ℓ : ℝ) : ℂ) := by
  obtain ⟨c, hc, heq⟩ := hE
  obtain ⟨hℓ, hodd⟩ := odd_of_qtwist_ecurve hc heq
  have hspec := Classical.choose_spec (anchor_value_ecurve hEl C hNM hℓ hodd) F hF
  have hdef : lstarOdd C hNM hEl ℓ h =
      Classical.choose (anchor_value_ecurve hEl C hNM hℓ hodd) := by
    simp only [lstarOdd, hℓ, hodd, and_self, dite_true]
  rw [hdef, hspec]
  congr 2
  unfold omegaP omegaM
  split_ifs <;> rfl

include C hNM hEl in
theorem birchManinRationalOdd_of_data {ℓ : ℕ} (hℓ : 0 < ℓ) : BirchManinRationalOdd (Ecurve ℓ) :=
  ⟨omegaP C ℓ, omegaM C ℓ, omegaP_pos C hℓ, omegaM_pos C hℓ, fun h hh hE =>
    ⟨lstarOdd C hNM hEl ℓ h, lstarOdd_anchor C hNM hEl ℓ h hh hE⟩⟩

end Data

/-! ## From the genus leaves -/

section Leaves

variable (L : GenusData.GenusLeaves)

/-- The curve data of `E₁` from the genus leaves. -/
def genusLeaves_curveOne : GenusData.CurveData 1 := GenusData.curveData L one_pos

/-- The matching newform of `E₁` from the genus leaves. -/
theorem genusLeaves_newformMatch : NewformMatch (genusLeaves_curveOne L) :=
  newformMatch_of_modularNewform L.P L.modularNewform _

include L in
/-- **Birch–Manin rationality at odd twists, for every `E_ℓ`, from the genus leaves.** -/
theorem birchManinRationalOdd_Ecurve {ℓ : ℕ} (hℓ : 0 < ℓ) : BirchManinRationalOdd (Ecurve ℓ) :=
  birchManinRationalOdd_of_data (genusLeaves_curveOne L) (genusLeaves_newformMatch L) L.elkik hℓ

end Leaves

end ZInQ.Manuscript.RC.BirchManin
